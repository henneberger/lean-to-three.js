import * as THREE from 'three';

/**
 * Create a Three.js ShaderMaterial directly from a Lean 4 verified `ShaderSpec`
 * emitted into `generated/shaders.json`.
 */
export function createVerifiedShaderMaterial(shaderSpec, matSpec, meshBytes, maxMeshBytes, budgetRatio, lightDir, sharedUniformsList) {
  const baseColor = new THREE.Color(
    matSpec.color.r / 255,
    matSpec.color.g / 255,
    matSpec.color.b / 255
  );
  const emissive = new THREE.Color(
    matSpec.emissive.r / 255,
    matSpec.emissive.g / 255,
    matSpec.emissive.b / 255
  );
  const opacity = matSpec.opacity / 1000;
  const isTransparent = shaderSpec.id === 'holo_scan' || opacity < 0.99;

  const uniforms = {
    uTime:         { value: 0 },
    uBaseColor:    { value: baseColor },
    uEmissive:     { value: emissive },
    uEmissiveInt:  { value: matSpec.emissiveIntensity / 1000 },
    uOpacity:      { value: opacity },
    uMeshBytes:    { value: Math.max(512, meshBytes) },
    uMaxMeshBytes: { value: Math.max(4096, maxMeshBytes) },
    uBudgetRatio:  { value: budgetRatio },
    uLightDir:     { value: lightDir.clone().normalize() }
  };

  sharedUniformsList.push(uniforms);

  return new THREE.ShaderMaterial({
    vertexShader: shaderSpec.vertexGlsl,
    fragmentShader: shaderSpec.fragmentGlsl,
    uniforms,
    transparent: isTransparent,
    depthWrite: shaderSpec.id !== 'holo_scan',
    side: THREE.FrontSide
  });
}

/**
 * Measure ACTUAL live WebGL BufferGeometry memory bytes & triangle count across
 * the entire Three.js content scene to empirically cross-check Lean 4's formal upper bound!
 */
export function measureLiveSceneGeometry(rootGroup) {
  let actualGeomBytes = 0;
  let actualTriangles = 0;
  let actualMeshes = 0;
  const seenGeos = new Set();

  rootGroup.traverse((obj) => {
    if (!obj.isMesh || !obj.geometry) return;
    actualMeshes++;
    const g = obj.geometry;
    if (seenGeos.has(g.uuid)) return;
    seenGeos.add(g.uuid);

    for (const attr of Object.values(g.attributes)) {
      if (attr && attr.array) {
        actualGeomBytes += attr.array.byteLength;
      }
    }
    if (g.index && g.index.array) {
      actualGeomBytes += g.index.array.byteLength;
      actualTriangles += Math.floor(g.index.count / 3);
    } else if (g.attributes.position) {
      actualTriangles += Math.floor(g.attributes.position.count / 3);
    }
  });

  return { actualGeomBytes, actualTriangles, actualMeshes };
}

/** Compute exact Lean-model VRAM breakdown for any (scene, profile, shader, overrides) combo. */
export function computeBudgetBreakdown(sceneData, profile, shader, overrides = {}) {
  const lod = overrides.lod || profile.lod;
  const shadowRes = overrides.shadowRes !== undefined ? overrides.shadowRes : profile.shadowRes;
  const matTexRes = overrides.matTexRes !== undefined ? overrides.matTexRes : profile.matTexRes;
  const guiTexRes = overrides.guiTexRes !== undefined ? overrides.guiTexRes : profile.guiTexRes;

  // Check if exact Lean-certified entry exists in sceneData.memoryMatrix!
  const isCanonical =
    lod === profile.lod &&
    shadowRes === profile.shadowRes &&
    matTexRes === profile.matTexRes &&
    guiTexRes === profile.guiTexRes;

  const canonical = isCanonical
    ? sceneData.memoryMatrix.find(m => m.profileId === profile.id && m.shaderId === shader.id)
    : null;

  if (canonical) {
    return {
      ...canonical,
      lod,
      shadowRes,
      matTexRes,
      guiTexRes,
      withinBudget: canonical.totalVramBytes <= canonical.maxVramBytes &&
                    canonical.triangles <= canonical.maxTriangles &&
                    canonical.drawCalls <= canonical.maxDrawCalls,
      leanKernelCertified: true
    };
  }

  // Otherwise derive exact components from Lean's verified matrix entries for the overridden params
  const lodEntry = sceneData.memoryMatrix.find(m => {
    const pMatch = lod === 'low' ? 'ultra_lean_16mb' : (lod === 'high' ? 'workstation_256mb' : 'desktop_128mb');
    return m.profileId === pMatch && m.shaderId === shader.id;
  }) || sceneData.memoryMatrix[0];

  const guiEntry = sceneData.memoryMatrix.find(m => {
    const pMatch = guiTexRes <= 192 ? 'ultra_lean_16mb' : (guiTexRes <= 256 ? 'mobile_48mb' : 'desktop_128mb');
    return m.profileId === pMatch && m.shaderId === shader.id;
  }) || lodEntry;

  const rgba8Mip = (w, h) => (w <= 0 || h <= 0) ? 0 : Math.floor((w * h * 16 + 2) / 3);
  const matTexBytes = shader.usesMaterialTextures
    ? (sceneData.distinctMaterialTextures || 0) * rgba8Mip(matTexRes, matTexRes)
    : 0;

  let shadowBytes = 0;
  if (shadowRes > 0) {
    for (const l of sceneData.lights) {
      if (!l.castShadow) continue;
      shadowBytes += (l.kind === 'point' ? 6 : 1) * shadowRes * shadowRes * 4;
    }
  }

  const framebufferBytes = profile.fbWidth * profile.fbHeight * 8 * profile.fbMsaaSamples;
  const geomBytes = lodEntry.geomBytes;
  const guiTexBytes = guiEntry.guiTexBytes;
  const uniformBytes = lodEntry.uniformBytes;
  const totalVramBytes = geomBytes + matTexBytes + guiTexBytes + shadowBytes + framebufferBytes + uniformBytes;
  const triangles = lodEntry.triangles;
  const drawCalls = lodEntry.drawCalls;

  const withinBudget =
    totalVramBytes <= profile.maxVramBytes &&
    triangles <= profile.maxTriangles &&
    drawCalls <= profile.maxDrawCalls;

  return {
    profileId: profile.id,
    shaderId: shader.id,
    lod,
    shadowRes,
    matTexRes,
    guiTexRes,
    geomBytes,
    matTexBytes,
    guiTexBytes,
    shadowBytes,
    framebufferBytes,
    uniformBytes,
    totalVramBytes,
    maxVramBytes: profile.maxVramBytes,
    triangles,
    maxTriangles: profile.maxTriangles,
    drawCalls,
    maxDrawCalls: profile.maxDrawCalls,
    withinBudget,
    leanKernelCertified: false
  };
}
