import * as THREE from 'three';
import { buildMaterial } from './textures.js';
import { buildGuiWidget } from './guiWidgets.js';
import { buildNoodleArmObject } from './noodleArm.js';
import { createVerifiedShaderMaterial, measureLiveSceneGeometry } from './shaderRuntime.js';

const MM = 0.001; // 1 millimeter = 0.001 meter

const LOD_SPEC = {
  low:    { segCap: 14, curveSegs: 3, bevelSegs: 1, torusR: 10, torusT: 24, capC: 4, capR: 10 },
  medium: { segCap: 24, curveSegs: 4, bevelSegs: 2, torusR: 14, torusT: 36, capC: 6, capR: 16 },
  high:   { segCap: 36, curveSegs: 6, bevelSegs: 2, torusR: 18, torusT: 48, capC: 8, capR: 24 }
};

function boxCenter(b) {
  return new THREE.Vector3(
    ((b.minX + b.maxX) * 0.5) * MM,
    ((b.minY + b.maxY) * 0.5) * MM,
    ((b.minZ + b.maxZ) * 0.5) * MM
  );
}

function boxSize(b) {
  return new THREE.Vector3(
    (b.maxX - b.minX) * MM,
    (b.maxY - b.minY) * MM,
    (b.maxZ - b.minZ) * MM
  );
}

/**
 * Create a beveled rounded box geometry scaled STRICTLY to fit inside (W, H, D)
 * with exact deterministic LOD segment counts matching `Veri3D.Memory.MeshLOD`.
 */
function createInscribedRoundedBox(W, H, D, bevelMm, lodCfg) {
  const b = Math.min(bevelMm * MM, W * 0.24, H * 0.24, D * 0.24);
  if (b < 0.0015) return new THREE.BoxGeometry(W, H, D);

  const innerW = Math.max(0.001, W - 2 * b);
  const innerH = Math.max(0.001, H - 2 * b);
  const innerD = Math.max(0.001, D - 2 * b);
  const r = Math.min(b, innerW * 0.45, innerH * 0.45);

  const shape = new THREE.Shape();
  const hw = innerW / 2;
  const hh = innerH / 2;
  shape.moveTo(-hw + r, -hh);
  shape.lineTo(hw - r, -hh);
  shape.quadraticCurveTo(hw, -hh, hw, -hh + r);
  shape.lineTo(hw, hh - r);
  shape.quadraticCurveTo(hw, hh, hw - r, hh);
  shape.lineTo(-hw + r, hh);
  shape.quadraticCurveTo(-hw, hh, -hw, hh - r);
  shape.lineTo(-hw, -hh + r);
  shape.quadraticCurveTo(-hw, -hh, -hw + r, -hh);

  const geo = new THREE.ExtrudeGeometry(shape, {
    depth: innerD,
    bevelEnabled: true,
    bevelSegments: lodCfg.bevelSegs,
    curveSegments: lodCfg.curveSegs,
    steps: 1,
    bevelSize: b,
    bevelThickness: b
  });
  geo.center();
  geo.computeBoundingBox();
  const sz = new THREE.Vector3();
  geo.boundingBox.getSize(sz);
  if (sz.x > 0 && sz.y > 0 && sz.z > 0) {
    geo.scale(W / sz.x, H / sz.y, D / sz.z);
  }
  return geo;
}

/**
 * Create a primitive mesh STRICTLY inscribed inside its Lean-verified AABB (W, H, D),
 * respecting both `MeshLOD` and the active Lean-verified `ShaderSpec`.
 */
function buildPrimitiveObject(elem, ctr, interactables, dynamicPanels, animators, renderCtx) {
  const sz = boxSize(elem.box);
  const W = sz.x, H = sz.y, D = sz.z;
  const p = elem.prim;
  const lodCfg = LOD_SPEC[renderCtx.lod] || LOD_SPEC.medium;

  if (p.kind === 'noodleArm') {
    return buildNoodleArmObject(elem, ctr, animators, renderCtx);
  }

  if (p.kind === 'guiPanel' || p.kind === 'guiButton' || p.kind === 'guiGauge' || p.kind === 'guiSign') {
    return buildGuiWidget(elem, W, H, D, interactables, dynamicPanels, renderCtx);
  }

  let geo;
  let rotX = 0, rotZ = 0;

  switch (p.kind) {
    case 'box':
      geo = new THREE.BoxGeometry(W, H, D);
      break;
    case 'roundedBox':
      geo = createInscribedRoundedBox(W, H, D, p.bevelMm || 8, lodCfg);
      break;
    case 'cylinder': {
      const segs = Math.min(p.segments || 24, lodCfg.segCap);
      if (p.axis === 'Y') {
        const r = Math.min(W, D) * 0.5;
        geo = new THREE.CylinderGeometry(r, r, H, segs);
      } else if (p.axis === 'X') {
        const r = Math.min(H, D) * 0.5;
        geo = new THREE.CylinderGeometry(r, r, W, segs);
        rotZ = Math.PI / 2;
      } else {
        const r = Math.min(W, H) * 0.5;
        geo = new THREE.CylinderGeometry(r, r, D, segs);
        rotX = Math.PI / 2;
      }
      break;
    }
    case 'sphere': {
      const segs = Math.min(p.segments || 20, lodCfg.segCap);
      const rings = Math.max(10, Math.round(segs * 0.75));
      geo = new THREE.SphereGeometry(0.5, segs, rings);
      geo.scale(W, H, D);
      break;
    }
    case 'cone': {
      const segs = Math.min(p.segments || 24, lodCfg.segCap);
      if (p.axis === 'Y') {
        const r = Math.min(W, D) * 0.5;
        geo = new THREE.ConeGeometry(r, H, segs);
        if (p.inverted) rotZ = Math.PI;
      } else if (p.axis === 'X') {
        const r = Math.min(H, D) * 0.5;
        geo = new THREE.ConeGeometry(r, W, segs);
        rotZ = p.inverted ? Math.PI / 2 : -Math.PI / 2;
      } else {
        const r = Math.min(W, H) * 0.5;
        geo = new THREE.ConeGeometry(r, D, segs);
        rotX = p.inverted ? -Math.PI / 2 : Math.PI / 2;
      }
      break;
    }
    case 'torus': {
      const ratio = (p.tubeRatioPermille || 180) / 1000;
      if (p.axis === 'Y') {
        const outerR = Math.min(W, D) * 0.5;
        const tubeR = Math.min(H * 0.5, outerR * ratio);
        const majorR = Math.max(0.002, outerR - tubeR);
        geo = new THREE.TorusGeometry(majorR, tubeR, lodCfg.torusR, lodCfg.torusT);
        rotX = Math.PI / 2;
      } else if (p.axis === 'X') {
        const outerR = Math.min(H, D) * 0.5;
        const tubeR = Math.min(W * 0.5, outerR * ratio);
        const majorR = Math.max(0.002, outerR - tubeR);
        geo = new THREE.TorusGeometry(majorR, tubeR, lodCfg.torusR, lodCfg.torusT);
        rotZ = Math.PI / 2;
      } else {
        const outerR = Math.min(W, H) * 0.5;
        const tubeR = Math.min(D * 0.5, outerR * ratio);
        const majorR = Math.max(0.002, outerR - tubeR);
        geo = new THREE.TorusGeometry(majorR, tubeR, lodCfg.torusR, lodCfg.torusT);
      }
      break;
    }
    case 'capsule': {
      if (p.axis === 'Y') {
        const r = Math.min(W, D) * 0.5;
        const len = Math.max(0.001, H - 2 * r);
        geo = new THREE.CapsuleGeometry(r, len, lodCfg.capC, lodCfg.capR);
        geo.computeBoundingBox();
        const gs = new THREE.Vector3();
        geo.boundingBox.getSize(gs);
        if (gs.y > H) geo.scale(1, H / gs.y, 1);
      } else if (p.axis === 'X') {
        const r = Math.min(H, D) * 0.5;
        const len = Math.max(0.001, W - 2 * r);
        geo = new THREE.CapsuleGeometry(r, len, lodCfg.capC, lodCfg.capR);
        geo.rotateZ(Math.PI / 2);
        geo.computeBoundingBox();
        const gs = new THREE.Vector3();
        geo.boundingBox.getSize(gs);
        if (gs.x > W) geo.scale(W / gs.x, 1, 1);
      } else {
        const r = Math.min(W, H) * 0.5;
        const len = Math.max(0.001, D - 2 * r);
        geo = new THREE.CapsuleGeometry(r, len, lodCfg.capC, lodCfg.capR);
        geo.rotateX(Math.PI / 2);
        geo.computeBoundingBox();
        const gs = new THREE.Vector3();
        geo.boundingBox.getSize(gs);
        if (gs.z > D) geo.scale(1, 1, D / gs.z);
      }
      break;
    }
    default:
      geo = new THREE.BoxGeometry(W, H, D);
  }

  let mat;
  if (renderCtx.shaderSpec && renderCtx.shaderSpec.isCustomGlsl) {
    const meshBytes = (elem.provenGeomBytes && elem.provenGeomBytes[renderCtx.lod]) || 912;
    mat = createVerifiedShaderMaterial(
      renderCtx.shaderSpec, elem.mat, meshBytes,
      renderCtx.maxMeshBytes, renderCtx.budgetRatio, renderCtx.lightDir, renderCtx.shaderUniforms
    );
  } else {
    const repeatX = Math.max(1, Math.round(Math.max(W, D) * 1.4));
    const repeatY = Math.max(1, Math.round(H * 1.4));
    mat = buildMaterial(elem.mat, repeatX, repeatY, renderCtx.matTexRes);
  }

  const mesh = new THREE.Mesh(geo, mat);
  mesh.rotation.set(rotX, 0, rotZ);
  mesh.castShadow = renderCtx.shadowRes > 0 && elem.castShadow;
  mesh.receiveShadow = renderCtx.shadowRes > 0;
  return mesh;
}

function makeWireframeBox(aabb, colorHex, opacity = 0.85) {
  const sz = boxSize(aabb);
  const ctr = boxCenter(aabb);
  const geo = new THREE.BoxGeometry(sz.x, sz.y, sz.z);
  const edges = new THREE.EdgesGeometry(geo);
  const mat = new THREE.LineBasicMaterial({ color: colorHex, transparent: true, opacity });
  const line = new THREE.LineSegments(edges, mat);
  line.position.copy(ctr);
  geo.dispose();
  return line;
}

function registerAnimation(anim, obj, basePos, baseBox, animators) {
  if (!anim || anim.kind === 'none') return;

  if (anim.kind === 'oscillate') {
    const ax = anim.ax * MM, ay = anim.ay * MM, az = anim.az * MM;
    const omega = (anim.freqMHz / 1000) * Math.PI * 2;
    const phase = anim.phaseMrad / 1000;
    animators.push((t, speedScale) => {
      const s = Math.sin(omega * t * speedScale + phase);
      obj.position.set(basePos.x + ax * s, basePos.y + ay * s, basePos.z + az * s);
    });
  } else if (anim.kind === 'pulseY') {
    const maxH = (baseBox.maxY - baseBox.minY) * MM;
    const minH = anim.minHeightMm * MM;
    const minY = baseBox.minY * MM;
    const omega = (anim.freqMHz / 1000) * Math.PI * 2;
    const phase = anim.phaseMrad / 1000;
    animators.push((t, speedScale) => {
      const u = 0.5 + 0.5 * Math.sin(omega * t * speedScale + phase);
      const h = minH + (maxH - minH) * u;
      obj.scale.y = h / maxH;
      obj.position.y = minY + h * 0.5;
    });
  } else if (anim.kind === 'spin') {
    const speed = anim.speedMradPerSec / 1000;
    const phase = anim.phaseMrad / 1000;
    animators.push((t, speedScale) => {
      const theta = speed * t * speedScale + phase;
      if (anim.axis === 'X') obj.rotation.x = theta;
      else if (anim.axis === 'Y') obj.rotation.y = theta;
      else obj.rotation.z = theta;
    });
  } else if (anim.kind === 'swing') {
    const maxRad = (anim.maxAngleDeg * Math.PI) / 180;
    const omega = (anim.freqMHz / 1000) * Math.PI * 2;
    const phase = anim.phaseMrad / 1000;
    animators.push((t, speedScale) => {
      const theta = maxRad * Math.sin(omega * t * speedScale + phase);
      if (anim.axis === 'X') obj.rotation.x = theta;
      else if (anim.axis === 'Y') obj.rotation.y = theta;
      else obj.rotation.z = theta;
    });
  }
}

function buildRoomShell(room, renderCtx) {
  const grp = new THREE.Group();
  const b = room.interior;
  const W = (b.maxX - b.minX) * MM;
  const H = (b.maxY - b.minY) * MM;
  const D = (b.maxZ - b.minZ) * MM;
  const cx = ((b.minX + b.maxX) * 0.5) * MM;
  const cy = ((b.minY + b.maxY) * 0.5) * MM;
  const cz = ((b.minZ + b.maxZ) * 0.5) * MM;
  const T = 0.14;

  const makeShellMat = (matSpec, rx, ry) => {
    if (renderCtx.shaderSpec && renderCtx.shaderSpec.isCustomGlsl) {
      return createVerifiedShaderMaterial(
        renderCtx.shaderSpec, matSpec, 912,
        renderCtx.maxMeshBytes, renderCtx.budgetRatio, renderCtx.lightDir, renderCtx.shaderUniforms
      );
    }
    return buildMaterial(matSpec, rx, ry, renderCtx.matTexRes);
  };

  const floorMat = makeShellMat(room.floorMat, Math.round(W * 0.9), Math.round(D * 0.9));
  const floorMesh = new THREE.Mesh(new THREE.BoxGeometry(W + T * 2, T, D + T * 2), floorMat);
  floorMesh.position.set(cx, b.minY * MM - T * 0.5, cz);
  floorMesh.receiveShadow = renderCtx.shadowRes > 0;
  grp.add(floorMesh);

  if (!room.openSky) {
    const ceilMat = makeShellMat(room.ceilingMat, Math.round(W * 0.6), Math.round(D * 0.6));
    const ceilMesh = new THREE.Mesh(new THREE.PlaneGeometry(W, D), ceilMat);
    ceilMesh.rotation.x = Math.PI / 2;
    ceilMesh.position.set(cx, b.maxY * MM, cz);
    ceilMesh.receiveShadow = renderCtx.shadowRes > 0;
    grp.add(ceilMesh);

    const wallMatNS = makeShellMat(room.wallMat, Math.round(W * 0.5), Math.round(H * 0.5));
    const wallMatEW = makeShellMat(room.wallMat, Math.round(D * 0.5), Math.round(H * 0.5));

    const wallN = new THREE.Mesh(new THREE.PlaneGeometry(W, H), wallMatNS);
    wallN.position.set(cx, cy, b.minZ * MM);
    wallN.receiveShadow = renderCtx.shadowRes > 0;
    grp.add(wallN);

    const wallS = new THREE.Mesh(new THREE.PlaneGeometry(W, H), wallMatNS);
    wallS.rotation.y = Math.PI;
    wallS.position.set(cx, cy, b.maxZ * MM);
    wallS.receiveShadow = renderCtx.shadowRes > 0;
    grp.add(wallS);

    const wallW = new THREE.Mesh(new THREE.PlaneGeometry(D, H), wallMatEW);
    wallW.rotation.y = Math.PI / 2;
    wallW.position.set(b.minX * MM, cy, cz);
    wallW.receiveShadow = renderCtx.shadowRes > 0;
    grp.add(wallW);

    const wallE = new THREE.Mesh(new THREE.PlaneGeometry(D, H), wallMatEW);
    wallE.rotation.y = -Math.PI / 2;
    wallE.position.set(b.maxX * MM, cy, cz);
    wallE.receiveShadow = renderCtx.shadowRes > 0;
    grp.add(wallE);
  } else {
    const curbMat = makeShellMat({
      color: { r: 162, g: 156, b: 146 },
      roughness: 820, metalness: 20,
      emissive: { r: 0, g: 0, b: 0 }, emissiveIntensity: 0,
      opacity: 1000, texture: 'stone'
    }, 6, 1);
    const curbH = 0.36;
    const northCurb = new THREE.Mesh(new THREE.BoxGeometry(W + T * 2, curbH, T), curbMat);
    northCurb.position.set(cx, curbH / 2, b.minZ * MM - T / 2);
    const southCurb = northCurb.clone();
    southCurb.position.z = b.maxZ * MM + T / 2;
    const westCurb = new THREE.Mesh(new THREE.BoxGeometry(T, curbH, D), curbMat);
    westCurb.position.set(b.minX * MM - T / 2, curbH / 2, cz);
    const eastCurb = westCurb.clone();
    eastCurb.position.x = b.maxX * MM + T / 2;
    grp.add(northCurb, southCurb, westCurb, eastCurb);
  }

  return grp;
}

/**
 * Compile a VerifiedScene JSON bundle into a live Three.js Scene strictly honoring
 * the chosen RenderProfile (LOD, Shadow Resolution, Texture Caps) & Verified ShaderSpec!
 */
export function buildThreeScene(sceneData, options = {}) {
  const lod = options.lod || 'medium';
  const shadowRes = options.shadowRes !== undefined ? options.shadowRes : 1024;
  const matTexRes = options.matTexRes !== undefined ? options.matTexRes : 512;
  const guiTexRes = options.guiTexRes !== undefined ? options.guiTexRes : 512;
  const shaderSpec = options.shaderSpec || { id: 'pbr_standard', isCustomGlsl: false, usesMaterialTextures: true };
  const budgetRatio = options.budgetRatio !== undefined ? options.budgetRatio : 0.6;

  // Compute max per-element GPU bytes across scene for normalized VRAM Heatmap ramp
  let maxMeshBytes = 65536;
  function scanMaxBytes(node) {
    if (node.nodeType === 'leaf') {
      const e = node.element;
      const b = ((e.provenGeomBytes && e.provenGeomBytes[lod]) || 912) +
                ((e.provenGuiTexBytes && e.provenGuiTexBytes[String(guiTexRes)]) || 0);
      if (b > maxMeshBytes) maxMeshBytes = b;
    } else if (node.nodeType === 'kinematicGroup') {
      for (const p of node.parts) {
        const b = (p.provenGeomBytes && p.provenGeomBytes[lod]) || 912;
        if (b > maxMeshBytes) maxMeshBytes = b;
      }
    } else if (node.nodeType === 'zone') {
      for (const c of node.children) scanMaxBytes(c);
    }
  }
  scanMaxBytes(sceneData.root);

  const shaderUniforms = [];
  const renderCtx = {
    lod,
    shadowRes,
    matTexRes: shaderSpec.usesMaterialTextures ? matTexRes : 0,
    guiTexRes,
    shaderSpec,
    maxMeshBytes,
    budgetRatio,
    lightDir: new THREE.Vector3(0.45, 0.82, 0.35).normalize(),
    shaderUniforms
  };

  const scene = new THREE.Scene();
  const isDarkShader = shaderSpec.id === 'vram_heatmap' || shaderSpec.id === 'holo_scan' || shaderSpec.id === 'neon_grid';
  const sky = isDarkShader ? { r: 6, g: 10, b: 18 } : sceneData.room.skyColor;
  const fog = isDarkShader ? { r: 8, g: 12, b: 22 } : sceneData.room.fogColor;
  scene.background = new THREE.Color(sky.r / 255, sky.g / 255, sky.b / 255);
  scene.fog = new THREE.FogExp2(
    new THREE.Color(fog.r / 255, fog.g / 255, fog.b / 255),
    sceneData.room.fogDensity * 0.001
  );

  // Ambient + Hemisphere fill
  const amb = sceneData.ambientColor;
  scene.add(new THREE.AmbientLight(
    new THREE.Color(amb.r / 255, amb.g / 255, amb.b / 255),
    sceneData.ambientIntensity / 1000
  ));
  scene.add(new THREE.HemisphereLight(
    sceneData.room.openSky ? 0xdbeeff : 0xffe4c4,
    sceneData.room.openSky ? 0x8f8472 : 0x221b26,
    sceneData.room.openSky ? 0.85 : 0.45
  ));

  const dynamicLights = [];
  for (const l of sceneData.lights) {
    const col = new THREE.Color(l.color.r / 255, l.color.g / 255, l.color.b / 255);
    const intensity = l.intensity / 1000;
    const enableShad = shadowRes > 0 && l.castShadow;
    let lightObj;
    if (l.kind === 'point') {
      lightObj = new THREE.PointLight(col, intensity * 3.2, l.distanceMm * MM, 1.45);
      lightObj.position.set(l.pos.x * MM, l.pos.y * MM, l.pos.z * MM);
      if (enableShad) {
        lightObj.castShadow = true;
        lightObj.shadow.mapSize.set(shadowRes, shadowRes);
        lightObj.shadow.bias = -0.0005;
      }
    } else if (l.kind === 'spot') {
      lightObj = new THREE.SpotLight(col, intensity * 4, l.distanceMm * MM, (l.angleDeg * Math.PI) / 180, 0.35, 1.4);
      lightObj.position.set(l.pos.x * MM, l.pos.y * MM, l.pos.z * MM);
      lightObj.target.position.set(l.target.x * MM, l.target.y * MM, l.target.z * MM);
      if (enableShad) {
        lightObj.castShadow = true;
        lightObj.shadow.mapSize.set(shadowRes, shadowRes);
      }
      scene.add(lightObj.target);
    } else {
      lightObj = new THREE.DirectionalLight(col, intensity);
      lightObj.position.set(l.pos.x * MM, l.pos.y * MM, l.pos.z * MM);
      lightObj.target.position.set(l.target.x * MM, l.target.y * MM, l.target.z * MM);
      if (enableShad) {
        lightObj.castShadow = true;
        lightObj.shadow.mapSize.set(shadowRes, shadowRes);
        lightObj.shadow.camera.left = -8;
        lightObj.shadow.camera.right = 8;
        lightObj.shadow.camera.top = 8;
        lightObj.shadow.camera.bottom = -8;
        lightObj.shadow.bias = -0.0004;
      }
      scene.add(lightObj.target);
    }
    lightObj.userData.baseColor = col.clone();
    lightObj.userData.lightId = l.id;
    scene.add(lightObj);
    dynamicLights.push(lightObj);
  }

  const worldRoot = new THREE.Group();
  worldRoot.add(buildRoomShell(sceneData.room, renderCtx));

  const contentRoot = new THREE.Group();
  worldRoot.add(contentRoot);

  const sweptOverlayRoot = new THREE.Group();
  const zoneOverlayRoot = new THREE.Group();
  sweptOverlayRoot.visible = false;
  zoneOverlayRoot.visible = false;
  scene.add(worldRoot, sweptOverlayRoot, zoneOverlayRoot);

  for (const cam of sceneData.cameras) {
    sweptOverlayRoot.add(makeWireframeBox(cam.clearanceBox, 0xff44cc, 0.85));
  }

  const animators = [];
  const interactables = [];
  const dynamicPanels = new Map();

  const characters = [];
  const obstacles = [];
  function traverse(node, parentThree, depth) {
    const bounds = node.element?.swept ?? node.envelope;
    const firstAnimator = animators.length;
    function recordObstacle() {
      const box = new THREE.Box3(
        new THREE.Vector3(bounds.minX, bounds.minY, bounds.minZ).multiplyScalar(MM),
        new THREE.Vector3(bounds.maxX, bounds.maxY, bounds.maxZ).multiplyScalar(MM)
      );
      const object = parentThree.children.at(-1);
      obstacles.push({ bounds, box, owner: parentThree, object });
      for (let i = firstAnimator; i < animators.length; i++) {
        const animate = animators[i];
        let lastTime = 0, lastSpeed = 1;
        animators[i] = (time, speed) => {
          animate(time, speed);
          if (scene.contactChange && !scene.contactChange(object)) {
            animate(lastTime, lastSpeed);
          } else {
            lastTime = time;
            lastSpeed = speed;
          }
        };
      }
    }
    if (node.nodeType === 'leaf') {
      const elem = node.element;
      const ctr = boxCenter(elem.box);
      const obj = buildPrimitiveObject(elem, ctr, interactables, dynamicPanels, animators, renderCtx);
      const isAnim = (elem.anim && elem.anim.kind !== 'none') || elem.prim.kind === 'noodleArm';

      if (isAnim && (elem.anim.kind === 'spin' || elem.anim.kind === 'swing')) {
        const piv = new THREE.Vector3(
          elem.anim.pivot.x * MM,
          elem.anim.pivot.y * MM,
          elem.anim.pivot.z * MM
        );
        const pivotGrp = new THREE.Group();
        pivotGrp.position.copy(piv);
        obj.position.copy(ctr).sub(piv);
        pivotGrp.add(obj);
        parentThree.add(pivotGrp);
        registerAnimation(elem.anim, pivotGrp, piv, elem.box, animators);
      } else {
        obj.position.copy(ctr);
        parentThree.add(obj);
        registerAnimation(elem.anim, obj, ctr, elem.box, animators);
      }

      recordObstacle();
      sweptOverlayRoot.add(
        makeWireframeBox(elem.swept, isAnim ? 0x22eeff : 0x38e896, isAnim ? 0.92 : 0.35)
      );
    } else if (node.nodeType === 'kinematicGroup') {
      const isAnim = node.anim && node.anim.kind !== 'none';
      const pivot = (isAnim && (node.anim.kind === 'spin' || node.anim.kind === 'swing'))
        ? new THREE.Vector3(node.anim.pivot.x * MM, node.anim.pivot.y * MM, node.anim.pivot.z * MM)
        : boxCenter(node.envelope);
      const kGrp = new THREE.Group();
      kGrp.position.copy(pivot);

      for (const part of node.parts) {
        const pCtr = boxCenter(part.box);
        const partObj = buildPrimitiveObject(part, pCtr, interactables, dynamicPanels, animators, renderCtx);
        partObj.position.copy(pCtr).sub(pivot);
        kGrp.add(partObj);
      }

      parentThree.add(kGrp);
      registerAnimation(node.anim, kGrp, pivot, node.envelope, animators);
      recordObstacle();
      sweptOverlayRoot.add(
        makeWireframeBox(node.envelope, isAnim ? 0x00f0ff : 0x4ef0a4, isAnim ? 0.95 : 0.45)
      );
    } else if (node.nodeType === 'zone') {
      if (depth > 0 && depth <= 2) {
        zoneOverlayRoot.add(makeWireframeBox(node.envelope, depth === 1 ? 0xffc83b : 0xff8844, 0.72));
      }
      const head = node.children.find(c => c.id === 'head_grp');
      const eye = head?.parts.find(p => p.id === 'eye_l');
      if (!eye) {
        for (const child of node.children) traverse(child, parentThree, depth + 1);
        return;
      }

      // Character zones share world coordinates with their furniture. Only move the body.
      const body = new THREE.Group();
      parentThree.add(body);
      const origin = boxCenter(head.parts.find(p => p.id === 'skull').box);
      const eyes = boxCenter(eye.box);
      const parts = new Map();
      const boxes = new Map();
      for (const child of node.children) {
        const id = child.element?.id ?? child.id;
        if (/^(bench|stool)_/.test(id)) {
          traverse(child, parentThree, depth + 1);
        } else {
          traverse(child, body, depth + 1);
          parts.set(id, body.children.at(-1));
          if (child.element) boxes.set(id, child.element.box);
        }
      }
      characters.push({
        id: node.id, body, parts, boxes, origin, eyes,
        yaw: eyes.z > origin.z ? Math.PI : 0
      });
    }
  }

  traverse(sceneData.root, contentRoot, 0);

  // Measure actual Three.js BufferGeometry memory to cross-verify Lean 4's formal upper bound!
  const liveMemory = measureLiveSceneGeometry(worldRoot);

  // Animate shader uTime uniforms smoothly
  if (shaderUniforms.length > 0) {
    animators.push((t, speedScale) => {
      const ts = t * speedScale;
      for (let i = 0; i < shaderUniforms.length; i++) {
        shaderUniforms[i].uTime.value = ts;
      }
    });
  }

  return {
    characters, obstacles, scene,
    sweptOverlayRoot,
    zoneOverlayRoot,
    animators,
    interactables,
    dynamicPanels,
    dynamicLights,
    liveMemory
  };
}
