import * as THREE from 'three';
import { buildMaterial } from './textures.js';
import { createVerifiedShaderMaterial } from './shaderRuntime.js';

const MM = 0.001;

const LOD_NOODLE = {
  low:    { segs: 12, rad: 8,  segCap: 14 },
  medium: { segs: 24, rad: 12, segCap: 24 },
  high:   { segs: 36, rad: 16, segCap: 36 }
};

function makeMat(matSpec, elemBytes, renderCtx) {
  if (renderCtx && renderCtx.shaderSpec && renderCtx.shaderSpec.isCustomGlsl) {
    return createVerifiedShaderMaterial(
      renderCtx.shaderSpec, matSpec, elemBytes,
      renderCtx.maxMeshBytes, renderCtx.budgetRatio, renderCtx.lightDir, renderCtx.shaderUniforms
    );
  }
  return buildMaterial(matSpec, 1, 1, renderCtx ? renderCtx.matTexRes : 512);
}

/** Build an upright handheld prop group anchored at y = 0 (sits flush atop hand sphere). */
function buildNoodleProp(prop, elemBytes, segCap, renderCtx) {
  if (!prop || prop.kind === 'none') return null;
  const grp = new THREE.Group();
  const s20 = Math.min(20, segCap);
  const s16 = Math.min(16, segCap);
  const s14 = Math.min(14, segCap);
  const s12 = Math.min(12, segCap);

  if (prop.kind === 'cocktailShaker') {
    const chromeMat = makeMat({
      color: { r: 216, g: 224, b: 234 }, roughness: 140, metalness: 950,
      emissive: { r: 0, g: 0, b: 0 }, emissiveIntensity: 0, opacity: 1000, texture: 'solid'
    }, elemBytes, renderCtx);
    const brassMat = makeMat({
      color: { r: 214, g: 174, b: 78 }, roughness: 240, metalness: 900,
      emissive: { r: 0, g: 0, b: 0 }, emissiveIntensity: 0, opacity: 1000, texture: 'solid'
    }, elemBytes, renderCtx);
    const body = new THREE.Mesh(new THREE.CylinderGeometry(0.036, 0.032, 0.148, s20), chromeMat);
    body.position.y = 0.074;
    const lid = new THREE.Mesh(new THREE.ConeGeometry(0.034, 0.036, s20), chromeMat);
    lid.position.y = 0.148 + 0.018;
    const cap = new THREE.Mesh(new THREE.CylinderGeometry(0.018, 0.018, 0.028, s16), brassMat);
    cap.position.y = 0.184 + 0.014;
    body.castShadow = lid.castShadow = cap.castShadow = true;
    grp.add(body, lid, cap);
  } else if (prop.kind === 'cocktailGlass') {
    const c = prop.color;
    const glassMat = makeMat({
      color: { r: 230, g: 244, b: 255 }, roughness: 80, metalness: 120,
      emissive: { r: 0, g: 0, b: 0 }, emissiveIntensity: 0, opacity: 560, texture: 'glass'
    }, elemBytes, renderCtx);
    const liqMat = makeMat({
      color: c, roughness: 140, metalness: 50,
      emissive: c, emissiveIntensity: 550, opacity: 880, texture: 'glass'
    }, elemBytes, renderCtx);
    const oliveMat = makeMat({
      color: { r: 110, g: 154, b: 56 }, roughness: 350, metalness: 20,
      emissive: { r: 0, g: 0, b: 0 }, emissiveIntensity: 0, opacity: 1000, texture: 'solid'
    }, elemBytes, renderCtx);
    const stem = new THREE.Mesh(new THREE.CylinderGeometry(0.008, 0.010, 0.062, s14), glassMat);
    stem.position.y = 0.031;
    const bowl = new THREE.Mesh(new THREE.ConeGeometry(0.038, 0.056, s20), liqMat);
    bowl.rotation.z = Math.PI;
    bowl.position.y = 0.062 + 0.028;
    const olive = new THREE.Mesh(new THREE.SphereGeometry(0.007, s12, 10), oliveMat);
    olive.position.y = 0.062 + 0.056 + 0.007;
    grp.add(stem, bowl, olive);
  } else if (prop.kind === 'scannerPad') {
    const c = prop.color;
    const bodyMat = makeMat({
      color: { r: 38, g: 44, b: 54 }, roughness: 380, metalness: 780,
      emissive: { r: 0, g: 0, b: 0 }, emissiveIntensity: 0, opacity: 1000, texture: 'solid'
    }, elemBytes, renderCtx);
    const scrMat = makeMat({
      color: c, roughness: 200, metalness: 100,
      emissive: c, emissiveIntensity: 1200, opacity: 1000, texture: 'neon'
    }, elemBytes, renderCtx);
    const pad = new THREE.Mesh(new THREE.BoxGeometry(0.072, 0.114, 0.022), bodyMat);
    pad.position.y = 0.057;
    const scr = new THREE.Mesh(new THREE.BoxGeometry(0.058, 0.094, 0.026), scrMat);
    scr.position.y = 0.057;
    grp.add(pad, scr);
  }

  return grp;
}

/**
 * Build a real-time undulating, zero-GC smooth tubular Noodly Arm strictly honoring
 * BOTH the Lean 4 `noodle_convex_wave_sound` envelope AND the `MeshLOD` GPU memory budget!
 */
export function buildNoodleArmObject(elem, boxCenter, animators, renderCtx) {
  const p = elem.prim;
  const grp = new THREE.Group();
  const lodKey = (renderCtx && renderCtx.lod) || 'medium';
  const lodCfg = LOD_NOODLE[lodKey] || LOD_NOODLE.medium;
  const elemBytes = (elem.provenGeomBytes && elem.provenGeomBytes[lodKey]) || 16384;

  const S = new THREE.Vector3(
    p.shoulder.x * MM - boxCenter.x,
    p.shoulder.y * MM - boxCenter.y,
    p.shoulder.z * MM - boxCenter.z
  );
  const H = new THREE.Vector3(
    p.handBase.x * MM - boxCenter.x,
    p.handBase.y * MM - boxCenter.y,
    p.handBase.z * MM - boxCenter.z
  );
  const ax = p.ampX * MM;
  const ay = p.ampY * MM;
  const az = p.ampZ * MM;
  const rTube = p.tubeRadiusMm * MM;
  const rHand = p.handRadiusMm * MM;
  const omega = (p.freqMHz / 1000) * Math.PI * 2;
  const phase = p.phaseMrad / 1000;
  const outward = Math.sign(H.x - S.x);
  const facing = Math.sign(H.z - S.z);

  const armMat = makeMat(elem.mat, elemBytes, renderCtx);
  const skinMat = makeMat({
    color: p.skinColor, roughness: 620, metalness: 0,
    emissive: { r: 0, g: 0, b: 0 }, emissiveIntensity: 0, opacity: 1000, texture: 'solid'
  }, elemBytes, renderCtx);

  const capSegs = Math.min(16, lodCfg.segCap);
  const shoulderCap = new THREE.Mesh(new THREE.SphereGeometry(rTube, capSegs, 12), armMat);
  shoulderCap.position.copy(S);
  shoulderCap.castShadow = elem.castShadow;
  grp.add(shoulderCap);

  const handGrp = new THREE.Group();
  const handSphere = new THREE.Mesh(new THREE.SphereGeometry(rHand, capSegs, 14), skinMat);
  handSphere.castShadow = elem.castShadow;
  handGrp.add(handSphere);
  const propObj = buildNoodleProp(p.prop, elemBytes, lodCfg.segCap, renderCtx);
  if (propObj) {
    propObj.position.y = rHand;
    handGrp.add(propObj);
  }
  grp.add(handGrp);

  const SEGS = lodCfg.segs;
  const RAD = lodCfg.rad;
  const vertCount = (SEGS + 1) * (RAD + 1);
  const positions = new Float32Array(vertCount * 3);
  const normals = new Float32Array(vertCount * 3);
  const uvs = new Float32Array(vertCount * 2);
  const indices = [];

  for (let i = 0; i <= SEGS; i++) {
    for (let j = 0; j <= RAD; j++) {
      const uvIdx = (i * (RAD + 1) + j) * 2;
      uvs[uvIdx] = i / SEGS;
      uvs[uvIdx + 1] = j / RAD;
    }
  }

  for (let i = 0; i < SEGS; i++) {
    for (let j = 0; j < RAD; j++) {
      const a = i * (RAD + 1) + j;
      const b = (i + 1) * (RAD + 1) + j;
      const c = (i + 1) * (RAD + 1) + (j + 1);
      const d = i * (RAD + 1) + (j + 1);
      // Outward-facing CCW winding: (d - a) x (b - a) = (+B) x (+T) = +N
      indices.push(a, d, b, b, d, c);
    }
  }

  const tubeGeo = new THREE.BufferGeometry();
  tubeGeo.setAttribute('position', new THREE.BufferAttribute(positions, 3));
  tubeGeo.setAttribute('normal', new THREE.BufferAttribute(normals, 3));
  tubeGeo.setAttribute('uv', new THREE.BufferAttribute(uvs, 2));
  tubeGeo.setIndex(indices);

  const tubeMesh = new THREE.Mesh(tubeGeo, armMat);
  tubeMesh.userData.contactRing = RAD + 1;
  tubeMesh.castShadow = elem.castShadow;
  tubeMesh.receiveShadow = true;
  grp.add(tubeMesh);

  const pts = Array.from({ length: SEGS + 1 }, () => new THREE.Vector3());
  const tangent = new THREE.Vector3();
  const normal = new THREE.Vector3();
  const binormal = new THREE.Vector3();
  const upRef = new THREE.Vector3(0, 1, 0);
  const altRef = new THREE.Vector3(0, 0, 1);

  const cosRing = new Float32Array(RAD + 1);
  const sinRing = new Float32Array(RAD + 1);
  for (let j = 0; j <= RAD; j++) {
    const a = (j / RAD) * Math.PI * 2;
    cosRing[j] = Math.cos(a);
    sinRing[j] = Math.sin(a);
  }

  function updateNoodle(t, speedScale) {
    // One planar quadratic arc. Each displacement interpolates two values in
    // [-1, 1], preserving the per-axis bound used by noodle_convex_wave_sound.
    const beat = omega * t * speedScale + phase;
    const sway = Math.sin(beat);
    const reach = Math.sin(beat - 0.55);
    const bend = 0.82 + 0.16 * Math.cos(beat - 0.85);
    for (let i = 0; i <= SEGS; i++) {
      const u = i / SEGS;
      const wx = (1 - u) * outward * 0.85 + u * 0.36 * sway;
      const wy = -(1 - u) * bend + u * 0.62 * sway;
      const wz = -(1 - u) * facing * 0.75 + u * 0.55 * reach;
      pts[i].set(
        S.x + u * (H.x - S.x + ax * wx),
        S.y + u * (H.y - S.y + ay * wy),
        S.z + u * (H.z - S.z + az * wz)
      );
    }

    handGrp.position.copy(pts[SEGS]);

    tangent.subVectors(pts[1], pts[0]).normalize();
    const ref = Math.abs(tangent.y) > 0.9 ? altRef : upRef;
    binormal.crossVectors(tangent, ref).normalize();
    normal.crossVectors(binormal, tangent).normalize();
    binormal.crossVectors(tangent, normal).normalize();

    for (let i = 0; i <= SEGS; i++) {
      if (i > 0) {
        if (i < SEGS) tangent.subVectors(pts[i + 1], pts[i - 1]).normalize();
        else tangent.subVectors(pts[SEGS], pts[SEGS - 1]).normalize();
        const dot = normal.dot(tangent);
        normal.addScaledVector(tangent, -dot);
        if (normal.lengthSq() < 1e-6) {
          const r2 = Math.abs(tangent.y) > 0.9 ? altRef : upRef;
          normal.crossVectors(tangent, r2);
        }
        normal.normalize();
        binormal.crossVectors(tangent, normal).normalize();
      }

      const cx = pts[i].x, cy = pts[i].y, cz = pts[i].z;
      const nx = normal.x, ny = normal.y, nz = normal.z;
      const bx = binormal.x, by = binormal.y, bz = binormal.z;
      const u = i / SEGS;
      const rad = rTube * (1.0 - 0.14 * u);

      for (let j = 0; j <= RAD; j++) {
        const c = cosRing[j], s = sinRing[j];
        const dx = nx * c + bx * s;
        const dy = ny * c + by * s;
        const dz = nz * c + bz * s;
        const idx = (i * (RAD + 1) + j) * 3;
        positions[idx]     = cx + dx * rad;
        positions[idx + 1] = cy + dy * rad;
        positions[idx + 2] = cz + dz * rad;
        normals[idx]       = dx;
        normals[idx + 1]   = dy;
        normals[idx + 2]   = dz;
      }
    }

    tubeGeo.attributes.position.needsUpdate = true;
    tubeGeo.attributes.normal.needsUpdate = true;
  }

  updateNoodle(0, 1);
  animators.push(updateNoodle);
  return grp;
}
