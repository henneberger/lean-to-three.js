import * as THREE from 'three';
import { buildMaterial } from './textures.js';
import { createVerifiedShaderMaterial } from './shaderRuntime.js';

function rgbStr(c, alpha = 1) {
  return `rgba(${c.r}, ${c.g}, ${c.b}, ${alpha})`;
}

/** Map FaceDir to unit outward normal vector and Euler orientation for a +Z quad. */
export function faceTransform(facing) {
  switch (facing) {
    case 'posZ': return { normal: new THREE.Vector3(0, 0, 1),  rot: new THREE.Euler(0, 0, 0) };
    case 'negZ': return { normal: new THREE.Vector3(0, 0, -1), rot: new THREE.Euler(0, Math.PI, 0) };
    case 'posX': return { normal: new THREE.Vector3(1, 0, 0),  rot: new THREE.Euler(0, Math.PI / 2, 0) };
    case 'negX': return { normal: new THREE.Vector3(-1, 0, 0), rot: new THREE.Euler(0, -Math.PI / 2, 0) };
    case 'posY': return { normal: new THREE.Vector3(0, 1, 0),  rot: new THREE.Euler(-Math.PI / 2, 0, 0) };
    case 'negY': return { normal: new THREE.Vector3(0, -1, 0), rot: new THREE.Euler(Math.PI / 2, 0, 0) };
    default:     return { normal: new THREE.Vector3(0, 0, 1),  rot: new THREE.Euler(0, 0, 0) };
  }
}

/** Compute (faceW, faceH, faceDepth) of box (W, H, D) as seen from `facing`. */
function faceExtents(W, H, D, facing) {
  if (facing === 'posX' || facing === 'negX') return { fw: D, fh: H, fd: W };
  if (facing === 'posY' || facing === 'negY') return { fw: W, fh: D, fd: H };
  return { fw: W, fh: H, fd: D };
}

function drawPanelCanvas(title, lines, accent, bg, aspect, baseRes = 512) {
  const cw = Math.max(192, Math.round(baseRes * Math.min(1.8, Math.max(0.85, aspect))));
  const ch = Math.max(160, Math.round(cw / Math.max(0.55, Math.min(2.6, aspect))));
  const canvas = document.createElement('canvas');
  canvas.width = cw;
  canvas.height = ch;
  const ctx = canvas.getContext('2d');

  // Background gradient
  const grad = ctx.createLinearGradient(0, 0, 0, ch);
  grad.addColorStop(0, rgbStr(bg, 1));
  grad.addColorStop(1, `rgb(${Math.max(0, bg.r - 8)}, ${Math.max(0, bg.g - 8)}, ${Math.max(0, bg.b - 6)})`);
  ctx.fillStyle = grad;
  ctx.fillRect(0, 0, cw, ch);

  // Subtle scanlines
  ctx.fillStyle = 'rgba(255, 255, 255, 0.03)';
  for (let y = 0; y < ch; y += 6) ctx.fillRect(0, y, cw, 2);

  // Glowing accent border
  const pad = Math.round(Math.min(cw, ch) * 0.04);
  ctx.strokeStyle = rgbStr(accent, 0.92);
  ctx.lineWidth = Math.max(4, Math.round(Math.min(cw, ch) * 0.014));
  ctx.strokeRect(pad, pad, cw - pad * 2, ch - pad * 2);

  // Header bar with auto-fitted title size
  const headerH = Math.round(ch * 0.21);
  ctx.fillStyle = rgbStr(accent, 0.20);
  ctx.fillRect(pad + 2, pad + 2, cw - pad * 2 - 4, headerH);
  ctx.fillStyle = rgbStr(accent, 1);
  let titleSize = Math.round(headerH * 0.44);
  const maxTitleW = cw - pad * 2 - 84;
  ctx.font = `800 ${titleSize}px -apple-system, Inter, sans-serif`;
  const titleW = ctx.measureText(title).width;
  if (titleW > maxTitleW && titleW > 0) {
    titleSize = Math.max(14, Math.floor(titleSize * (maxTitleW / titleW)));
    ctx.font = `800 ${titleSize}px -apple-system, Inter, sans-serif`;
  }
  ctx.textAlign = 'left';
  ctx.textBaseline = 'middle';
  ctx.fillText(title, pad + 20, pad + headerH * 0.54);

  // Verified badge dot
  ctx.fillStyle = '#48f5b8';
  ctx.beginPath();
  ctx.arc(cw - pad - 24, pad + headerH * 0.5, Math.max(6, headerH * 0.13), 0, Math.PI * 2);
  ctx.fill();

  // Body lines with auto-fitted font size so text NEVER overflows panel border!
  const bodyTop = pad + headerH + Math.round(ch * 0.07);
  const availH = ch - bodyTop - pad - 12;
  const lineH = Math.min(Math.round(availH / Math.max(1, lines.length)), Math.round(ch * 0.145));
  let bodySize = Math.max(14, Math.round(lineH * 0.52));
  const maxBodyW = cw - pad * 2 - 44;
  ctx.font = `600 ${bodySize}px ui-monospace, SFMono-Regular, Menlo, monospace`;
  let widest = 0;
  for (const line of lines) {
    widest = Math.max(widest, ctx.measureText(line).width);
  }
  if (widest > maxBodyW && widest > 0) {
    bodySize = Math.max(12, Math.floor(bodySize * (maxBodyW / widest)));
    ctx.font = `600 ${bodySize}px ui-monospace, SFMono-Regular, Menlo, monospace`;
  }
  ctx.fillStyle = '#e7f0fb';
  lines.forEach((line, idx) => {
    ctx.fillText(line, pad + 22, bodyTop + idx * lineH + lineH * 0.42);
  });

  const tex = new THREE.CanvasTexture(canvas);
  tex.colorSpace = THREE.SRGBColorSpace;
  tex.anisotropy = 4;
  return tex;
}

function drawSignCanvas(text, subtext, glowColor, aspect, baseRes = 512) {
  const cw = Math.max(256, Math.round(baseRes * Math.min(2.2, Math.max(1.2, aspect))));
  const ch = Math.max(128, Math.round(cw / Math.max(1.4, Math.min(4.2, aspect))));
  const canvas = document.createElement('canvas');
  canvas.width = cw;
  canvas.height = ch;
  const ctx = canvas.getContext('2d');

  ctx.fillStyle = '#0c0a12';
  ctx.fillRect(0, 0, cw, ch);

  const pad = Math.round(ch * 0.09);
  ctx.strokeStyle = rgbStr(glowColor, 0.95);
  ctx.lineWidth = Math.max(5, Math.round(ch * 0.032));
  ctx.shadowColor = rgbStr(glowColor, 0.95);
  ctx.shadowBlur = 24;
  ctx.strokeRect(pad, pad, cw - pad * 2, ch - pad * 2);

  // Main neon title
  ctx.fillStyle = '#ffffff';
  ctx.shadowColor = rgbStr(glowColor, 1);
  ctx.shadowBlur = 28;
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  const mainSize = Math.min(Math.round(ch * 0.36), Math.round((cw * 0.84) / Math.max(5, text.length * 0.62)));
  ctx.font = `900 ${mainSize}px -apple-system, Inter, sans-serif`;
  ctx.fillText(text, cw / 2, subtext ? ch * 0.42 : ch * 0.52);

  if (subtext) {
    ctx.shadowBlur = 12;
    ctx.fillStyle = rgbStr(glowColor, 0.95);
    const subSize = Math.min(Math.round(ch * 0.16), Math.round((cw * 0.84) / Math.max(8, subtext.length * 0.58)));
    ctx.font = `700 ${subSize}px ui-monospace, SFMono-Regular, Menlo, monospace`;
    ctx.fillText(subtext, cw / 2, ch * 0.74);
  }

  const tex = new THREE.CanvasTexture(canvas);
  tex.colorSpace = THREE.SRGBColorSpace;
  tex.anisotropy = 4;
  return tex;
}

function drawButtonCanvas(label, accent, pressed = false, baseRes = 512) {
  const cw = Math.max(128, Math.round(baseRes * 0.5));
  const ch = Math.max(64, Math.round(baseRes * 0.25));
  const canvas = document.createElement('canvas');
  canvas.width = cw;
  canvas.height = ch;
  const ctx = canvas.getContext('2d');
  ctx.save();
  ctx.scale(cw / 512, ch / 220);

  ctx.fillStyle = pressed ? rgbStr(accent, 0.95) : `rgb(${Math.round(accent.r * 0.24)}, ${Math.round(accent.g * 0.24)}, ${Math.round(accent.b * 0.26)})`;
  ctx.fillRect(0, 0, 512, 220);

  ctx.strokeStyle = rgbStr(accent, 1);
  ctx.lineWidth = 14;
  ctx.strokeRect(10, 10, 512 - 20, 220 - 20);

  ctx.fillStyle = pressed ? '#0a0f18' : '#ffffff';
  ctx.shadowColor = rgbStr(accent, 0.8);
  ctx.shadowBlur = pressed ? 0 : 12;
  ctx.textAlign = 'center';
  ctx.textBaseline = 'middle';
  const fontSize = Math.min(68, Math.round(420 / Math.max(4, label.length * 0.62)));
  ctx.font = `800 ${fontSize}px -apple-system, Inter, sans-serif`;
  ctx.fillText(label, 256, 112);
  ctx.restore();

  const tex = new THREE.CanvasTexture(canvas);
  tex.colorSpace = THREE.SRGBColorSpace;
  tex.anisotropy = baseRes >= 512 ? 4 : 2;
  return tex;
}

function drawGaugeCanvas(label, valuePermille, accent, baseRes = 512) {
  const cw = Math.max(128, Math.round(baseRes * 0.5));
  const ch = Math.max(256, baseRes);
  const canvas = document.createElement('canvas');
  canvas.width = cw;
  canvas.height = ch;
  const ctx = canvas.getContext('2d');
  ctx.save();
  ctx.scale(cw / 256, ch / 512);

  ctx.fillStyle = '#0d1420';
  ctx.fillRect(0, 0, 256, 512);
  ctx.strokeStyle = rgbStr(accent, 0.85);
  ctx.lineWidth = 8;
  ctx.strokeRect(8, 8, 256 - 16, 512 - 16);

  // Label top
  ctx.fillStyle = '#e4eef8';
  ctx.font = '800 34px -apple-system, Inter, sans-serif';
  ctx.textAlign = 'center';
  ctx.fillText(label, 128, 54);

  // Segmented bar meter
  const barX = 48, barY = 82, barW = 256 - 96, barH = 340;
  ctx.fillStyle = 'rgba(255,255,255,0.08)';
  ctx.fillRect(barX, barY, barW, barH);

  const pct = Math.max(0, Math.min(1, valuePermille / 1000));
  const segs = 12;
  const lit = Math.round(pct * segs);
  const segH = barH / segs;
  for (let i = 0; i < segs; i++) {
    const sy = barY + barH - (i + 1) * segH + 4;
    ctx.fillStyle = i < lit ? rgbStr(accent, 0.95) : 'rgba(255,255,255,0.06)';
    ctx.fillRect(barX + 6, sy, barW - 12, segH - 8);
  }

  // Percentage bottom
  ctx.fillStyle = rgbStr(accent, 1);
  ctx.font = '800 36px ui-monospace, SFMono-Regular, Menlo, monospace';
  ctx.fillText(`${Math.round(pct * 100)}%`, 128, 512 - 34);
  ctx.restore();

  const tex = new THREE.CanvasTexture(canvas);
  tex.colorSpace = THREE.SRGBColorSpace;
  tex.anisotropy = baseRes >= 512 ? 4 : 2;
  return tex;
}

/**
 * Construct a verified 3D GUI widget strictly inscribed inside (W, H, D).
 * Zero Z-fighting: backing housing stops 2mm short of the front plane,
 * and the emissive front face sits flush at the front boundary with FrontSide.
 */
export function buildGuiWidget(elem, W, H, D, interactables, dynamicPanels, renderCtx) {
  const prim = elem.prim;
  const facing = prim.facing;
  const { normal, rot } = faceTransform(facing);
  const { fw, fh, fd } = faceExtents(W, H, D, facing);
  const group = new THREE.Group();
  const faceGap = Math.min(0.002, fd * 0.15);
  const guiRes = renderCtx.guiTexRes || 512;
  const isHeatmap = renderCtx.shaderSpec && renderCtx.shaderSpec.id === 'vram_heatmap';
  const totalElemBytes =
    (elem.provenGeomBytes ? elem.provenGeomBytes[renderCtx.lod] : 2048) +
    (elem.provenGuiTexBytes ? (elem.provenGuiTexBytes[String(guiRes)] || 0) : 0);

  const makeHousingMat = () => {
    if (renderCtx.shaderSpec && renderCtx.shaderSpec.isCustomGlsl) {
      return createVerifiedShaderMaterial(
        renderCtx.shaderSpec, elem.mat, totalElemBytes,
        renderCtx.maxMeshBytes, renderCtx.budgetRatio, renderCtx.lightDir, renderCtx.shaderUniforms
      );
    }
    return buildMaterial(elem.mat, 1, 1, renderCtx.matTexRes);
  };

  if (prim.kind === 'guiPanel' || prim.kind === 'guiSign' || prim.kind === 'guiGauge') {
    const backW = (facing === 'posX' || facing === 'negX') ? Math.max(0.001, W - faceGap) : W;
    const backH = (facing === 'posY' || facing === 'negY') ? Math.max(0.001, H - faceGap) : H;
    const backD = (facing === 'posZ' || facing === 'negZ') ? Math.max(0.001, D - faceGap) : D;
    const housingGeo = new THREE.BoxGeometry(backW, backH, backD);
    const housingMesh = new THREE.Mesh(housingGeo, makeHousingMat());
    housingMesh.position.copy(normal).multiplyScalar(-faceGap / 2);
    housingMesh.castShadow = elem.castShadow;
    housingMesh.receiveShadow = true;
    group.add(housingMesh);

    const screenGeo = new THREE.PlaneGeometry(fw * 0.96, fh * 0.96);
    if (isHeatmap) {
      const screenMesh = new THREE.Mesh(screenGeo, makeHousingMat());
      screenMesh.position.copy(normal).multiplyScalar(fd / 2);
      screenMesh.rotation.copy(rot);
      group.add(screenMesh);
      return group;
    }

    let tex, emissiveColor, emissiveInt;
    if (prim.kind === 'guiPanel') {
      tex = drawPanelCanvas(prim.title, prim.lines, prim.accent, prim.bg, fw / Math.max(0.01, fh), guiRes);
      emissiveColor = new THREE.Color(1, 1, 1);
      emissiveInt = 0.85;
    } else if (prim.kind === 'guiSign') {
      tex = drawSignCanvas(prim.text, prim.subtext, prim.glowColor, fw / Math.max(0.01, fh), guiRes);
      emissiveColor = new THREE.Color(1, 1, 1);
      emissiveInt = 1.45;
    } else {
      tex = drawGaugeCanvas(prim.label, prim.valuePermille, prim.accent, guiRes);
      emissiveColor = new THREE.Color(1, 1, 1);
      emissiveInt = 1.0;
    }
    const screenMat = new THREE.MeshStandardMaterial({
      map: tex,
      emissiveMap: tex,
      emissive: emissiveColor,
      emissiveIntensity: emissiveInt,
      roughness: 0.22,
      metalness: 0.1,
      side: THREE.FrontSide
    });
    const screenMesh = new THREE.Mesh(screenGeo, screenMat);
    screenMesh.position.copy(normal).multiplyScalar(fd / 2);
    screenMesh.rotation.copy(rot);
    group.add(screenMesh);

    if (prim.kind === 'guiPanel') {
      dynamicPanels.set(elem.id, {
        update(newTitle, newLines) {
          const newTex = drawPanelCanvas(newTitle, newLines, prim.accent, prim.bg, fw / Math.max(0.01, fh), guiRes);
          screenMat.map.dispose();
          screenMat.map = newTex;
          screenMat.emissiveMap = newTex;
          screenMat.needsUpdate = true;
        }
      });
    }
    return group;
  }

  if (prim.kind === 'guiButton') {
    const travel = Math.min(prim.pressTravelMm / 1000, fd * 0.45);
    const capThickness = Math.max(0.002, fd - travel);
    const baseRatio = Math.max(0.25, (fd - capThickness) / fd);
    const baseGeo = new THREE.BoxGeometry(
      (facing === 'posX' || facing === 'negX') ? fd * baseRatio : W,
      (facing === 'posY' || facing === 'negY') ? fd * baseRatio : H,
      (facing === 'posZ' || facing === 'negZ') ? fd * baseRatio : D
    );
    const baseMesh = new THREE.Mesh(baseGeo, makeHousingMat());
    baseMesh.position.copy(normal).multiplyScalar(-fd / 2 + (fd * baseRatio) / 2);
    group.add(baseMesh);

    const capGroup = new THREE.Group();
    const capDepth = Math.max(0.002, capThickness - faceGap);
    const capGeo = new THREE.BoxGeometry(
      (facing === 'posX' || facing === 'negX') ? capDepth : W * 0.9,
      (facing === 'posY' || facing === 'negY') ? capDepth : H * 0.9,
      (facing === 'posZ' || facing === 'negZ') ? capDepth : D * 0.9
    );
    const accentCol = new THREE.Color(prim.accent.r / 255, prim.accent.g / 255, prim.accent.b / 255);
    const capMat = isHeatmap
      ? makeHousingMat()
      : new THREE.MeshStandardMaterial({
          color: accentCol.clone().multiplyScalar(0.55),
          emissive: accentCol,
          emissiveIntensity: 0.45,
          roughness: 0.28,
          metalness: 0.35
        });
    const capMesh = new THREE.Mesh(capGeo, capMat);
    capMesh.position.copy(normal).multiplyScalar(fd / 2 - faceGap - capDepth / 2);
    capGroup.add(capMesh);

    const texIdle = isHeatmap ? null : drawButtonCanvas(prim.label, prim.accent, false, guiRes);
    const texPressed = isHeatmap ? null : drawButtonCanvas(prim.label, prim.accent, true, guiRes);
    const lblMat = isHeatmap
      ? makeHousingMat()
      : new THREE.MeshStandardMaterial({
          map: texIdle,
          emissiveMap: texIdle,
          emissive: new THREE.Color(1, 1, 1),
          emissiveIntensity: 0.95,
          roughness: 0.2,
          metalness: 0.1,
          side: THREE.FrontSide
        });
    const lblMesh = new THREE.Mesh(new THREE.PlaneGeometry(fw * 0.88, fh * 0.88), lblMat);
    lblMesh.position.copy(normal).multiplyScalar(fd / 2);
    lblMesh.rotation.copy(rot);
    capGroup.add(lblMesh);

    group.add(capGroup);

    const btnState = {
      id: elem.id,
      label: prim.label,
      actionId: prim.actionId,
      accent: prim.accent,
      capGroup,
      normal: normal.clone(),
      travel,
      pressAnim: 0,
      lblMat,
      texIdle,
      texPressed,
      capMat,
      trigger() {
        this.pressAnim = 1.0;
        if (this.texPressed) {
          this.lblMat.map = this.texPressed;
          this.lblMat.emissiveMap = this.texPressed;
          this.lblMat.needsUpdate = true;
        }
      },
      tick(dt) {
        if (this.pressAnim > 0) {
          this.pressAnim = Math.max(0, this.pressAnim - dt * 2.8);
          const inset = Math.sin(this.pressAnim * Math.PI) * this.travel;
          this.capGroup.position.copy(this.normal).multiplyScalar(-inset);
          if (this.pressAnim === 0 && this.texIdle) {
            this.lblMat.map = this.texIdle;
            this.lblMat.emissiveMap = this.texIdle;
            this.lblMat.needsUpdate = true;
          }
        }
      }
    };
    lblMesh.userData.guiButton = btnState;
    capMesh.userData.guiButton = btnState;
    interactables.push(lblMesh, capMesh);
    return group;
  }

  return group;
}
