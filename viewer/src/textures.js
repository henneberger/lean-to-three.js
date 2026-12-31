import * as THREE from 'three';

const textureCache = new Map();

function makeCanvas(w = 512, h = 512) {
  const c = document.createElement('canvas');
  c.width = w;
  c.height = h;
  return c;
}

function createProceduralTexture(kind, texRes = 512) {
  if (texRes <= 0 || kind === 'solid' || kind === 'neon' || kind === 'glass') {
    return null;
  }
  const cacheKey = `${kind}@${texRes}`;
  if (textureCache.has(cacheKey)) return textureCache.get(cacheKey);

  const canvas = makeCanvas(texRes, texRes);
  const ctx = canvas.getContext('2d');
  ctx.save();
  ctx.scale(texRes / 512, texRes / 512);

  if (kind === 'woodFloor' || kind === 'woodDark' || kind === 'woodWarm') {
    ctx.fillStyle = '#dcd4ca';
    ctx.fillRect(0, 0, 512, 512);
    const planks = kind === 'woodFloor' ? 8 : 4;
    const plankH = 512 / planks;
    for (let i = 0; i < planks; i++) {
      const shade = 200 + ((i * 37) % 36);
      ctx.fillStyle = `rgb(${shade}, ${shade - 8}, ${shade - 16})`;
      ctx.fillRect(0, i * plankH, 512, plankH - 2);
      // Wood grain streaks
      for (let g = 0; g < 22; g++) {
        const y = i * plankH + ((g * 29 + i * 13) % Math.floor(plankH - 4)) + 1;
        ctx.fillStyle = g % 2 === 0 ? 'rgba(60,35,20,0.08)' : 'rgba(255,245,230,0.06)';
        ctx.fillRect(0, y, 512, 1.5);
      }
      // Plank seam
      ctx.fillStyle = 'rgba(30, 18, 12, 0.35)';
      ctx.fillRect(0, (i + 1) * plankH - 2, 512, 2);
      if (kind === 'woodFloor') {
        const jointX = ((i * 193 + 90) % 420) + 40;
        ctx.fillRect(jointX, i * plankH, 2, plankH);
      }
    }
  } else if (kind === 'marble') {
    ctx.fillStyle = '#f2f0ec';
    ctx.fillRect(0, 0, 512, 512);
    for (let v = 0; v < 26; v++) {
      ctx.strokeStyle = v % 3 === 0 ? 'rgba(130, 134, 144, 0.18)' : 'rgba(175, 170, 162, 0.14)';
      ctx.lineWidth = 1 + (v % 3);
      ctx.beginPath();
      let x = (v * 67) % 512;
      let y = 0;
      ctx.moveTo(x, y);
      for (let s = 0; s < 8; s++) {
        x += Math.sin(v * 1.7 + s * 0.9) * 34;
        y += 64;
        ctx.lineTo(x, y);
      }
      ctx.stroke();
    }
  } else if (kind === 'checkerTile') {
    const cells = 8;
    const sz = 512 / cells;
    for (let r = 0; r < cells; r++) {
      for (let c = 0; c < cells; c++) {
        const even = (r + c) % 2 === 0;
        ctx.fillStyle = even ? '#d4dbe6' : '#aeb9c8';
        ctx.fillRect(c * sz, r * sz, sz, sz);
        ctx.strokeStyle = 'rgba(20, 34, 52, 0.35)';
        ctx.lineWidth = 2;
        ctx.strokeRect(c * sz + 1, r * sz + 1, sz - 2, sz - 2);
      }
    }
  } else if (kind === 'stone') {
    ctx.fillStyle = '#ded9cf';
    ctx.fillRect(0, 0, 512, 512);
    const rows = 8;
    const cols = 4;
    const rw = 512 / cols;
    const rh = 512 / rows;
    for (let r = 0; r < rows; r++) {
      const off = (r % 2) * (rw / 2);
      for (let c = -1; c <= cols; c++) {
        const v = 212 + (((r * 17 + c * 31) & 15) * 2);
        ctx.fillStyle = `rgb(${v}, ${v - 4}, ${v - 10})`;
        ctx.fillRect(c * rw + off + 2, r * rh + 2, rw - 4, rh - 4);
      }
    }
    // Subtle speckle
    for (let i = 0; i < 650; i++) {
      const x = (i * 97) % 512;
      const y = (i * 151) % 512;
      ctx.fillStyle = i % 2 === 0 ? 'rgba(80,74,66,0.08)' : 'rgba(255,255,255,0.09)';
      ctx.fillRect(x, y, 3, 3);
    }
  } else if (kind === 'leather') {
    ctx.fillStyle = '#d4ceca';
    ctx.fillRect(0, 0, 512, 512);
    // Subtle diamond tufting pattern
    const step = 64;
    ctx.strokeStyle = 'rgba(30, 12, 12, 0.16)';
    ctx.lineWidth = 2;
    for (let i = -512; i < 1024; i += step) {
      ctx.beginPath();
      ctx.moveTo(i, 0);
      ctx.lineTo(i + 512, 512);
      ctx.stroke();
      ctx.beginPath();
      ctx.moveTo(i + 512, 0);
      ctx.lineTo(i, 512);
      ctx.stroke();
    }
    for (let y = 0; y <= 512; y += step / 2) {
      for (let x = 0; x <= 512; x += step) {
        const ox = ((y / (step / 2)) % 2) * (step / 2);
        ctx.fillStyle = 'rgba(25, 10, 10, 0.22)';
        ctx.beginPath();
        ctx.arc(x + ox, y, 4, 0, Math.PI * 2);
        ctx.fill();
      }
    }
  } else if (kind === 'brushedMetal' || kind === 'brass') {
    ctx.fillStyle = '#e0e2e6';
    ctx.fillRect(0, 0, 512, 512);
    for (let y = 0; y < 512; y += 2) {
      const alpha = ((y * 19) % 10) * 0.008;
      ctx.fillStyle = y % 4 === 0 ? `rgba(255,255,255,${alpha})` : `rgba(30,36,44,${alpha})`;
      ctx.fillRect(0, y, 512, 1.5);
    }
  } else if (kind === 'fabric') {
    ctx.fillStyle = '#e4e2df';
    ctx.fillRect(0, 0, 512, 512);
    for (let y = 0; y < 512; y += 4) {
      ctx.fillStyle = 'rgba(0,0,0,0.045)';
      ctx.fillRect(0, y, 512, 1.5);
    }
    for (let x = 0; x < 512; x += 4) {
      ctx.fillStyle = 'rgba(255,255,255,0.045)';
      ctx.fillRect(x, 0, 1.5, 512);
    }
  } else if (kind === 'foliage') {
    ctx.fillStyle = '#cfd9cc';
    ctx.fillRect(0, 0, 512, 512);
    for (let i = 0; i < 420; i++) {
      const x = (i * 113) % 512;
      const y = (i * 197) % 512;
      ctx.fillStyle = i % 2 === 0 ? 'rgba(30, 80, 35, 0.14)' : 'rgba(220, 255, 200, 0.12)';
      ctx.beginPath();
      ctx.arc(x, y, 10 + (i % 10), 0, Math.PI * 2);
      ctx.fill();
    }
  } else if (kind === 'hologram') {
    ctx.fillStyle = '#cceeff';
    ctx.fillRect(0, 0, 512, 512);
    for (let y = 0; y < 512; y += 8) {
      ctx.fillStyle = 'rgba(255,255,255,0.28)';
      ctx.fillRect(0, y, 512, 2);
    }
  }

  ctx.restore();
  const tex = new THREE.CanvasTexture(canvas);
  tex.wrapS = THREE.RepeatWrapping;
  tex.wrapT = THREE.RepeatWrapping;
  tex.colorSpace = THREE.SRGBColorSpace;
  tex.anisotropy = texRes >= 512 ? 4 : 2;
  textureCache.set(cacheKey, tex);
  return tex;
}

export function clearTextureCache() {
  for (const tex of textureCache.values()) {
    if (tex) tex.dispose();
  }
  textureCache.clear();
}

export function buildMaterial(matSpec, repeatX = 1, repeatY = 1, texRes = 512) {
  const color = new THREE.Color(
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
  const transparent = opacity < 0.99;

  let map = createProceduralTexture(matSpec.texture, texRes);
  if (map && (repeatX !== 1 || repeatY !== 1)) {
    map = map.clone();
    map.needsUpdate = true;
    map.repeat.set(repeatX, repeatY);
  }

  // Preserve rich saturated neon & hologram color under ACESFilmic tone mapping
  const emissiveScale = (matSpec.texture === 'neon' || matSpec.texture === 'hologram') ? 0.52 : 0.72;
  return new THREE.MeshStandardMaterial({
    color,
    roughness: matSpec.roughness / 1000,
    metalness: matSpec.metalness / 1000,
    emissive,
    emissiveIntensity: (matSpec.emissiveIntensity / 1000) * emissiveScale,
    opacity,
    transparent,
    map: map || null,
    side: THREE.FrontSide
  });
}
