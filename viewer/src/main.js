import { createExplorer } from './explore.js';
import * as THREE from 'three';
import { OrbitControls } from 'three/examples/jsm/controls/OrbitControls.js';
import { buildThreeScene } from './sceneBuilder.js';
import { computeBudgetBreakdown } from './shaderRuntime.js';

import axiomBarData from './generated/axiom-bar.json';
import orbitalDeckData from './generated/orbital-deck.json';
import automatonPlazaData from './generated/automaton-plaza.json';
import SHADERS from './generated/shaders.json';
import PROFILES from './generated/profiles.json';

const SCENES = [axiomBarData, orbitalDeckData, automatonPlazaData];
const MM = 0.001;

if (import.meta.env.DEV) document.querySelector("#download").href = "/dist/Veri3D.zip";
const params = new URLSearchParams(window.location.search);
const initSceneId   = params.get('scene')   || 'axiom-bar';
const initCamIdx    = parseInt(params.get('cam') || '0', 10);
const initShaderId  = params.get('shader')  || 'pbr_standard';
const initProfileId = params.get('profile') || 'desktop_128mb';
const fixedTimeParam = params.get('t');
const initOverlay   = params.get('overlay') === '1';
const initZones     = params.get('zones')   === '1';
const hideHud       = params.get('hud')     === '0';

if (hideHud) document.body.classList.add('hud-hidden');

// Renderer setup
const rootEl = document.getElementById('canvas-root');
const renderer = new THREE.WebGLRenderer({ antialias: true, preserveDrawingBuffer: true });
renderer.setPixelRatio(Math.min(window.devicePixelRatio, 2));
renderer.setSize(window.innerWidth, window.innerHeight);
renderer.shadowMap.enabled = true;
renderer.shadowMap.type = THREE.PCFSoftShadowMap;
renderer.toneMapping = THREE.ACESFilmicToneMapping;
renderer.toneMappingExposure = 1.15;
renderer.outputColorSpace = THREE.SRGBColorSpace;
rootEl.appendChild(renderer.domElement);

const camera = new THREE.PerspectiveCamera(50, window.innerWidth / window.innerHeight, 0.1, 50);
const controls = new OrbitControls(camera, renderer.domElement);
controls.enableDamping = true;
controls.dampingFactor = 0.07;
controls.maxDistance = 16;

// Global app state
let currentData = null;
let currentShader = SHADERS.find(s => s.id === initShaderId) || SHADERS[0];
let currentProfile = PROFILES.find(p => p.id === initProfileId) || PROFILES[2];
let overrides = {}; // optional user overrides: { lod, shadowRes }
let currentBudget = null;
let built = null;
let playing = fixedTimeParam === null;
let simTime = fixedTimeParam !== null ? parseFloat(fixedTimeParam) : 0;
let speedScale = 1.0;
let showSwept = initOverlay;
let showZones = initZones;
let activeCamIdx = 0;
let camTween = null;

// UI refs
const sceneTabsEl = document.getElementById('scene-tabs');
const camBtnsEl = document.getElementById('camera-buttons');
const btnOverlay = document.getElementById('btn-overlay');
const btnZones = document.getElementById('btn-zones');
const btnPlay = document.getElementById('btn-play');
const toastEl = document.getElementById('interaction-toast');
const shaderPillsEl = document.getElementById('shader-pills');
const profilePillsEl = document.getElementById('profile-pills');
const lodPillsEl = document.getElementById('lod-pills');
const shadowPillsEl = document.getElementById('shadow-pills');
const heatmapLegendEl = document.getElementById('heatmap-legend');

function fmtMB(bytes) {
  return (bytes / (1024 * 1024)).toFixed(2) + ' MB';
}

function setToast(msg) {
  toastEl.textContent = msg;
}

const explorer = createExplorer(camera, renderer.domElement, controls,
  () => applyCamera(activeCamIdx, true),
  () => {
    camTween = null;
    for (const b of camBtnsEl.children) b.classList.remove('active');
  });

function applyCamera(camIdx, instant = false) {
  if (explorer.active) {
    explorer.exit();
    instant = true;
  }
  if (!currentData) return;
  const idx = Math.max(0, Math.min(currentData.cameras.length - 1, camIdx));
  activeCamIdx = idx;
  const preset = currentData.cameras[idx];
  const targetPos = new THREE.Vector3(preset.pos.x * MM, preset.pos.y * MM, preset.pos.z * MM);
  const targetLook = new THREE.Vector3(preset.target.x * MM, preset.target.y * MM, preset.target.z * MM);

  camera.fov = preset.fovDeg;
  camera.near = preset.nearMm * MM;
  camera.far = preset.farMm * MM;
  camera.updateProjectionMatrix();

  if (instant) {
    camera.position.copy(targetPos);
    controls.target.copy(targetLook);
    controls.update();
    camTween = null;
  } else {
    camTween = {
      t: 0,
      dur: 0.85,
      fromPos: camera.position.clone(),
      toPos: targetPos,
      fromLook: controls.target.clone(),
      toLook: targetLook
    };
  }

  Array.from(camBtnsEl.children).forEach((el, i) => {
    el.classList.toggle('active', i === idx);
  });
}

function renderOptionsUI() {
  // 1. Shader pills
  shaderPillsEl.innerHTML = '';
  for (const sh of SHADERS) {
    const b = document.createElement('button');
    b.className = 'opt-pill' + (sh.id === currentShader.id ? ' active' : '');
    b.textContent = sh.shortName;
    b.onclick = () => {
      currentShader = sh;
      rebuildActiveScene(true);
    };
    shaderPillsEl.appendChild(b);
  }
  document.getElementById('shader-desc').textContent = currentShader.description;

  // 2. Profile pills
  profilePillsEl.innerHTML = '';
  for (const prof of PROFILES) {
    const b = document.createElement('button');
    b.className = 'opt-pill' + (prof.id === currentProfile.id ? ' active' : '');
    b.textContent = prof.shortName;
    b.onclick = () => {
      currentProfile = prof;
      overrides = {}; // reset custom overrides to Lean-certified tier
      rebuildActiveScene(true);
    };
    profilePillsEl.appendChild(b);
  }

  // 3. LOD override pills
  const activeLod = overrides.lod || currentProfile.lod;
  lodPillsEl.innerHTML = '';
  for (const lod of ['low', 'medium', 'high']) {
    const b = document.createElement('button');
    b.className = 'mini-pill' + (activeLod === lod ? ' active' : '');
    b.textContent = lod === 'medium' ? 'Med' : lod[0].toUpperCase() + lod.slice(1);
    b.onclick = () => {
      overrides.lod = lod;
      rebuildActiveScene(true);
    };
    lodPillsEl.appendChild(b);
  }

  // 4. Shadow map resolution override pills
  const activeShadow = overrides.shadowRes !== undefined ? overrides.shadowRes : currentProfile.shadowRes;
  shadowPillsEl.innerHTML = '';
  for (const res of [0, 512, 1024]) {
    const b = document.createElement('button');
    b.className = 'mini-pill' + (activeShadow === res ? ' active' : '');
    b.textContent = res === 0 ? 'Off' : `${res}px`;
    b.onclick = () => {
      overrides.shadowRes = res;
      rebuildActiveScene(true);
    };
    shadowPillsEl.appendChild(b);
  }

  // 5. Update VRAM Budget Gauge & Shader Proof Box
  if (!currentBudget || !built) return;
  const b = currentBudget;
  const cap = b.maxVramBytes;
  const pct = (bytes) => Math.min(100, (bytes / cap) * 100).toFixed(2) + '%';

  const pill = document.getElementById('opt-cert-pill');
  if (b.withinBudget) {
    pill.className = 'verified-pill';
    pill.textContent = b.leanKernelCertified ? '✓ QED KERNEL' : '✓ WITHIN CAP';
  } else {
    pill.className = 'verified-pill fail';
    pill.textContent = '✗ OVER BUDGET';
  }

  const sumEl = document.getElementById('vram-summary');
  sumEl.textContent = `${fmtMB(b.totalVramBytes)} / ${fmtMB(cap)}`;
  sumEl.className = b.withinBudget ? '' : 'over';

  document.getElementById('bar-geom').style.width = pct(b.geomBytes + b.uniformBytes);
  document.getElementById('bar-tex').style.width  = pct(b.matTexBytes + b.guiTexBytes);
  document.getElementById('bar-shad').style.width = pct(b.shadowBytes);
  document.getElementById('bar-fb').style.width   = pct(b.framebufferBytes);

  document.getElementById('vram-breakdown').innerHTML = `
    <span><i style="background:#36d6ff"></i>Geom: ${fmtMB(b.geomBytes)}</span>
    <span><i style="background:#46f0a8"></i>Tex: ${fmtMB(b.matTexBytes + b.guiTexBytes)}</span>
    <span><i style="background:#ffb83c"></i>Shad: ${fmtMB(b.shadowBytes)}</span>
    <span><i style="background:#b17bff"></i>FB: ${fmtMB(b.framebufferBytes)}</span>
  `;

  // Empirical soundness cross-check: actual live Three.js BufferGeometry bytes <= Lean proven geomBytes!
  const actualGeom = built.liveMemory.actualGeomBytes;
  const geomSound = actualGeom <= b.geomBytes;
  const liveEl = document.getElementById('vram-live-check');
  if (!b.withinBudget) {
    const overMB = ((b.totalVramBytes - cap) / (1024 * 1024)).toFixed(2);
    liveEl.className = 'vram-live warn';
    liveEl.textContent = `✗ +${overMB} MB over ${currentProfile.shortName} cap (Lean rejects)`;
  } else {
    liveEl.className = geomSound ? 'vram-live' : 'vram-live warn';
    liveEl.textContent = geomSound
      ? `✓ Live WebGL Geom ${fmtMB(actualGeom)} ≤ Proven ${fmtMB(b.geomBytes)}`
      : `⚠ Live Geom ${fmtMB(actualGeom)} > ${fmtMB(b.geomBytes)}`;
  }

  // Shader static proof box
  const sh = currentShader;
  const lim = currentProfile.shaderLimits;
  document.getElementById('shader-proof-box').innerHTML =
    `<strong>Shader Proof [${sh.shortName}]:</strong><br>` +
    `Loops: ${sh.maxLoopIters}/${lim.maxLoopIters} (terminates) · ALU: ${sh.estimatedAluOps}/${lim.maxAluOps}<br>` +
    `Uniforms: ${sh.uniformBytes}B std140 · Tex: ${sh.textureUnits} · NaN-free ✓`;

  // Update right-panel proven triangles count for active LOD
  document.getElementById('m-tris').textContent = b.triangles.toLocaleString();

  // Heatmap legend visibility
  heatmapLegendEl.classList.toggle('hidden', sh.id !== 'vram_heatmap');
}

function rebuildActiveScene(preserveCamera = false) {
  if (!currentData) return;
  const savedPos = camera.position.clone();
  const savedTarget = controls.target.clone();

  currentBudget = computeBudgetBreakdown(currentData, currentProfile, currentShader, overrides);
  const budgetRatio = currentBudget.totalVramBytes / Math.max(1, currentBudget.maxVramBytes);

  renderer.shadowMap.enabled = currentBudget.shadowRes > 0;
  renderer.shadowMap.needsUpdate = true;

  built = buildThreeScene(currentData, {
    lod: currentBudget.lod,
    shadowRes: currentBudget.shadowRes,
    matTexRes: currentBudget.matTexRes,
    guiTexRes: currentBudget.guiTexRes,
    shaderSpec: currentShader,
    budgetRatio
  });
  built.sweptOverlayRoot.visible = showSwept;
  built.zoneOverlayRoot.visible = showZones;

  renderer.toneMappingExposure = currentShader.isCustomGlsl
    ? 1.05
    : (currentData.id === 'automaton-plaza' ? 1.05 : (currentData.id === 'orbital-deck' ? 1.18 : 1.24));

  for (const fn of built.animators) fn(simTime, speedScale);
  explorer.bind(built, currentData.room.interior);
  if (explorer.active) {
    explorer.update(0);
  } else if (preserveCamera) {
    camera.position.copy(savedPos);
    controls.target.copy(savedTarget);
    controls.update();
  } else {
    applyCamera(activeCamIdx, true);
  }

  renderOptionsUI();
}

function loadScene(sceneId, camIndex = 0) {
  const data = SCENES.find(s => s.id === sceneId) || SCENES[0];
  explorer.exit();
  currentData = data;
  activeCamIdx = camIndex;
  speedScale = 1.0;

  // Update Proof Certificate HUD
  const cert = data.proofCertificate;
  document.getElementById('scene-title').textContent = data.title;
  document.getElementById('scene-subtitle').textContent = data.subtitle;
  document.getElementById('m-pairs').textContent = cert.pairwiseCollisionProofs.toLocaleString();
  document.getElementById('m-bodies').textContent = cert.rigidBodies.toLocaleString();
  document.getElementById('m-anims').textContent = cert.animatedObjects.toLocaleString();

  // Tabs
  sceneTabsEl.innerHTML = '';
  for (const s of SCENES) {
    const b = document.createElement('button');
    b.className = 'tab-btn' + (s.id === data.id ? ' active' : '');
    b.textContent = s.title;
    b.onclick = () => loadScene(s.id, 0);
    sceneTabsEl.appendChild(b);
  }

  // Camera buttons
  camBtnsEl.innerHTML = '';
  data.cameras.forEach((cam, idx) => {
    const b = document.createElement('button');
    b.className = 'cam-btn' + (idx === camIndex ? ' active' : '');
    b.textContent = cam.name;
    b.onclick = () => applyCamera(idx, false);
    camBtnsEl.appendChild(b);
  });

  rebuildActiveScene(false);
  setToast('Try switching Shader Mode (VRAM Heatmap / Cel Toon / Hologram / MM Grid) or Memory Tier!');
}

// Interactive 3D GUI button actions
function handleGuiAction(btnState) {
  btnState.trigger();
  const act = btnState.actionId;
  setToast(`3D GUI Triggered: [${btnState.label}] → verified press stroke (${(btnState.travel * 1000).toFixed(0)}mm inside AABB)`);

  if (act.startsWith('order_') || act.startsWith('bar_') || act === 'booth_service') {
    const posPanel = built.dynamicPanels.get('pos_frame');
    if (posPanel) {
      posPanel.update('AXIOM 3D POS', [
        `ORDER QUEUED: ${btnState.label}`,
        'BARTENDER LEMMA SHAKING!',
        'COLLISIONS: 0  |  PROVEN QED'
      ]);
    }
    if (act === 'bar_neon') {
      built.dynamicLights.forEach(l => {
        if (l.userData.lightId === 'juke_neon') l.color.setHex(0xff55cc);
      });
    }
  } else if (act.startsWith('track_')) {
    const spk = built.dynamicPanels.get('juke_speaker');
    if (spk) spk.update('ACOUSTIC ENGINE', [`NOW PLAYING: ${btnState.label}`, 'BPM BOOSTED · EQ VERIFIED']);
    speedScale = act === 'track_synth' ? 1.55 : (act === 'track_swing' ? 1.35 : (act === 'track_lofi' ? 0.72 : 1.0));
  } else if (act === 'deck_alert') {
    built.dynamicLights.forEach(l => {
      if (l.userData.lightId !== 'sun_light') l.color.setHex(0xff3b4d);
    });
    const scr = built.dynamicPanels.get('center_screen');
    if (scr) scr.update('RED ALERT · SECTOR 7', ['SHIELDS: MAXIMUM', 'HULL CLIPS: 0 (PROVEN)', 'ALL CREW TO STATIONS']);
  } else if (act === 'deck_nominal') {
    built.dynamicLights.forEach(l => l.color.copy(l.userData.baseColor));
    const scr = built.dynamicPanels.get('center_screen');
    if (scr) scr.update('ORBITAL TELEMETRY · SECTOR 7', ['CONDITION: NOMINAL', 'ORRERY SYNC: LOCKED', 'ALL SWEPT VOLUMES DISJOINT']);
  } else if (act === 'deck_warp' || act === 'deck_orbit') {
    speedScale = speedScale > 1.5 ? 1.0 : 2.1;
  } else if (act === 'plaza_fountain') {
    applyCamera(0, false);
  } else if (act === 'plaza_clock') {
    applyCamera(1, false);
  } else if (act === 'plaza_garden' || act === 'plaza_drone') {
    applyCamera(3, false);
  }
}

// Raycaster for 3D GUI button clicking
const raycaster = new THREE.Raycaster();
const pointer = new THREE.Vector2();

function getHitButton(event) {
  if (!built) return null;
  const rect = renderer.domElement.getBoundingClientRect();
  pointer.x = ((event.clientX - rect.left) / rect.width) * 2 - 1;
  pointer.y = -((event.clientY - rect.top) / rect.height) * 2 + 1;
  raycaster.setFromCamera(pointer, camera);
  const hits = raycaster.intersectObjects(built.interactables, false);
  if (hits.length > 0 && hits[0].object.userData.guiButton) {
    return hits[0].object.userData.guiButton;
  }
  return null;
}

renderer.domElement.addEventListener('pointermove', (e) => {
  renderer.domElement.style.cursor = getHitButton(e) ? 'pointer' : 'grab';
});

renderer.domElement.addEventListener('click', (e) => {
  const btn = getHitButton(e);
  if (btn) handleGuiAction(btn);
});

function syncButtons() {
  btnOverlay.classList.toggle('active', showSwept);
  btnZones.classList.toggle('active', showZones);
  btnPlay.classList.toggle('active', playing);
  btnPlay.textContent = playing ? '⏸ Pause' : '▶ Play';
}

btnOverlay.onclick = () => {
  showSwept = !showSwept;
  if (built) built.sweptOverlayRoot.visible = showSwept;
  syncButtons();
};

btnZones.onclick = () => {
  showZones = !showZones;
  if (built) built.zoneOverlayRoot.visible = showZones;
  syncButtons();
};

btnPlay.onclick = () => {
  playing = !playing;
  syncButtons();
};

window.addEventListener('keydown', (e) => {
  if (e.target.tagName === 'SELECT') return;
  if (e.key === 'v' || e.key === 'V') btnOverlay.click();
  else if (e.key === 'z' || e.key === 'Z') btnZones.click();
  else if (e.key === 'h' || e.key === 'H') document.body.classList.toggle('hud-hidden');
  else if (e.key === 'm' || e.key === 'M') {
    currentShader = currentShader.id === 'vram_heatmap' ? SHADERS[0] : SHADERS.find(s => s.id === 'vram_heatmap');
    rebuildActiveScene(true);
  }
  else if (e.key === ' ') { e.preventDefault(); btnPlay.click(); }
  else if (e.key >= '1' && e.key <= '5') applyCamera(parseInt(e.key, 10) - 1, false);
});

window.addEventListener('resize', () => {
  camera.aspect = window.innerWidth / window.innerHeight;
  camera.updateProjectionMatrix();
  renderer.setSize(window.innerWidth, window.innerHeight);
});

// Expose deterministic test & verification API for automated capture + GPU memory soundness checks
window.__VERI3D__ = {
  loadScene,
  applyCamera,
  setShader(shaderId) {
    const sh = SHADERS.find(s => s.id === shaderId);
    if (sh) {
      currentShader = sh;
      rebuildActiveScene(true);
    }
  },
  setProfile(profileId, customOverrides = {}) {
    const prof = PROFILES.find(p => p.id === profileId);
    if (prof) {
      currentProfile = prof;
      overrides = { ...customOverrides };
      rebuildActiveScene(true);
    }
  },
  setOverlay(swept, zones) {
    showSwept = swept;
    showZones = zones;
    if (built) {
      built.sweptOverlayRoot.visible = swept;
      built.zoneOverlayRoot.visible = zones;
    }
    syncButtons();
  },
  setHud(visible) {
    document.body.classList.toggle('hud-hidden', !visible);
  },
  setTime(t) {
    playing = false;
    simTime = t;
    if (built) {
      for (const fn of built.animators) fn(simTime, speedScale);
      renderer.render(built.scene, camera);
    }
  },
  getMemoryAudit() {
    return {
      sceneId: currentData ? currentData.id : null,
      profileId: currentProfile.id,
      shaderId: currentShader.id,
      proven: currentBudget,
      live: built ? built.liveMemory : null
    };
  }
};

// Boot
syncButtons();
loadScene(initSceneId, initCamIdx);

const clock = new THREE.Clock();
function animate() {
  requestAnimationFrame(animate);
  const dt = Math.min(0.05, clock.getDelta());

  if (playing) {
    simTime += dt;
  }

  if (built) {
    for (const fn of built.animators) fn(simTime, speedScale);
    const seen = new Set();
    for (const obj of built.interactables) {
      const b = obj.userData.guiButton;
      if (b && !seen.has(b)) {
        seen.add(b);
        if (b.pressAnim > 0) {
          const old = b.capGroup.position.clone();
          b.tick(dt);
          if (built.scene.contactChange && !built.scene.contactChange(b.capGroup.parent)) {
            b.capGroup.position.copy(old);
            b.pressAnim = Math.max(b.pressAnim, 0.001);
          }
        }
      }
    }
  }

  if (camTween) {
    camTween.t += dt;
    const u = Math.min(1, camTween.t / camTween.dur);
    const ease = u < 0.5 ? 2 * u * u : 1 - Math.pow(-2 * u + 2, 2) / 2;
    camera.position.lerpVectors(camTween.fromPos, camTween.toPos, ease);
    controls.target.lerpVectors(camTween.fromLook, camTween.toLook, ease);
    if (u >= 1) camTween = null;
  }

  if (explorer.active) explorer.update(dt);
  else controls.update();
  if (built) renderer.render(built.scene, camera);
}

animate();
