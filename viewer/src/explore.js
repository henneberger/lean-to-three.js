import { createContacts } from './contact.js';
const MAX_STRIDE_ANGLE = 0.24;
import * as THREE from 'three';

// Proposed poses are committed only after the generated contact check.
export function createExplorer(camera, canvas, controls, onExit, onEnter) {
  const menu = document.querySelector('#view-mode');
  const hint = document.querySelector('#view-hint');
  const orbitHint = hint.textContent;
  const keys = new Set();
  const position = new THREE.Vector3();
  const offset = new THREE.Vector3();
  let world, room, actor, yaw, pitch, drag, moved, active = false;
  let contacts;

  // Seated models have horizontal thighs. Straighten them when leaving a seat,
  // keeping the original transforms so returning to orbit is lossless.
  let restPose = [];
  function stand() {
    if (!actor?.parts.has('thigh_l') || restPose.length) return;
    const hip = actor.boxes.get('pelvis').minY / 1000;
    const lift = room.minY / 1000 + 0.78 - hip;
    const facing = actor.yaw ? 1 : -1;
    for (const side of ['l', 'r']) {
      const thigh = actor.parts.get('thigh_' + side);
      const shin = actor.parts.get('shin_' + side);
      const shoe = actor.parts.get('shoe_' + side);
      for (const part of [thigh, shin, shoe]) {
        restPose.push([part, part.position.clone(), part.scale.clone(), part.rotation.clone()]);
      }
      const lower = actor.boxes.get('shin_' + side);
      const upper = actor.boxes.get('thigh_' + side);
      const shinHeight = (lower.maxY - lower.minY) / 1000;
      const thighLength = (upper.maxZ - upper.minZ) / 1000;
      thigh.rotation.x = Math.PI / 2;
      thigh.scale.z = 0.358 / thighLength;
      thigh.position.set(thigh.position.x, hip - 0.179, actor.origin.z);
      shin.scale.y = 0.358 / shinHeight;
      shin.position.set(shin.position.x, hip - 0.537, actor.origin.z);
      shoe.position.set(shoe.position.x, hip - 0.748, actor.origin.z + facing * 0.03);
    }
    position.y = actor.eyes.y + lift;
  }

  // Rotate each leg and its shoe around the hip using actual ground travel.
  const hipAxis = new THREE.Vector3(1, 0, 0);
  const legs = [];
  let stride = 0, swing = 0;
  function stepLegs(distance, dt) {
    if (!legs.length && distance > 0) {
      for (const side of ['l', 'r']) {
        const names = actor.parts.has('leg_l') ? ['leg', 'shoe'] : ['thigh', 'shin', 'shoe'];
        const pivot = new THREE.Vector3(actor.origin.x, actor.boxes.get('pelvis').minY / 1000, actor.origin.z);
        for (const name of names) {
          const part = actor.parts.get(name + '_' + side);
          const shoe = name === 'shoe' ? actor.boxes.get('shoe_' + side) : null;
          legs.push({ part, pivot, shoe, sign: side === 'l' ? 1 : -1,
            pos: part.position.clone(), angle: part.rotation.x });
        }
      }
    }
    stride += distance * 5.2;
    swing = THREE.MathUtils.damp(swing, distance > 0 ? MAX_STRIDE_ANGLE : 0, 16, dt);
    for (const { part, pos, pivot, shoe, sign, angle } of legs) {
      const bend = sign * swing * Math.sin(stride);
      part.rotation.x = angle + bend;
      part.position.copy(pos).sub(pivot).applyAxisAngle(hipAxis, bend).add(pivot);
      if (shoe) {
        const halfHeight = ((shoe.maxY - shoe.minY) * Math.cos(bend) +
          (shoe.maxZ - shoe.minZ) * Math.abs(Math.sin(bend))) / 2000;
        const floor = room.minY / 1000 - (position.y - actor.eyes.y);
        part.position.y = Math.max(part.position.y, floor + halfHeight);
      }
    }
  }

  function clearBody() {
    if (world) world.scene.contactChange = null;
    contacts = null;
    for (const { part, pos, angle } of legs) {
      part.position.copy(pos);
      part.rotation.x = angle;
    }
    legs.length = 0;
    stride = swing = 0;
    for (const [part, pos, scale, rot] of restPose) {
      part.position.copy(pos);
      part.scale.copy(scale);
      part.rotation.copy(rot);
    }
    restPose = [];
    if (!actor) return;
    actor.body.position.set(0, 0, 0);
    actor.body.rotation.y = 0;
    actor = null;
  }

  function exit() {
    if (!active) return;
    clearBody();
    document.body.classList.remove('exploring');
    active = false;
    controls.enabled = true;
    releaseKeys();
    drag = null;
    menu.value = '';
    menu.classList.remove('active');
    hint.textContent = orbitHint;
    controls.target.set(0, 0, -1).applyQuaternion(camera.quaternion).add(camera.position);
  }

  function place(x, z, angle) {
    if (!actor) return;
    const body = actor.body;
    body.rotation.y = angle;
    offset.copy(actor.origin).applyQuaternion(body.quaternion);
    body.position.set(x - offset.x, position.y - actor.eyes.y, z - offset.z);
  }

  // Standing up and switching view are discrete placements, never a walk
  // through the furniture. Try nearby locations in order of distance.
  function spawn() {
    const angle = actor?.body.rotation.y ?? 0;
    const x = position.x, z = position.z;
    const attempt = (px,pz) => {
      place(px,pz,angle);
      const next = contacts.trial(px,pz,true);
      if (!next) return false;
      contacts.commit(next);
      position.x = px;
      position.z = pz;
      return true;
    };
    if (attempt(x,z)) return true;
    for (let i=1; i<=48; i++) {
      const r = i * 0.075;
      for (let j=0; j<16; j++) {
        const t = yaw + j * Math.PI / 8;
        if (attempt(x-r*Math.sin(t), z-r*Math.cos(t))) return true;
      }
    }
    onExit();
    return false;
  }

  function attach() {
    actor = world.characters.find(c => c.id === menu.value);
    document.body.classList.add('exploring');
    contacts = createContacts(world,actor,room);
    world.scene.contactChange = contacts.change;
  }

  function enter() {
    if (!menu.value) return onExit();
    menu.blur();
    clearBody();
    attach();
    onEnter();
    active = true;
    controls.enabled = false;
    menu.classList.add('active');
    hint.textContent = 'Live view · WASD move · Drag to look · Shift run · C switch · Esc orbit';
    releaseKeys();
    drag = null;
    pitch = actor ? -0.32 : 0;
    document.body.classList.remove('hud-hidden');
    showInspector(false);
    moved = false;
    previousLift = 0;
    if (actor) {
      position.copy(actor.origin);
      position.y = actor.eyes.y;
      yaw = actor.yaw;
    } else {
      position.copy(camera.position);
      position.y = room.minY / 1000 + 1.62;
      yaw = new THREE.Euler().setFromQuaternion(camera.quaternion, 'YXZ').y;
      if (!spawn()) return;
    }
    camera.near = 0.025;
    camera.fov = actor ? 58 : 75;
    camera.far = 50;
    camera.updateProjectionMatrix();
    update(0);
  }

  function bind(built, bounds) {
    const angle = actor?.body.rotation.y;
    clearBody();
    world = built;
    room = bounds;
    const value = menu.value;
    menu.length = 2;
    for (const c of world.characters) {
      const label = c.id.replaceAll('_', ' ').replace(/\b\w/g, l => l.toUpperCase());
      menu.add(new Option('Embody · ' + label, c.id));
    }
    menu.value = value;
    if (active) {
      attach();
      if (actor) actor.body.rotation.y = angle;
      if (moved) stand();
      if (!actor || moved) spawn();
    }
  }

  const focus = new THREE.Vector3();
  const ray = new THREE.Ray();
  const hit = new THREE.Vector3();
  const desired = new THREE.Vector3();
  const candidate = new THREE.Vector3();
  let previousLift = 0;

  function follow() {
    // Keep the camera inside the room. Raise it in tight spaces to retain a
    // view over the shoulders when the character backs against a wall.
    focus.copy(position);
    focus.y -= 0.28;
    const back = 2.55 * Math.cos(pitch);
    const clamp = THREE.MathUtils.clamp;
    const x = clamp(focus.x + Math.sin(yaw) * back, room.minX / 1000 + 0.08, room.maxX / 1000 - 0.08);
    const z = clamp(focus.z + Math.cos(yaw) * back, room.minZ / 1000 + 0.08, room.maxZ / 1000 - 0.08);
    const distance = Math.hypot(x - focus.x, z - focus.z);
    const rise = Math.max(2.4 - distance * 0.85, -2.55 * Math.sin(pitch));
    // Raise the boom over blockers, then ease it back down. Never change
    // visibility of scene objects to resolve a camera obstruction.
    desired.set(x, Math.min(room.maxY / 1000 - 0.1, focus.y + rise), z);
    ray.origin.copy(focus);
    for (let i = 0; i <= 10; i++) {
      const lift = Math.max(i / 10, previousLift);
      candidate.lerpVectors(desired, focus, lift * 0.97);
      candidate.y = THREE.MathUtils.lerp(desired.y, Math.min(room.maxY / 1000 - 0.12, focus.y + 2.15), lift);
      ray.direction.subVectors(candidate, focus);
      const length = ray.direction.length();
      ray.direction.normalize();
      let clear = length;
      for (const { owner, box } of world.obstacles) {
        if (owner === actor.body || box.containsPoint(focus)) continue;
        if (ray.intersectBox(box, hit)) clear = Math.min(clear, hit.distanceTo(focus) - 0.08);
      }
      if (clear >= length || i === 10) {
        camera.position.copy(focus).addScaledVector(ray.direction, Math.max(0.1, clear));
        previousLift = Math.max(0, lift - 0.025);
        break;
      }
    }
    camera.lookAt(focus);
  }

  const buttons = [...document.querySelectorAll('[data-hold]')];
  const pointers = new Map();
  function held(key) {
    if (keys.has(key)) return true;
    for (const k of pointers.values()) if (k === key) return true;
    return false;
  }
  function highlight() {
    for (const b of buttons) b.classList.toggle('held', held(b.dataset.hold));
  }
  function releaseKeys() {
    keys.clear();
    pointers.clear();
    highlight();
  }
  for (const b of buttons) {
    b.onpointerdown = e => {
      e.preventDefault();
      b.setPointerCapture(e.pointerId);
      pointers.set(e.pointerId, b.dataset.hold);
      highlight();
    };
    b.onlostpointercapture = b.onpointercancel = b.onpointerup = e => {
      pointers.delete(e.pointerId);
      highlight();
    };
    b.oncontextmenu = e => e.preventDefault();
  }
  function nextActor() {
    menu.selectedIndex = menu.selectedIndex < 2 || menu.selectedIndex === menu.length - 1
      ? 2 : menu.selectedIndex + 1;
    enter();
  }
  const inspector = document.querySelector('#inspect-toggle');
  function showInspector(open) {
    document.body.classList.toggle('inspecting', open);
    inspector.setAttribute('aria-expanded', String(open));
    inspector.textContent = open ? 'Close' : 'Inspect';
  }
  inspector.onclick = () => showInspector(!document.body.classList.contains('inspecting'));
  function walk() {
    menu.selectedIndex = 1;
    enter();
  }
  document.querySelector('#play-character').onclick = nextActor;
  document.querySelector('#walk-free').onclick = walk;
  document.querySelector('#next-actor').onclick = nextActor;
  document.querySelector('#leave-actor').onclick = onExit;

  // Every accepted pose is backed by a checked path from the last pose.
  function advance(dx, dz, turn) {
    if (Math.abs(dx) + Math.abs(dz) + Math.abs(turn) < 1e-8) return;
    const angle = actor?.body.rotation.y ?? 0;
    let lo = 0, hi = 1, accepted = null;
    for (let i=0; i<19; i++) {
      const t = i === 0 ? 1 : (lo + hi) / 2;
      const x = position.x + dx*t, z = position.z + dz*t;
      place(x,z,angle + turn*t);
      const next = contacts.trial(x,z);
      if (next) {
        accepted = next;
        lo = t;
        if (t === 1) break;
      } else hi = t;
      if ((hi-lo) * (Math.abs(dx)+Math.abs(dz)+Math.abs(turn)) < 0.000001) break;
    }
    position.x += dx*lo;
    position.z += dz*lo;
    place(position.x, position.z, angle + turn*lo);
    if (accepted) contacts.commit(accepted);
  }

  function turnBody(dt) {
    const turn = yaw - actor.yaw - actor.body.rotation.y;
    const angle = Math.atan2(Math.sin(turn), Math.cos(turn)) * (1 - Math.exp(-14 * dt));
    const count = Math.ceil(Math.abs(angle) / 0.08);
    for (let i=0; i<count; i++) advance(0,0,angle/count);
  }

  function update(dt) {
    const forward = Number(held('w')) - Number(held('s'));
    const side = Number(held('d')) - Number(held('a'));
    yaw += (Number(held('arrowleft')) - Number(held('arrowright'))) * dt * 2;
    pitch += (Number(held('arrowup')) - Number(held('arrowdown'))) * dt * 1.5;
    pitch = actor ? THREE.MathUtils.clamp(pitch, -1.12, 0.15) : THREE.MathUtils.clamp(pitch, -1.45, 1.45);
    let distance = 0;
    if (dt && (forward || side)) {
      if (!moved && actor) {
        stand();
        if (!spawn()) return;
      }
      moved = true;
      if (actor) turnBody(dt);
      const step = dt * (held('shift') ? 3 : 1.55) / Math.hypot(forward, side);
      const dx = (side * Math.cos(yaw) - forward * Math.sin(yaw)) * step;
      const dz = (-side * Math.sin(yaw) - forward * Math.cos(yaw)) * step;
      const x = position.x, z = position.z;
      // Slide along the unblocked axis, checking each actual sweep.
      advance(dx,0,0);
      advance(0,dz,0);
      distance = Math.hypot(position.x - x, position.z - z);
    }
    camera.rotation.set(pitch, yaw, 0, 'YXZ');
    camera.position.copy(position);
    if (actor) {
      if (distance || swing > 0.0001) {
        const oldStride = stride, oldSwing = swing;
        stepLegs(distance, dt);
        const next = contacts.trial(position.x, position.z);
        if (next) contacts.commit(next);
        else {
          stride = oldStride;
          swing = oldSwing;
          stepLegs(0,0);
        }
      }
      follow();
    }
  }

  menu.onchange = enter;
  window.addEventListener('keydown', e => {
    if (e.ctrlKey || e.metaKey || e.altKey || e.target === menu) return;
    const key = e.key.toLowerCase();
    if (key === 'escape' && active) return onExit();
    if (!e.repeat && (key === 'c' || key === 'f')) {
      if (key === 'c') return nextActor();
      return walk();
    }
    if (active && ['w','a','s','d','shift','arrowleft','arrowright','arrowup','arrowdown'].includes(key)) {
      e.preventDefault();
      keys.add(key);
      highlight();
    }
  });
  window.addEventListener('keyup', e => { if (keys.delete(e.key.toLowerCase())) highlight(); });
  window.addEventListener('blur', () => { releaseKeys(); drag = null; });
  canvas.addEventListener('pointerdown', e => {
    if (!active) return;
    canvas.setPointerCapture(e.pointerId);
    drag = { x: e.clientX, y: e.clientY, yaw, pitch, turned: false };
  });
  canvas.addEventListener('pointermove', e => {
    if (!drag || !e.buttons) return;
    const dx = e.clientX - drag.x, dy = e.clientY - drag.y;
    if (Math.hypot(dx, dy) > 4) drag.turned = true;
    yaw = drag.yaw - dx * 0.005;
    pitch = drag.pitch - dy * 0.005;
  });
  canvas.addEventListener('click', e => {
    if (drag?.turned) e.stopImmediatePropagation();
    drag = null;
  }, true);
  return { bind, exit, update, get active() { return active; } };
}
