import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { checkWalkStep, characterGuard } from './test-box-reference.js';

const scene = JSON.parse(readFileSync(new URL('./src/generated/axiom-bar.json', import.meta.url)));
function find(node, id) {
  if (node.id === id) return node;
  for (const child of node.children ?? []) {
    const found = find(child, id);
    if (found) return found;
  }
}
const parts = id => new Map(find(scene.root, id).children.map(c =>
  [c.element?.id ?? c.id, c.element?.swept ?? c.envelope]));
const pivot = find(find(scene.root, 'bartender_lemma'), 'head_grp').anim.pivot;
const origin = { x: pivot.x / 1000, z: pivot.z / 1000 };
const guard = obstacles => characterGuard(origin, parts('bartender_lemma'), scene.room.interior, obstacles);
const patron = [...parts('patron_corollary').values()];
function collect(node) {
  if (node.id === 'bartender_zone') return [];
  if (node.children) return node.children.flatMap(collect);
  return [node.element?.swept ?? node.envelope];
}
const obstacles = collect(scene.root);
assert.equal(obstacles.length, 189);
const clear = guard(obstacles);

// The old 568 mm square stopped well short of the stool. Facing the patron
// leaves room for a closer approach, but turning an arm into them is blocked.
assert(!checkWalkStep(0.25, 1, 0.25, 0.32, 568, patron));
assert(clear(0.25, 1, 0.25, 0.32, Math.PI));
assert(!clear(0.25, 1, 0.25, 0.24, Math.PI));
assert(clear(0.15, 0.32, 0.35, 0.32, Math.PI));
assert(!clear(0.25, 0.32, 0.25, 0.32, Math.PI / 2));
assert(!guard(patron)(-2, -0.22, 2, -0.22, Math.PI));
assert(!guard(patron)(2, -0.22, -2, -0.22, Math.PI));

// An arm passes above a low obstacle at the side, but hits a taller one.
const step = { minX: 300, maxX: 400, minY: 0, maxY: 200, minZ: 0, maxZ: 100 };
assert(guard([step])(0, -1, 0, 1, 0));
assert(!guard([{ ...step, maxY: 1300 }])(0, -1, 0, 1, 0));

// A short turn can hit a corner even when both endpoint poses fit.
const post = { minX: 479, maxX: 490, minY: 1200, maxY: 1250, minZ: 300, maxZ: 310 };
const turning = guard([post]);
assert(turning(0, 0, 0, 0, -0.02));
assert(turning(0, 0, 0, 0, 0.06));
assert(!turning(0, 0, 0, 0, -0.02, 0.06));
console.log('Approach, turn, step height and swept movement checks passed.');
