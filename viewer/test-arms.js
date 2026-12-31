import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { Box3, Vector3 } from 'three';
import { buildNoodleArmObject } from './src/noodleArm.js';

const load = file => JSON.parse(readFileSync(new URL('./src/generated/' + file, import.meta.url)));
let arms = 0;
function inspect(node) {
  node.children?.forEach(inspect);
  const e = node.element;
  if (e?.prim.kind !== 'noodleArm') return;
  arms++;
  const b = e.swept;
  const bounds = new Box3(
    new Vector3(b.minX, b.minY, b.minZ).multiplyScalar(0.001),
    new Vector3(b.maxX, b.maxY, b.maxZ).multiplyScalar(0.001)
  ).expandByScalar(1e-6);
  for (const lod of ['low', 'medium', 'high']) {
    const animators = [];
    const arm = buildNoodleArmObject(e, new Vector3(), animators, { lod, matTexRes: 0 });
    for (let i = 0; i < 64; i++) {
      for (const animate of animators) animate(i / 64 * 1000 / e.prim.freqMHz, 1);
      const actual = new Box3().setFromObject(arm, true);
      assert(bounds.containsBox(actual), e.id + ' exceeded its envelope at ' + lod + ' frame ' + i);
    }
  }
}
for (const entry of load('manifest.json')) inspect(load(entry.file).root);
assert(arms > 0);
console.log('Checked ' + arms + ' animated arms at three detail levels across 64 phases each.');
