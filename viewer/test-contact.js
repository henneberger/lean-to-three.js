import assert from 'node:assert/strict';
import { BoxGeometry, Mesh, Group, CylinderGeometry } from 'three';
import { hull, propose, sample, swept, createContacts } from './src/contact.js';
import { certified, separated, accepts, apart } from './src/generated/contact.js';

const room = {minX:-5000000, maxX:5000000, minY:0, maxY:3800000, minZ:-3800000, maxZ:3800000};
const point = x => hull([{x,y:0,z:0}]);
const clear = (a,b) => accepts(room,a,b,propose);
assert.throws(()=>point(NaN));
assert.throws(()=>point(1e12));
assert(!certified({points:[],bounds:room}));
assert(!certified({points:[{x:0,y:-1,z:0}],bounds:room}));
assert(!clear([point(0)],[point(2)]));
assert(clear([point(0)],[point(3)]));
assert(!separated(point(0),point(3),{normal:{x:0,y:0,z:0},limit:0}));
assert(!clear([point(5000001)],[]));

const body = new Mesh(new BoxGeometry(0.32,0.50,0.20));
body.position.y = 1;
const center = sample(body);
const pose = (x,z) => {
  body.position.x = x;
  body.position.z = z;
  return sample(body);
};
assert(clear(center,pose(0.320003,0)));
assert(!clear(center,pose(0.320002,0)));
assert(!clear(center,pose(0.319999,0)));
assert(!clear(swept(pose(-1,0),pose(1,0)),center));
assert(clear(swept(pose(-1,0.201),pose(1,0.201)),center));

// Overlapping axis-aligned bounds must not block a diagonal approach.
const seat = new Mesh(new CylinderGeometry(.2,.2,.1,64));
seat.position.y = 1;
const disc = sample(seat);
const corner = pose(.31,.25);
assert(!apart(corner[0].bounds,disc[0].bounds));
assert(clear(corner,disc));
assert(!clear(pose(.29,.23),disc));
assert(!accepts(room,center,disc,()=>({normal:{x:1,y:0,z:0},limit:1})));
seat.position.y = .2;
assert(clear(center,sample(seat)));

// Other people also need permission to move while the player is idle.
const actor = {body:new Group()};
actor.body.add(body);
pose(0,0);
seat.position.set(1,1,0);
const world = {obstacles:[{owner:actor.body,object:body},{owner:null,object:seat}]};
const guard = createContacts(world,actor,Object.fromEntries(Object.entries(room).map(([k,v])=>[k,v/1000])));
seat.position.x = -1;
assert(!guard.change(seat));
seat.position.x = .361;
assert(guard.change(seat));
pose(.002,0);
assert(!guard.trial());
pose(-.01,0);
assert(guard.trial());
console.log('Generated contact checker passed clearance, tunneling, animation, bounds and forged-plane tests.');
