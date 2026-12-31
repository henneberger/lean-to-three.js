// Geometry adapter and *untrusted* separating-plane search. Only the predicates
// extracted from Lean can accept a certificate. Unknown separation blocks motion.
import { Vector3, Triangle } from 'three';
import { certified, accepts, dot, margin } from './generated/contact.js';

const ORIGIN = new Vector3();
const NO_PLANE = { normal: { x: 0, y: 0, z: 0 }, limit: 0 };
const UM = 1e6;
const MAX = 1e7; // 10 m in the shipped scenes, max dot = 3*10^13 < 2^53

function extreme(points, direction, sign) {
  let best = -Infinity, chosen;
  for (const p of points) {
    const score = sign * dot(direction, p);
    if (score > best) { best = score; chosen = p; }
  }
  return chosen;
}

// Closest face of a simplex to the origin. Errors in this search can cost
// clearance, but cannot authorize a move: every vertex is checked again.
function closest(simplex) {
  if (simplex.length === 1) return simplex[0].clone();
  if (simplex.length === 2) {
    const [a,b] = simplex;
    const edge = b.clone().sub(a);
    const t = -a.dot(edge) / edge.lengthSq();
    if (t <= 0) { simplex.pop(); return a.clone(); }
    if (t >= 1) { simplex.shift(); return b.clone(); }
    return edge.multiplyScalar(t).add(a);
  }
  let best = Infinity, nearest, feature;
  for (let i = 0; i < simplex.length - 2; i++) {
    for (let j = i + 1; j < simplex.length - 1; j++) {
      for (let k = j + 1; k < simplex.length; k++) {
        const tri = new Triangle(simplex[i], simplex[j], simplex[k]);
        const p = tri.closestPointToPoint(ORIGIN, new Vector3());
        if (p.lengthSq() >= best) continue;
        best = p.lengthSq();
        nearest = p;
        const w = tri.getBarycoord(p, new Vector3());
        feature = w ? [tri.a,tri.b,tri.c].filter((_,n) => w.getComponent(n) > 1e-9) : [tri.a];
      }
    }
  }
  if (!feature?.length) return ORIGIN;
  simplex.splice(0, simplex.length, ...feature);
  return nearest;
}

export function propose(a,b) {
  const A = a.bounds, B = b.bounds;
  const d = new Vector3(B.minX+B.maxX-A.minX-A.maxX,
                        B.minY+B.maxY-A.minY-A.maxY, B.minZ+B.maxZ-A.minZ-A.maxZ);
  if (!d.lengthSq()) d.x = 1;
  const simplex = [];
  for (let iter = 0; iter < 32; iter++) {
    if (!(d.lengthSq() > 1e-12)) break;
    const normal = d.normalize().clone().multiplyScalar(UM).round();
    if (![normal.x,normal.y,normal.z].every(n => Number.isSafeInteger(n) && Math.abs(n) <= UM)) break;
    const p = extreme(a.points,normal,1), q = extreme(b.points,normal,-1);
    const limit = dot(normal,p);
    if (limit + 2 * margin(normal) < dot(normal,q)) return { normal, limit };
    const v = new Vector3().subVectors(p,q);
    if (simplex.some(s => s.equals(v))) break;
    simplex.push(v);
    d.copy(closest(simplex)).negate();
  }
  return NO_PLANE;
}

export function hull(points) {
  const b = { minX: Infinity, maxX: -Infinity, minY: Infinity, maxY: -Infinity,
              minZ: Infinity, maxZ: -Infinity };
  for (const {x,y,z} of points) {
    if (!Number.isSafeInteger(x) || !Number.isSafeInteger(y) || !Number.isSafeInteger(z) ||
        Math.max(Math.abs(x),Math.abs(y),Math.abs(z)) > MAX) throw Error('Invalid contact vertex');
    b.minX = Math.min(b.minX,x); b.maxX = Math.max(b.maxX,x);
    b.minY = Math.min(b.minY,y); b.maxY = Math.max(b.maxY,y);
    b.minZ = Math.min(b.minZ,z); b.maxZ = Math.max(b.maxZ,z);
  }
  const piece = {bounds:b, points};
  if (!certified(piece)) throw Error('Uncertified mesh bounds');
  return piece;
}

function vertex(x,y,z) {
  return {x: Math.round(x*UM), y: Math.round(y*UM), z: Math.round(z*UM)};
}

// Every indexed triangle belongs to a piece. Split flexible tubes by
// adjacent rings, so the empty space inside a bent elbow stays usable.
export function sample(root) {
  root.updateWorldMatrix(true,true);
  const result = [];
  root.traverse(obj => {
    if (!obj.isMesh) return;
    const attr = obj.geometry.attributes.position;
    const m = obj.matrixWorld.elements;
    const points = new Array(attr.count);
    for (let i = 0; i < attr.count; i++) {
      const x = attr.getX(i), y = attr.getY(i), z = attr.getZ(i);
      points[i] = vertex(m[0]*x+m[4]*y+m[8]*z+m[12],
                         m[1]*x+m[5]*y+m[9]*z+m[13],
                         m[2]*x+m[6]*y+m[10]*z+m[14]);
    }
    const ring = obj.userData.contactRing;
    if (ring) {
      for (let i = 0; i + ring < points.length; i += ring) result.push(hull(points.slice(i,i+2*ring)));
    } else result.push(hull(points));
  });
  return result;
}

function cameraHull(x,z,room) {
  const points = [];
  for (const y of [room.minY/UM, room.minY/UM+1.75]) {
    for (let i=0;i<16;i++) {
      const theta = 2*Math.PI*i/16;
      points.push(vertex(x+0.14*Math.sin(theta),y,z+0.14*Math.cos(theta)));
    }
  }
  return [hull(points)];
}

export function swept(before,after) {
  if (before.length !== after.length) throw Error('Contact topology changed');
  return after.map((piece,i) => hull(before[i].points.concat(piece.points)));
}

// A pose transaction first validates a swept proposal, then replaces the
// accepted geometry. Only changed objects need resampling during animation.
export function createContacts(world,actor,bounds) {
  const room = Object.fromEntries(Object.entries(bounds).map(([k,v])=>[k,v*1000]));
  const entries = world.obstacles.map(o => ({
    obstacle:o, player:o.owner === actor?.body, pieces:sample(o.object)
  }));
  const player = entries.filter(e => e.player);
  const scenery = entries.filter(e => !e.player);
  let others = scenery.flatMap(e => e.pieces);
  let current = player.flatMap(e => e.pieces);
  const entriesByRoot = new Map(entries.map(e => [e.obstacle.object,e]));
  function read(x,z) {
    if (!actor) return cameraHull(x,z,room);
    return player.flatMap(e => sample(e.obstacle.object));
  }
  function commit(pieces) {
    current = pieces;
    let i=0;
    for (const e of player) {
      e.pieces = pieces.slice(i,i+e.pieces.length);
      i+=e.pieces.length;
    }
  }
  function change(root) {
    const e = entriesByRoot.get(root);
    if (!e || !current.length) return false;
    const next = sample(root);
    const path = swept(e.pieces,next);
    if (e.player ? !accepts(room,path,others,propose) : !accepts(room,current,path,propose)) return false;
    e.pieces = next;
    if (e.player) current = player.flatMap(p => p.pieces);
    else others = scenery.flatMap(p => p.pieces);
    return true;
  }
  function trial(x,z,spawn=false) {
    const next = read(x,z);
    if (!next.length || !accepts(room,spawn ? next : swept(current,next),others,propose)) return null;
    return next;
  }
  return { trial, commit, change };
}
