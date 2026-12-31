// Mirror Veri3D.Navigation.checkWalkStep. Round the sweep outwards to mm.
// A step includes both endpoints and every position between them.
export function checkWalkStep(x0, z0, x1, z1, radius, obstacles) {
  const left = Math.floor(Math.min(x0, x1) * 1000) - radius;
  const right = Math.ceil(Math.max(x0, x1) * 1000) + radius;
  const back = Math.floor(Math.min(z0, z1) * 1000) - radius;
  const front = Math.ceil(Math.max(z0, z1) * 1000) + radius;
  return obstacles.every(b => right <= b.minX || b.maxX <= left ||
                              front <= b.minZ || b.maxZ <= back);
}

// A walking character uses its original swept upper body and a walking gait
// below the hips. All dimensions here are millimetres relative to the pivot.
export const MAX_STRIDE_ANGLE = 0.24;

export function characterGuard(origin, parts, room, obstacles) {
  const cx = Math.round(origin.x * 1000), cz = Math.round(origin.z * 1000);
  const seated = parts.has('thigh_l');
  const hip = parts.get('pelvis').minY;
  const lift = seated ? room.minY + 780 - hip : 0;
  const shapes = [];
  function add(x0, x1, z0, z1, y0, y1) {
    shapes.push({
      x0, x1, z0, z1,
      inside: y0 >= room.minY && y1 <= room.maxY,
      blockers: obstacles.filter(b => y0 < b.maxY && y1 > b.minY)
    });
  }
  for (const [id, b] of parts) {
    if (/^(shoe|shin|thigh|leg)_/.test(id)) continue;
    add(b.minX - cx, b.maxX - cx, b.minZ - cz, b.maxZ - cz, b.minY + lift, b.maxY + lift);
  }
  for (const side of ['l', 'r']) {
    const shoe = parts.get('shoe_' + side);
    const leg = parts.get((seated ? 'thigh_' : 'leg_') + side);
    const shin = seated ? parts.get('shin_' + side) : leg;
    const shoeDepth = seated ? (shoe.maxZ - shoe.minZ) / 2 + 30 :
      Math.max(cz - shoe.minZ, shoe.maxZ - cz);
    const legDepth = seated ? Math.max(leg.maxY - leg.minY, shin.maxZ - shin.minZ) / 2 :
      Math.max(cz - leg.minZ, leg.maxZ - cz);
    const stride = (hip + lift - room.minY) * Math.sin(MAX_STRIDE_ANGLE);
    const foot = Math.ceil(shoeDepth + stride);
    const calf = Math.ceil(legDepth + stride);
    add(shoe.minX - cx, shoe.maxX - cx, -foot, foot, room.minY, room.minY + 145);
    add(Math.min(leg.minX, shin.minX) - cx, Math.max(leg.maxX, shin.maxX) - cx,
        -calf, calf, room.minY, hip + lift + Math.ceil(legDepth * Math.sin(MAX_STRIDE_ANGLE)));
  }

  // Motion.sweep in Veri3D/Navigation.lean, in integer millimetres.
  // A turn is split into segments <= 0.08 radians. Include any extremum
  // at a quarter turn before rounding the coefficient ranges outwards.
  return function clear(x0, z0, x1, z1, a, b = a) {
    const ca = Math.cos(a), cb = Math.cos(b), sa = Math.sin(a), sb = Math.sin(b);
    let c0 = Math.floor(1000 * Math.min(ca, cb)), c1 = Math.ceil(1000 * Math.max(ca, cb));
    let s0 = Math.floor(1000 * Math.min(sa, sb)), s1 = Math.ceil(1000 * Math.max(sa, sb));
    const quarter = Math.PI / 2;
    for (let i = Math.ceil(Math.min(a,b) / quarter); i <= Math.floor(Math.max(a,b) / quarter); i++) {
      switch ((i % 4 + 4) % 4) {
        case 0: c1 = 1000; break;
        case 1: s1 = 1000; break;
        case 2: c0 = -1000; break;
        case 3: s0 = -1000; break;
      }
    }
    const xmin = Math.floor(Math.min(x0,x1)*1000), xmax = Math.ceil(Math.max(x0,x1)*1000);
    const zmin = Math.floor(Math.min(z0,z1)*1000), zmax = Math.ceil(Math.max(z0,z1)*1000);
    for (const p of shapes) {
      const left = xmin + Math.floor((low(c0,c1,p.x0,p.x1) + low(s0,s1,p.z0,p.z1)) / 1000) - 1;
      const right = xmax + Math.ceil((high(c0,c1,p.x0,p.x1) + high(s0,s1,p.z0,p.z1)) / 1000) + 1;
      const back = zmin + Math.floor((low(c0,c1,p.z0,p.z1) - high(s0,s1,p.x0,p.x1)) / 1000) - 1;
      const front = zmax + Math.ceil((high(c0,c1,p.z0,p.z1) - low(s0,s1,p.x0,p.x1)) / 1000) + 1;
      if (!p.inside || left < room.minX || right > room.maxX ||
          back < room.minZ || front > room.maxZ) return false;
      for (const o of p.blockers) {
        if (right > o.minX && left < o.maxX && front > o.minZ && back < o.maxZ) return false;
      }
    }
    return true;
  };
}

function low(a,b,x,y) { return Math.min(a*x, a*y, b*x, b*y); }
function high(a,b,x,y) { return Math.max(a*x, a*y, b*x, b*y); }
