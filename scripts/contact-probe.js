  window.measureApproach = (x,zStart) => {
    position.x=x;position.z=zStart; yaw=0;actor.body.rotation.y=-Math.PI;
    if (!spawn()) throw Error("spawn");
    moved=true;
    const before=performance.now();
    keys.add("w");keys.add("shift");
    const blocked=[];
    for(let i=0;i<80;i++){
      world.animators.forEach(f=>f(i*.016,1));
      update(.016);
      if(!contacts.trial(position.x,position.z)) throw Error("collision "+i);
    }
    keys.clear();
    const z=position.z;
    for(let i=0;i<10;i++){update(.016)}
    const deltas=[0.00001,.00005,.0001,.001,.01,.02,.03,.04,.05,.06,.09,.1];
    for(const delta of deltas){
      place(position.x,z-delta,actor.body.rotation.y);
      if(!contacts.trial(position.x,z-delta))blocked.push(delta);
    }
    place(position.x,z,actor.body.rotation.y);
    // Independent upper bound using vertex-to-triangle distances.
    function sample(root) {
      root.updateWorldMatrix(true,true);
      const list=[];
      root.traverse(m=>{
        if (!m.isMesh) return;
        const pos=m.geometry.attributes.position;
        const pts=Array.from({length:pos.count},(_,i)=>new THREE.Vector3().fromBufferAttribute(pos,i).applyMatrix4(m.matrixWorld));
        list.push({pts,idx:m.geometry.index,box:new THREE.Box3().setFromPoints(pts)});
      });
      return list;
    }
    let gap=100, closestName="";
    const tri=new THREE.Triangle(), tmp=new THREE.Vector3();
    function check(a,b,name){
      const n=b.idx?.count??b.pts.length;
      for(let i=0;i<n;i+=3){
        tri.setFromPointsAndIndices(b.pts,b.idx?.getX(i)??i,b.idx?.getX(i+1)??(i+1),b.idx?.getX(i+2)??(i+2));
        for(const p of a.pts){
          const d=tri.closestPointToPoint(p,tmp).distanceTo(p);
          if(d<gap){gap=d;closestName=name}
        }
      }
    }
    const me=sample(actor.body);
    for(const o of world.obstacles){
      if(o.owner===actor.body) continue;
      for(const other of sample(o.object))for(const piece of me){
        const bb=other.box.clone().expandByScalar(Math.min(gap,.005));
        if(!piece.box.intersectsBox(bb))continue;
        const name=world.characters.find(c=>c.body===o.owner)?.id??JSON.stringify(o.bounds);
        check(piece,other,name);check(other,piece,name);
      }
    }
    return {z,blocked,gap_mm:gap*1000,closestName,ms:(performance.now()-before)/80}
  };

  window.exercise = () => {
    keys.add('w');
    keys.add('shift');
    let travel = 0;
    for (let i=0;i<100;i++) {
      yaw += .063;
      const before = position.clone();
      world.animators.forEach(f=>f(i*.03,1));
      update(.03);
      travel += position.distanceTo(before);
      if (!contacts.trial(position.x, position.z)) throw Error('Uncertified pose: '+actor.id);
      if (world.characters.some(c=>!c.body.visible)) throw Error('Hidden character');
    }
    keys.clear();
    return [actor.id,travel];
  };
