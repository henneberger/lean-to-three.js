// Generated from Veri3D/Contact.lean. Rebuild with lake exe veri3d-compile.
export function margin(v0){return ((Math.max(v0.x,(-v0.x))+Math.max(v0.y,(-v0.y)))+Math.max(v0.z,(-v0.z)));}
export function dot(v0,v1){return (((v0.x*v1.x)+(v0.y*v1.y))+(v0.z*v1.z));}
export function inside(v0,v1){return ((((((v0.minX<=v1.x)&&(v1.x<=v0.maxX))&&(v0.minY<=v1.y))&&(v1.y<=v0.maxY))&&(v0.minZ<=v1.z))&&(v1.z<=v0.maxZ));}
export function certified(v0){return (!((v0.points.length===0))&&v0.points.every((v1)=>inside(v0.bounds,v1)));}
export function separated(v0,v1,v2){return (v0.points.every((v3)=>(dot(v2.normal,v3)<=v2.limit))&&v1.points.every((v3)=>(((v2.limit+margin(v2.normal))+margin(v2.normal))<dot(v2.normal,v3))));}
export function apart(v0,v1){return (((((((v0.maxX+2)<v1.minX)||((v1.maxX+2)<v0.minX))||((v0.maxY+2)<v1.minY))||((v1.maxY+2)<v0.minY))||((v0.maxZ+2)<v1.minZ))||((v1.maxZ+2)<v0.minZ));}
export function within(v0,v1){return ((((((v0.minX<=v1.minX)&&(v1.maxX<=v0.maxX))&&(v0.minY<=v1.minY))&&(v1.maxY<=v0.maxY))&&(v0.minZ<=v1.minZ))&&(v1.maxZ<=v0.maxZ));}
export function accepts(v0,v1,v2,v3){return v1.every((v4)=>(within(v0,v4.bounds)&&v2.every((v5)=>(apart(v4.bounds,v5.bounds)||separated(v4,v5,v3(v4,v5))))));}
