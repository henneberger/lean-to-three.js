import Veri3D.Verify

namespace Veri3D

/-- Horizontal sweep of a square footprint. A player may turn within the
    footprint. Obstacles use their full swept bounds regardless of height. -/
def checkWalkStep (x₀ z₀ x₁ z₁ : Int) (radius : Nat) (obstacles : List AABB) : Bool :=
  let r : Int := radius
  checkAll (fun b =>
    decide (max x₀ x₁ + r ≤ b.minX) || decide (b.maxX ≤ min x₀ x₁ - r) ||
    decide (max z₀ z₁ + r ≤ b.minZ) || decide (b.maxZ ≤ min z₀ z₁ - r)) obstacles

/-- Every player part within the footprint is disjoint from every tested
    obstacle throughout an accepted step, including intermediate positions.
    The caller supplies the footprint and obstacle set. -/
theorem checkWalkStep_sound {x₀ z₀ x₁ z₁ x z : Int} {radius : Nat}
    {obstacles : List AABB} {part : AABB}
    (ok : checkWalkStep x₀ z₀ x₁ z₁ radius obstacles = true)
    (hx : min x₀ x₁ ≤ x ∧ x ≤ max x₀ x₁)
    (hz : min z₀ z₁ ≤ z ∧ z ≤ max z₀ z₁)
    (px : x - (radius : Int) ≤ part.minX ∧ part.maxX ≤ x + (radius : Int))
    (pz : z - (radius : Int) ≤ part.minZ ∧ part.maxZ ≤ z + (radius : Int)) :
    ∀ b ∈ obstacles, part.disjointInterior b := by
  unfold checkWalkStep at ok
  refine checkAll_sound (P := part.disjointInterior) ?_ obstacles ok
  intro b h
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  unfold AABB.disjointInterior
  omega

/-- Check an entire list of swept body parts, preserving height separation. -/
def checkPartSweeps (room : AABB) (sweeps obstacles : List AABB) : Bool :=
  checkAll (fun b => room.checkContains b && checkAll b.checkDisjoint obstacles) sweeps

/-- A part inside an accepted sweep stays in the room and clear of every
    obstacle. The renderer is responsible for enclosing the moving parts. -/
theorem checkPartSweeps_sound {room : AABB} {sweeps obstacles : List AABB}
    (ok : checkPartSweeps room sweeps obstacles = true)
    {sweep part : AABB} (hs : sweep ∈ sweeps) (hp : sweep.contains part) :
    room.contains part ∧ ∀ b ∈ obstacles, part.disjointInterior b := by
  have h := checkAll_sound (fun _ h => h) sweeps ok sweep hs
  rw [Bool.and_eq_true] at h
  refine ⟨AABB.contains_trans (AABB.checkContains_sound h.1) hp, ?_⟩
  intro b hb
  have hd := checkAll_sound (fun _ h => AABB.checkDisjoint_sound h) obstacles h.2 b hb
  exact AABB.disjointInterior_mono hd hp (AABB.contains_refl b)

/-- Integer intervals. Yaw coefficients are in thousandths. -/
structure Span where
  lo : Int
  hi : Int

def Span.covers (a : Span) (x : Int) : Prop := a.lo ≤ x ∧ x ≤ a.hi

def Span.product (a b : Span) : Span :=
  ⟨min (min (a.lo*b.lo) (a.lo*b.hi)) (min (a.hi*b.lo) (a.hi*b.hi)),
   max (max (a.lo*b.lo) (a.lo*b.hi)) (max (a.hi*b.lo) (a.hi*b.hi))⟩

private theorem mulEnds {l x h : Int} (lo : l ≤ x) (hi : x ≤ h) (k : Int) :
    min (l*k) (h*k) ≤ x*k ∧ x*k ≤ max (l*k) (h*k) := by
  by_cases hk : 0 ≤ k
  · have := Int.mul_le_mul_of_nonneg_right lo hk
    have := Int.mul_le_mul_of_nonneg_right hi hk
    omega
  · have := Int.mul_le_mul_of_nonpos_right lo (show k ≤ 0 by omega)
    have := Int.mul_le_mul_of_nonpos_right hi (show k ≤ 0 by omega)
    omega

theorem Span.product_covers {a b : Span} {x y : Int}
    (hx : a.covers x) (hy : b.covers y) : (a.product b).covers (x*y) := by
  have h := mulEnds hx.1 hx.2 y
  have l := mulEnds hy.1 hy.2 a.lo
  have u := mulEnds hy.1 hy.2 a.hi
  simp only [Int.mul_comm _ a.lo, Int.mul_comm _ a.hi] at l u
  unfold covers product
  dsimp
  omega

/-- Ranges over a single motion segment. Translation in mm, cos and sin
    scaled by 1000. Include every intermediate yaw, not just the endpoints. -/
structure Motion where
  x : Span
  z : Span
  c : Span
  s : Span

def Motion.sweep (m : Motion) (b : AABB) : AABB :=
  let x : Span := ⟨b.minX, b.maxX⟩
  let z : Span := ⟨b.minZ, b.maxZ⟩
  let cx := m.c.product x
  let sx := m.s.product x
  let cz := m.c.product z
  let sz := m.s.product z
  ⟨m.x.lo + floorDiv (cx.lo + sz.lo) 1000 - 1,
   m.x.hi + ceilDiv (cx.hi + sz.hi) 1000 + 1,
   b.minY, b.maxY,
   m.z.lo + floorDiv (cz.lo - sx.hi) 1000 - 1,
   m.z.hi + ceilDiv (cz.hi - sx.lo) 1000 + 1⟩

/-- Exact fixed-point world coordinates in thousandths of a millimetre. -/
def yawPoint (x z c s : Int) (p : Vec3) : Vec3 :=
  ⟨1000*x + c*p.x + s*p.z, 1000*p.y, 1000*z + c*p.z - s*p.x⟩

def AABB.atScale (b : AABB) : AABB :=
  ⟨1000*b.minX, 1000*b.maxX, 1000*b.minY, 1000*b.maxY, 1000*b.minZ, 1000*b.maxZ⟩

theorem Motion.sweep_covers {m : Motion} {b : AABB} {x z c s : Int} {p : Vec3}
    (hx : m.x.covers x) (hz : m.z.covers z) (hc : m.c.covers c)
    (hs : m.s.covers s) (hp : b.containsPt p) :
    (m.sweep b).atScale.containsPt (yawPoint x z c s p) := by
  have px : Span.covers ⟨b.minX, b.maxX⟩ p.x := ⟨hp.1, hp.2.1⟩
  have pz : Span.covers ⟨b.minZ, b.maxZ⟩ p.z := hp.2.2.2.2
  have cx := Span.product_covers hc px
  have sx := Span.product_covers hs px
  have cz := Span.product_covers hc pz
  have sz := Span.product_covers hs pz
  have loX := mul_floorDiv_le ((m.c.product ⟨b.minX,b.maxX⟩).lo +
    (m.s.product ⟨b.minZ,b.maxZ⟩).lo) 1000 (by decide)
  have hiX := le_mul_ceilDiv ((m.c.product ⟨b.minX,b.maxX⟩).hi +
    (m.s.product ⟨b.minZ,b.maxZ⟩).hi) 1000 (by decide)
  have loZ := mul_floorDiv_le ((m.c.product ⟨b.minZ,b.maxZ⟩).lo -
    (m.s.product ⟨b.minX,b.maxX⟩).hi) 1000 (by decide)
  have hiZ := le_mul_ceilDiv ((m.c.product ⟨b.minZ,b.maxZ⟩).hi -
    (m.s.product ⟨b.minX,b.maxX⟩).lo) 1000 (by decide)
  unfold Span.covers at hx hz cx sx cz sz
  unfold AABB.containsPt at hp
  simp only [sweep, AABB.atScale, AABB.containsPt, yawPoint]
  omega

def Motion.accepts (m : Motion) (room : AABB) (parts obstacles : List AABB) :=
  checkPartSweeps room (parts.map m.sweep) obstacles

/-- Every point of every moving part stays inside the room and outside the
    open interior of every obstacle for every pose in the checked ranges. -/
theorem Motion.accepts_sound {m : Motion} {room : AABB} {parts obstacles : List AABB}
    (ok : m.accepts room parts obstacles = true)
    {x z c s : Int} (hx : m.x.covers x) (hz : m.z.covers z)
    (hc : m.c.covers c) (hs : m.s.covers s)
    {b : AABB} (hb : b ∈ parts) {p : Vec3} (hp : b.containsPt p) :
    room.atScale.containsPt (yawPoint x z c s p) ∧
    ∀ o ∈ obstacles, ¬ o.atScale.containsOpenPt (yawPoint x z c s p) := by
  have h := m.sweep_covers hx hz hc hs hp
  have r := checkPartSweeps_sound ok (List.mem_map_of_mem hb) (AABB.contains_refl (m.sweep b))
  unfold AABB.containsPt AABB.atScale at h
  dsimp only at h
  constructor
  · have hr := r.1
    unfold AABB.contains at hr
    simp only [AABB.atScale, AABB.containsPt]
    omega
  · intro o ho hpt
    have d := r.2 o ho
    unfold AABB.disjointInterior at d
    simp only [AABB.atScale, AABB.containsOpenPt] at hpt
    omega

end Veri3D
