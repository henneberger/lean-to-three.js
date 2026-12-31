/-
  Veri3D.Core
  Exact integer millimeter 3D geometry primitives and bounding-volume algebra.
  All coordinates are exact integers in millimeters (1000 = 1.000 meter),
  eliminating floating-point rounding unsoundness from formal verification.
-/

namespace Veri3D

/-- Exact integer 3D point in millimeters. -/
structure Vec3 where
  x : Int
  y : Int
  z : Int
  deriving Repr, DecidableEq, BEq

/-- Coordinate axis in 3D space. -/
inductive Axis where
  | X
  | Y
  | Z
  deriving Repr, DecidableEq, BEq

/-- Cardinal direction a 3D GUI widget or wall-mounted element faces. -/
inductive FaceDir where
  | posX
  | negX
  | posY
  | negY
  | posZ
  | negZ
  deriving Repr, DecidableEq, BEq

/-- Room boundary wall face. -/
inductive WallFace where
  | north -- minZ wall (faces +Z)
  | south -- maxZ wall (faces -Z)
  | west  -- minX wall (faces +X)
  | east  -- maxX wall (faces -X)
  deriving Repr, DecidableEq, BEq

/-- Exact Axis-Aligned Bounding Box in integer millimeters. -/
structure AABB where
  minX : Int
  maxX : Int
  minY : Int
  maxY : Int
  minZ : Int
  maxZ : Int
  deriving Repr, DecidableEq, BEq

namespace AABB

/-- Construct an AABB from minimum corner `(x, y, z)` and extents `(w, h, d)`. -/
def mkBox (x y z w h d : Int) : AABB :=
  { minX := x, maxX := x + w
    minY := y, maxY := y + h
    minZ := z, maxZ := z + d }

/-- Construct an AABB centered on X and Z with bottom face at `y0`. -/
def mkCenteredXZ (cx y0 cz halfW h halfD : Int) : AABB :=
  { minX := cx - halfW, maxX := cx + halfW
    minY := y0, maxY := y0 + h
    minZ := cz - halfD, maxZ := cz + halfD }

/-- Construct an AABB centered on all 3 axes at `(cx, cy, cz)`. -/
def mkCentered (cx cy cz halfW halfH halfD : Int) : AABB :=
  { minX := cx - halfW, maxX := cx + halfW
    minY := cy - halfH, maxY := cy + halfH
    minZ := cz - halfD, maxZ := cz + halfD }

/-- Construct an AABB for a vertical cylinder/cone centered at `(cx, cz)`, base `y0`, radius `r`, height `h`. -/
def mkCylY (cx y0 cz r h : Int) : AABB :=
  mkCenteredXZ cx y0 cz r h r

/-- Construct an AABB for a sphere centered at `(cx, cy, cz)` with radius `r`. -/
def mkSphere (cx cy cz r : Int) : AABB :=
  mkCentered cx cy cz r r r

def width  (b : AABB) : Int := b.maxX - b.minX
def height (b : AABB) : Int := b.maxY - b.minY
def depth  (b : AABB) : Int := b.maxZ - b.minZ

/-- Exact integer center * 2 (avoids division truncation). -/
def center2X (b : AABB) : Int := b.minX + b.maxX
def center2Y (b : AABB) : Int := b.minY + b.maxY
def center2Z (b : AABB) : Int := b.minZ + b.maxZ

/-- Non-degenerate positive volume predicate (strictly positive extents). -/
def valid (b : AABB) : Prop :=
  b.minX < b.maxX ∧ b.minY < b.maxY ∧ b.minZ < b.maxZ

/-- Minimum thickness guarantee (prevents degenerate/sub-pixel depth-fighting geometry). -/
def validMinThickness (t : Int) (b : AABB) : Prop :=
  b.minX + t ≤ b.maxX ∧ b.minY + t ≤ b.maxY ∧ b.minZ + t ≤ b.maxZ

/-- Closed point membership `p ∈ b`. -/
def containsPt (b : AABB) (p : Vec3) : Prop :=
  b.minX ≤ p.x ∧ p.x ≤ b.maxX ∧
  b.minY ≤ p.y ∧ p.y ≤ b.maxY ∧
  b.minZ ≤ p.z ∧ p.z ≤ b.maxZ

/-- Strict open-interior point membership `p ∈ int(b)`. -/
def containsOpenPt (b : AABB) (p : Vec3) : Prop :=
  b.minX < p.x ∧ p.x < b.maxX ∧
  b.minY < p.y ∧ p.y < b.maxY ∧
  b.minZ < p.z ∧ p.z < b.maxZ

/-- Box containment `inner ⊆ outer`. -/
def contains (outer inner : AABB) : Prop :=
  outer.minX ≤ inner.minX ∧ inner.maxX ≤ outer.maxX ∧
  outer.minY ≤ inner.minY ∧ inner.maxY ≤ outer.maxY ∧
  outer.minZ ≤ inner.minZ ∧ inner.maxZ ≤ outer.maxZ

/--
  Disjoint open interiors: zero 3D volume overlap (no collisions, no clipping),
  while permitting exact flush surface contact (e.g. a glass resting flush on a bar counter).
-/
def disjointInterior (a b : AABB) : Prop :=
  a.maxX ≤ b.minX ∨ b.maxX ≤ a.minX ∨
  a.maxY ≤ b.minY ∨ b.maxY ≤ a.minY ∨
  a.maxZ ≤ b.minZ ∨ b.maxZ ≤ a.minZ

/-- Strict clearance separation by at least `gap` millimeters along some axis. -/
def separatedBy (gap : Int) (a b : AABB) : Prop :=
  a.maxX + gap ≤ b.minX ∨ b.maxX + gap ≤ a.minX ∨
  a.maxY + gap ≤ b.minY ∨ b.maxY + gap ≤ a.minY ∨
  a.maxZ + gap ≤ b.minZ ∨ b.maxZ + gap ≤ a.minZ

/-- Closed-box intersection (used to check whether an attached limb/fixture makes flush contact). -/
def touchesOrOverlaps (a b : AABB) : Prop :=
  a.minX ≤ b.maxX ∧ b.minX ≤ a.maxX ∧
  a.minY ≤ b.maxY ∧ b.minY ≤ a.maxY ∧
  a.minZ ≤ b.maxZ ∧ b.minZ ≤ a.maxZ

/-- `top` rests flush on top of `base` with `top`'s horizontal center inside `base`'s top face. -/
def supportedOn (top base : AABB) : Prop :=
  top.minY = base.maxY ∧
  2 * base.minX ≤ top.minX + top.maxX ∧ top.minX + top.maxX ≤ 2 * base.maxX ∧
  2 * base.minZ ≤ top.minZ + top.maxZ ∧ top.minZ + top.maxZ ≤ 2 * base.maxZ

/-- Expand a box symmetrically on each axis by `(dx, dy, dz)`. -/
def expand (b : AABB) (dx dy dz : Int) : AABB :=
  { minX := b.minX - dx, maxX := b.maxX + dx
    minY := b.minY - dy, maxY := b.maxY + dy
    minZ := b.minZ - dz, maxZ := b.maxZ + dz }

/-- Translate a box by `(dx, dy, dz)`. -/
def translate (b : AABB) (dx dy dz : Int) : AABB :=
  { minX := b.minX + dx, maxX := b.maxX + dx
    minY := b.minY + dy, maxY := b.maxY + dy
    minZ := b.minZ + dz, maxZ := b.maxZ + dz }

/-- Bounding box enclosing both `a` and `b`. -/
def union (a b : AABB) : AABB :=
  { minX := min a.minX b.minX, maxX := max a.maxX b.maxX
    minY := min a.minY b.minY, maxY := max a.maxY b.maxY
    minZ := min a.minZ b.minZ, maxZ := max a.maxZ b.maxZ }

/-- Bounding box enclosing a non-empty list of AABBs (returns a unit box if empty). -/
def unionList : List AABB → AABB
  | [] => mkBox 0 0 0 2 2 2
  | [b] => b
  | b :: bs => union b (unionList bs)

/-- Boolean decision procedures (proved sound & complete in Theorems.lean). -/
def checkValidMinThickness (t : Int) (b : AABB) : Bool :=
  decide (b.minX + t ≤ b.maxX) &&
  decide (b.minY + t ≤ b.maxY) &&
  decide (b.minZ + t ≤ b.maxZ)

def checkContains (outer inner : AABB) : Bool :=
  decide (outer.minX ≤ inner.minX) && decide (inner.maxX ≤ outer.maxX) &&
  decide (outer.minY ≤ inner.minY) && decide (inner.maxY ≤ outer.maxY) &&
  decide (outer.minZ ≤ inner.minZ) && decide (inner.maxZ ≤ outer.maxZ)

def checkDisjoint (a b : AABB) : Bool :=
  decide (a.maxX ≤ b.minX) || decide (b.maxX ≤ a.minX) ||
  decide (a.maxY ≤ b.minY) || decide (b.maxY ≤ a.minY) ||
  decide (a.maxZ ≤ b.minZ) || decide (b.maxZ ≤ a.minZ)

def checkTouches (a b : AABB) : Bool :=
  decide (a.minX ≤ b.maxX) && decide (b.minX ≤ a.maxX) &&
  decide (a.minY ≤ b.maxY) && decide (b.minY ≤ a.maxY) &&
  decide (a.minZ ≤ b.maxZ) && decide (b.minZ ≤ a.maxZ)

def checkSupportedOn (top base : AABB) : Bool :=
  decide (top.minY = base.maxY) &&
  decide (2 * base.minX ≤ top.minX + top.maxX) &&
  decide (top.minX + top.maxX ≤ 2 * base.maxX) &&
  decide (2 * base.minZ ≤ top.minZ + top.maxZ) &&
  decide (top.minZ + top.maxZ ≤ 2 * base.maxZ)

end AABB

/-- Binary search for `r ∈ [lo, hi]` satisfying `n ≤ r * r` (exact in `≤ 32` steps for `n < 2^32`). -/
def isqrtCeilSearch (n lo hi : Nat) : Nat → Nat
  | 0 => hi
  | fuel + 1 =>
    if hi ≤ lo then hi
    else
      let mid := (lo + hi) / 2
      if n ≤ mid * mid then
        isqrtCeilSearch n lo mid fuel
      else
        isqrtCeilSearch n (mid + 1) hi fuel

/-- Exact integer ceiling square root: guaranteed `n ≤ isqrtCeil n * isqrtCeil n`. -/
def isqrtCeil (n : Nat) : Nat :=
  if n = 0 then 0
  else isqrtCeilSearch n 1 n n

/-- Integer absolute value as `Nat`. -/
def iabs (x : Int) : Nat := x.natAbs

/-- Maximum absolute distance from `pivot` to either endpoint of `[lo, hi]`. -/
def maxAbsDist (lo hi pivot : Int) : Nat :=
  max (lo - pivot).natAbs (hi - pivot).natAbs

/-- Integer floor division by positive `d` (always rounds toward `-∞`). -/
def floorDiv (a : Int) (d : Int) : Int :=
  Int.ediv a d

/-- Integer ceiling division by positive `d` (always rounds toward `+∞`). -/
def ceilDiv (a : Int) (d : Int) : Int :=
  -(Int.ediv (-a) d)

/--
  Verified conservative trigonometric angle bounds (scaled by 1000).
  For any angle `θ ∈ [-α, +α]`:
    `cMin ≤ 1000 * cos(θ) ≤ 1000`
    `-sMax ≤ 1000 * sin(θ) ≤ sMax`
  with `cMin` rounded strictly DOWN and `sMax` rounded strictly UP.
-/
inductive AngleBound where
  | deg5
  | deg10
  | deg15
  | deg20
  | deg25
  | deg30
  | deg45
  | deg60
  | deg90
  deriving Repr, DecidableEq, BEq

namespace AngleBound

def degrees : AngleBound → Nat
  | .deg5  => 5
  | .deg10 => 10
  | .deg15 => 15
  | .deg20 => 20
  | .deg25 => 25
  | .deg30 => 30
  | .deg45 => 45
  | .deg60 => 60
  | .deg90 => 90

/-- Conservative lower bound on `1000 * cos(θ)` for `|θ| ≤ α`. -/
def cMin : AngleBound → Int
  | .deg5  => 996
  | .deg10 => 984
  | .deg15 => 965
  | .deg20 => 939
  | .deg25 => 906
  | .deg30 => 866
  | .deg45 => 707
  | .deg60 => 500
  | .deg90 => 0

/-- Conservative upper bound on `1000 * |sin(θ)|` for `|θ| ≤ α`. -/
def sMax : AngleBound → Int
  | .deg5  => 88
  | .deg10 => 174
  | .deg15 => 259
  | .deg20 => 343
  | .deg25 => 423
  | .deg30 => 500
  | .deg45 => 708
  | .deg60 => 867
  | .deg90 => 1000

end AngleBound

/--
  Compute exact conservative 2D rotated bounding interval `[outLo1, outHi1] × [outLo2, outHi2]`
  for points `(u, v) ∈ [u0, u1] × [v0, v1]` relative to pivot, rotated by `θ` with
  `cMin ≤ 1000*cos(θ) ≤ 1000` and `|1000*sin(θ)| ≤ sMax`:
    `u' = (c * u - s * v) / 1000`
    `v' = (s * u + c * v) / 1000`
-/
def swingInterval2D (u0 u1 v0 v1 cMin sMax : Int) : Int × Int × Int × Int :=
  let cuMin := min (cMin * u0) (1000 * u0)
  let cuMax := max (cMin * u1) (1000 * u1)
  let cvMin := min (cMin * v0) (1000 * v0)
  let cvMax := max (cMin * v1) (1000 * v1)
  let uAbsMax : Int := Int.ofNat (max u0.natAbs u1.natAbs)
  let vAbsMax : Int := Int.ofNat (max v0.natAbs v1.natAbs)
  let suBound := sMax * uAbsMax
  let svBound := sMax * vAbsMax
  let outU0 := floorDiv (cuMin - svBound) 1000
  let outU1 := ceilDiv  (cuMax + svBound) 1000
  let outV0 := floorDiv (cvMin - suBound) 1000
  let outV1 := ceilDiv  (cvMax + suBound) 1000
  (outU0, outU1, outV0, outV1)

/--
  Exact swept AABB for a continuous 360° rotation of `b` around `pivot` and `axis`.
  Uses exact integer ceiling radius `R = isqrtCeil(du^2 + dv^2)`.
-/
def sweptSpinAABB (b : AABB) (axis : Axis) (pivot : Vec3) : AABB :=
  match axis with
  | .X =>
    let dy := maxAbsDist b.minY b.maxY pivot.y
    let dz := maxAbsDist b.minZ b.maxZ pivot.z
    let r : Int := Int.ofNat (isqrtCeil (dy * dy + dz * dz))
    { minX := b.minX, maxX := b.maxX
      minY := pivot.y - r, maxY := pivot.y + r
      minZ := pivot.z - r, maxZ := pivot.z + r }
  | .Y =>
    let dx := maxAbsDist b.minX b.maxX pivot.x
    let dz := maxAbsDist b.minZ b.maxZ pivot.z
    let r : Int := Int.ofNat (isqrtCeil (dx * dx + dz * dz))
    { minX := pivot.x - r, maxX := pivot.x + r
      minY := b.minY, maxY := b.maxY
      minZ := pivot.z - r, maxZ := pivot.z + r }
  | .Z =>
    let dx := maxAbsDist b.minX b.maxX pivot.x
    let dy := maxAbsDist b.minY b.maxY pivot.y
    let r : Int := Int.ofNat (isqrtCeil (dx * dx + dy * dy))
    { minX := pivot.x - r, maxX := pivot.x + r
      minY := pivot.y - r, maxY := pivot.y + r
      minZ := b.minZ, maxZ := b.maxZ }

/--
  Exact swept AABB for a bounded-angle swing of `b` around `pivot` and `axis`
  within `[-bound, +bound]`.
-/
def sweptSwingAABB (b : AABB) (axis : Axis) (pivot : Vec3) (bound : AngleBound) : AABB :=
  let cMin := bound.cMin
  let sMax := bound.sMax
  match axis with
  | .X =>
    let (y0, y1, z0, z1) := swingInterval2D (b.minY - pivot.y) (b.maxY - pivot.y)
                                            (b.minZ - pivot.z) (b.maxZ - pivot.z) cMin sMax
    { minX := b.minX, maxX := b.maxX
      minY := pivot.y + y0, maxY := pivot.y + y1
      minZ := pivot.z + z0, maxZ := pivot.z + z1 }
  | .Y =>
    let (x0, x1, z0, z1) := swingInterval2D (b.minX - pivot.x) (b.maxX - pivot.x)
                                            (b.minZ - pivot.z) (b.maxZ - pivot.z) cMin sMax
    { minX := pivot.x + x0, maxX := pivot.x + x1
      minY := b.minY, maxY := b.maxY
      minZ := pivot.z + z0, maxZ := pivot.z + z1 }
  | .Z =>
    let (x0, x1, y0, y1) := swingInterval2D (b.minX - pivot.x) (b.maxX - pivot.x)
                                            (b.minY - pivot.y) (b.maxY - pivot.y) cMin sMax
    { minX := pivot.x + x0, maxX := pivot.x + x1
      minY := pivot.y + y0, maxY := pivot.y + y1
      minZ := b.minZ, maxZ := b.maxZ }

/--
  Exact swept AABB for a flexible undulating Noodly Arm anchored at `shoulder`,
  reaching toward `handBase`, with sinusoidal wave amplitudes `(ampX, ampY, ampZ)`
  scaled by curve parameter `u ∈ [0, 1]`, tube radius `rTube`, hand radius `rHand`,
  tip horizontal radius `rTipXZ ≥ rTube`, and upward prop height `propTopPad` above hand.
  Proven sound in `Veri3D.Theorems.noodle_convex_wave_sound`.
-/
def sweptNoodleAABB (shoulder handBase : Vec3) (ampX ampY ampZ rTube rHand rTipXZ propTopPad : Nat) : AABB :=
  let ax : Int := Int.ofNat ampX
  let ay : Int := Int.ofNat ampY
  let az : Int := Int.ofNat ampZ
  let rt : Int := Int.ofNat rTube
  let rxz : Int := Int.ofNat (max rTube (max rHand rTipXZ))
  let ryLo : Int := Int.ofNat (max rTube rHand)
  let ryHi : Int := Int.ofNat (max rTube rHand + propTopPad)
  { minX := min (shoulder.x - rt) (handBase.x - ax - rxz)
    maxX := max (shoulder.x + rt) (handBase.x + ax + rxz)
    minY := min (shoulder.y - rt) (handBase.y - ay - ryLo)
    maxY := max (shoulder.y + rt) (handBase.y + ay + ryHi)
    minZ := min (shoulder.z - rt) (handBase.z - az - rxz)
    maxZ := max (shoulder.z + rt) (handBase.z + az + rxz) }

end Veri3D
