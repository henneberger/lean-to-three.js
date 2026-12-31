/-
  Veri3D.Tests
  Kernel-checked regression examples for geometry, support, navigation, and
  contact-certificate predicates (built automatically by `lake build`).
-/
import Veri3D.Verify
import Veri3D.Navigation
import Veri3D.Contact

namespace Veri3D.Tests

private def base : AABB := ⟨0, 10, 0, 10, 0, 10⟩
private def top : AABB := { base with minY := 10, maxY := 20 }

example : checkSupportValid base [("a", base)] "a" base (.attachedTo "a") = false := rfl
example : checkSupportValid base [("a", base)] "b" top (.attachedTo "a") = true := rfl
example : checkSupportValid base [("a", base)] "b" top (.supportedBy "a") = true := rfl
example : checkSupportValid base [("a", base)] "a" top (.supportedBy "a") = false := rfl
example : base.checkDisjoint top = true := rfl
example : base.checkDisjoint { top with minY := 9 } = false := rfl

-- More than 32 bisections are needed for this perfect square.
example : isqrtCeil (2^80) = 2^40 := by decide
example : isqrtCeil (2^80 + 1) = 2^40 + 1 := by decide

-- Clear endpoints alone must not allow crossing through a character.
example : checkWalkStep (-20) 5 30 5 2 [base] = false := rfl
example : checkWalkStep (-20) 12 30 12 2 [base] = true := rfl

-- Both a strict gap and a valid plane are required for near contacts.
open Veri3D.Contact in
private def pixel (x : Int) : Hull := ⟨⟨x,x,0,0,0,0⟩,[⟨x,0,0⟩]⟩

open Veri3D.Contact in
example : certified (pixel 0) = true := rfl
open Veri3D.Contact in
example : separated (pixel 0) (pixel 2) ⟨⟨1,0,0⟩,0⟩ = false := rfl
open Veri3D.Contact in
example : separated (pixel 0) (pixel 3) ⟨⟨1,0,0⟩,0⟩ = true := rfl
open Veri3D.Contact in
example : separated (pixel 0) (pixel 3) ⟨⟨0,0,0⟩,0⟩ = false := rfl

end Veri3D.Tests
