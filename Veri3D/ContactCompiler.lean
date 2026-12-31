import Lean
import Veri3D.Contact

/- A deliberately small, fail-closed extractor for the pure integer/Boolean
   fragment used in Contact. No separate JS implementation of the predicates. -/
namespace Veri3D.ContactCompiler
open Lean Veri3D.Contact

private def predicates := [``margin, ``dot, ``inside, ``certified, ``separated, ``apart, ``within, ``accepts]

private partial def emit (e : Expr) (depth : Nat) : Except String String := do
  match e with
  | .bvar i => return "v" ++ toString (depth - i - 1)
  | .lam _ _ body _ => return "(v" ++ toString depth ++ ")=>" ++ (← emit body (depth+1))
  | .mdata _ body => emit body depth
  | _ =>
    let f := e.getAppFn
    let args := e.getAppArgs
    let arg := fun i => emit args[i]! depth
    let bin := fun op => do
      let x ← arg (args.size - 2)
      let y ← arg (args.size - 1)
      pure ("(" ++ x ++ op ++ y ++ ")")
    if f.isBVar then
      return (← emit f depth) ++ "(" ++ String.intercalate "," (← args.toList.mapM (emit · depth)) ++ ")"
    let n := f.constName?.getD .anonymous
    if n == ``Max.max then return "Math.max(" ++ (← arg (args.size-2)) ++ "," ++ (← arg (args.size-1)) ++ ")"
    if n == ``Neg.neg then return "(-" ++ (← arg (args.size-1)) ++ ")"
    if n == ``OfNat.ofNat then
      if let .lit (.natVal k) := args[1]! then return toString k
      throw "Unsupported numeric literal"
    if n == ``Bool.and then return ← bin "&&"
    if n == ``Bool.or then return ← bin "||"
    if n == ``LE.le then return ← bin "<="
    if n == ``LT.lt then return ← bin "<"
    if n == ``HAdd.hAdd then return ← bin "+"
    if n == ``HMul.hMul then return ← bin "*"
    if n == ``Decidable.decide then return ← arg 0
    if n == ``Bool.not then return "!(" ++ (← arg 0) ++ ")"
    if n == ``List.isEmpty then return "(" ++ (← arg 1) ++ ".length===0)"
    if n == ``List.all then return (← arg 1) ++ ".every(" ++ (← arg 2) ++ ")"
    if [``Vec3, ``AABB, ``Hull, ``Plane].contains n.getPrefix && args.size == 1 then
      return (← arg 0) ++ "." ++ n.getString!
    if predicates.contains n then
      return n.getString! ++ "(" ++ String.intercalate "," (← args.toList.mapM (emit · depth)) ++ ")"
    throw s!"Unsupported contact term {e}"

private partial def functionBody (e : Expr) (params : List String := []) : Except String String := do
  match e with
  | .lam _ _ body _ => functionBody body (params ++ ["v" ++ toString params.length])
  | _ => return "(" ++ String.intercalate "," params ++ "){return " ++ (← emit e params.length) ++ ";}\n"

elab "extractContact" : term => do
  let mut js := "// Generated from Veri3D/Contact.lean. Rebuild with lake exe veri3d-compile.\n"
  for n in predicates do
    let some (.defnInfo info) := (← getEnv).find? n | throwError "Missing predicate {n}"
    match functionBody info.value with
    | .ok body => js := js ++ "export function " ++ n.getString! ++ body
    | .error msg => throwError "{msg}"
  return mkStrLit js

def source : String := extractContact
end Veri3D.ContactCompiler
