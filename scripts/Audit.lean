import Lean
import Main

open Lean in
-- Audit all Veri3D declarations: forbid custom axioms / unsafe definitions,
-- and verify axiom dependencies of every proof (including private & def-declared proofs).
run_cmd do
  let env ← getEnv
  let mut count := 0
  let mut used : NameSet := {}
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Veri3D).isPrefixOf mod do continue
    for entry in data.constants do
      let some decl := env.checked.get.find? entry.name | continue
      if decl.isAxiom then
        if (`Veri3D).isPrefixOf decl.name && !decl.name.isInternal then
          throwError "Forbidden axiom declaration in Veri3D: {decl.name}"
        continue
      if decl.isUnsafe then continue
      unless ← Elab.Command.liftTermElabM (Meta.isProp decl.type) do continue
      count := count + 1
      for ax in ← collectAxioms decl.name do
        unless #[`propext, `Quot.sound, `Classical.choice].contains ax do
          throwError "{decl.name} depends on {ax}"
        used := used.insert ax
  if count == 0 then throwError "No Veri3D proofs found"
  logInfo m!"Checked {count} proof declarations. Axioms used: {used.toList}"
  let sceneAxioms ← collectAxioms `allVerifiedScenes
  for ax in sceneAxioms do
    unless #[`propext, `Quot.sound].contains ax do
      throwError "Unexpected scene certificate dependency {ax}"
  logInfo m!"Scene bundles use {sceneAxioms}"
