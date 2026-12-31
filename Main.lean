/-
  Main.lean
  Proof-Carrying Veri3D → Three.js Compiler CLI.
  Compiles ONLY kernel-verified `VerifiedScene` instances (both spatial `SceneValid`
  and GPU memory/shader `AllProfilesShadersValid`) plus the verified GLSL shader
  library and hardware memory profiles into Three.js JSON bundles.
-/
import Veri3D

open Veri3D Veri3D.Scenes

/-- All formally verified 3D scenes (each carries spatial + GPU memory/shader proofs). -/
def allVerifiedScenes : List VerifiedScene := [
  axiomBarVerified,
  orbitalDeckVerified,
  automatonPlazaVerified
]

private def fmtMB (bytes : Nat) : String :=
  let tenths := (bytes * 100) / (1024 * 1024)
  let whole := tenths / 100
  let frac  := tenths % 100
  let fracStr := if frac < 10 then s!"0{frac}" else s!"{frac}"
  s!"{whole}.{fracStr} MB"

def main (args : List String) : IO Unit := do
  let outDir : System.FilePath := match args with
    | dir :: _ => dir
    | []       => "viewer/src/generated"
  IO.FS.createDirAll outDir
  IO.FS.writeFile (outDir / "contact.js") ContactCompiler.source
  IO.println "╔════════════════════════════════════════════════════════════════════════╗"
  IO.println "║  Veri3D Proof-Carrying 3D GUI, Shader & VRAM Compiler (Lean -> 3.js)   ║"
  IO.println "╚════════════════════════════════════════════════════════════════════════╝"

  -- Emit verified GLSL shader library & hardware memory limit profiles
  IO.FS.writeFile (outDir / "shaders.json") compileVerifiedShaders
  IO.FS.writeFile (outDir / "profiles.json") compileVerifiedProfiles
  IO.println s!"  [VERIFIED SHADERS]  Emitted {Shaders.allShaders.length} proven GLSL shader specs -> shaders.json"
  IO.println s!"  [VERIFIED PROFILES] Emitted {Profiles.allProfiles.length} hardware VRAM tiers   -> profiles.json"

  for vs in allVerifiedScenes do
    let s := vs.scene
    let json := compileVerifiedScene vs
    let outPath := outDir / s!"{s.id}.json"
    IO.FS.writeFile outPath json
    let rigidCount := (flattenRigidBodies s.root).length
    let pairs := (rigidCount * (rigidCount - 1)) / 2
    let leanVram := sceneTotalVramBytes s Profiles.ultraLean16MB Shaders.vramHeatmap
    let deskVram := sceneTotalVramBytes s Profiles.desktop128MB Shaders.pbrStandard
    IO.println s!"  [VERIFIED QED] {s.title} ({s.id})"
    IO.println s!"     • Rigid bodies proven disjoint  : {rigidCount} ({pairs} collision proofs)"
    IO.println s!"     • 16 MB Lean + Zero-Tex Shader  : {fmtMB leanVram} / 16.00 MB (QED)"
    IO.println s!"     • 128 MB Desktop + PBR Shadows  : {fmtMB deskVram} / 128.00 MB (QED)"
    IO.println s!"     • Emitted Three.js scene bundle : {outPath} ({json.utf8ByteSize} bytes)"
  IO.FS.writeFile (outDir / "manifest.json") (compileManifest allVerifiedScenes)
  IO.println s!"  [DONE] Verified & compiled {allVerifiedScenes.length} scenes × {Profiles.allProfiles.length} memory tiers × {Shaders.allShaders.length} shaders."
