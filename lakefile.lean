import Lake
open Lake DSL

package «veri3d» where
  version := v!"0.1.0"

@[default_target]
lean_lib «Veri3D» where
  roots := #[`Veri3D]

lean_exe «veri3d-compile» where
  root := `Main
  -- Lean 4.19's bundled linker emits a __DATA_CONST segment rejected by recent macOS.
  moreLinkArgs := if System.Platform.isOSX then #["--ld-path=/usr/bin/ld"] else #[]
