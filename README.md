# Veri3D — Formally Verified 3D GUI & Scene DSL (Lean 4 → Three.js)

**Veri3D** compiles three Lean 4 scenes to an interactive Three.js viewer. Extract the ZIP and double-click **Open Veri3D.html** to run it offline in a WebGL 2 browser. No server or installation is needed to play.

## Explore

Choose **Play as character** to enter third person. Choose **Walk freely** or press **F**. Press **C** to cycle through third-person character views, or choose one by name in the bottom menu. Hold the on-screen controls with a mouse or touchscreen, or move with **WASD**, hold **Shift** to run, and drag or use the arrow keys to look around. **H** hides the panels. **Esc** restores the scene and camera preset. Switching away from a character resets their position.

## A 3D button in the Lean DSL

The **SERVICE** button in [The Axiom Lounge](Veri3D/Scenes/AxiomBar.lean) sits on a walnut table. Here are the two nodes in isolation, with the table height written out. The [runnable example](examples/ServiceButton.lean) includes a proof about their geometry.

```lean
import Veri3D
open Veri3D

def tabletop : SceneNode :=
  .leaf { id := "table_top", box := AABB.mkBox (-4020) 712 1940 1640 48 640
          prim := .roundedBox 14, mat := Mat.walnut, support := .supportedBy "table_post" }

def serviceButton : SceneNode :=
  .leaf { id := "booth_call_btn", box := AABB.mkBox (-2720) 760 2180 220 56 160
          prim := .guiButton "SERVICE" "booth_service" ⟨255, 186, 62⟩ .posY 10
          mat := Mat.darkMetal, support := .supportedBy "table_top" }

theorem button_fits :
    serviceButton.envelope.supportedOn tabletop.envelope ∧
    serviceButton.envelope.disjointInterior tabletop.envelope := by
  constructor
  · exact AABB.checkSupportedOn_sound rfl
  · exact AABB.checkDisjoint_sound rfl
```

`AABB.mkBox` takes the minimum corner followed by width, height and depth in millimetres. The tabletop ends at **712 + 48 = 760 mm**, exactly where the button begins. The button faces up (`.posY`), has a 10 mm press stroke and sends the viewer the action `booth_service`.

The first half of `button_fits` proves that the bottom of the button meets the top of the table and that its centre projects inside the tabletop footprint. The second proves that the two boxes share no interior volume. Try lowering the button to 759 mm. Both proofs fail. Raising it to 761 mm preserves separation but breaks support.

## How the Lean proofs work

### From a Boolean check to a theorem

The [scene verifier](Veri3D/Verify.lean) defines both a computation, `checkSceneValid s`, and a proposition, `SceneValid s`. It proves once, for **every** scene, that a result of `true` implies the proposition. The lounge then needs just two lines for its spatial certificate.

```lean
theorem axiomBar_verified : SceneValid axiomBarScene :=
  checkSceneValid_sound axiomBarScene rfl
```

This technique is called **proof by reflection**. Lean's kernel can reduce the concrete check to `true`, so `rfl` proves the required equality. The soundness theorem turns that equality into evidence of the spatial properties. [Main.lean](Main.lean) supplies the compiler with `VerifiedScene` values, each carrying this proof and a resource proof for the same scene.

### Why a point can be inside at most one body

The scene tree groups bodies into zones. Each child's swept box fits inside its parent, and sibling boxes have disjoint interiors. If two bodies lie in different zones, separation of those zones implies separation of the enclosed bodies. For bodies in the same zone the proof descends into that zone. A kinematic group counts as one rigid body. This gives `SceneValid.global_no_collisions` for the flattened list. In the lounge, 201 bodies give 201 × 200 / 2 = **20,100 pairs** covered by one theorem.

[Occupancy.lean](Veri3D/Occupancy.lean) takes the next step. It counts how many boxes contain an arbitrary integer point strictly inside. Here is the induction proof, using `empty_at` to show that a list contributes zero when every box excludes the point.

```lean
theorem occupancy_le_one (p : Vec3) (bs : List (String × AABB))
    (h : ListPairwise (fun a b => a.2.disjointInterior b.2) bs) :
    occupancy p bs ≤ 1 := by
  induction bs with
  | nil => simp [occupancy]
  | cons a rest ih =>
    change (∀ b ∈ rest, a.2.disjointInterior b.2) ∧ _ at h
    by_cases ha : a.2.containsOpenPt p
    · have hz : occupancy p rest = 0 := by
        apply empty_at
        intro b hb inside
        exact AABB.disjointInterior_no_shared_interior_point
          (h.1 b hb) p ⟨ha, inside⟩
      simp [occupancy, ha, hz]
    · simpa [occupancy, ha] using ih h.2

theorem VerifiedScene.unique_occupancy (v : VerifiedScene) (p : Vec3) :
    occupancy p (flattenRigidBodies v.scene.root) ≤ 1 :=
  occupancy_le_one p _ v.proof.global_no_collisions
```

If the first box contains the point, [the separation lemma](Veri3D/Theorems.lean) rules it out of every remaining box. Otherwise the induction hypothesis bounds the rest. The result holds for every verified scene and every `Vec3`, including points nobody chose as test cases. Touching faces are allowed, as in the tabletop example.

### Other guarantees and their limits

- **Layout.** `global_room_contained` places every rigid-body envelope inside the room. `global_camera_clear` separates each preset clearance box from those bodies. It says nothing about intermediate camera positions. Support checks are local to siblings and do not establish that every chain reaches the floor.
- **Faces.** `global_no_z_fighting` rules out positive-area overlap of coplanar box faces pointing in the same direction. The GPU's depth precision remains outside the model.
- **Resources.** [Memory.lean](Veri3D/Memory.lean) proves `AllProfilesShadersValid` for each scene by checking every combination of four profiles and five shaders. Each combination must meet the model's byte, triangle and draw-call budgets and the profile's [shader metadata limits](Veri3D/Shaders.lean). Actual driver allocations and GLSL execution remain outside the proof.

To check the proofs without running the browser tests, run `lake build veri3d-compile`, then `lake env lean examples/ServiceButton.lean` and `lake env lean scripts/Audit.lean`. The [audit](scripts/Audit.lean) checks axiom dependencies and rejects proofs that rely on `sorryAx`.

### Live contact checks

The viewer samples the world-space mesh vertices at the proposed pose. It splits flexible arms into adjacent rings and treats each remaining mesh as a convex piece. It checks the whole sweep between accepted poses, including leg motion, turns, animated objects moving toward the player, and pressed controls. Each candidate step is split by axis so the player can slide. A blocked step is bisected down to one micrometre of requested travel. Free walking uses a 16-sided body. Leaving a seat is a discrete placement at a clear position.

The build extracts `viewer/src/generated/contact.js` from the definitions in `Veri3D/Contact.lean`. Each hull has a checked enclosing box. Where boxes overlap, a JavaScript search proposes a separating plane. The extracted predicates check every vertex against the plane. Failure to find a certificate blocks the motion. In particular, a rejected move is not proof of a collision.

- `Contact.accepts_sound` proves room containment and separation for all rational points in accepted hulls.
- `Contact.step_safe` covers every rational interpolation between the endpoint hulls, including triangle interiors.
- `Contact.rounding` and `Contact.robust` cover a one-micrometre rounding allowance per coordinate on each side of a pair.
- `Veri3D/ContactCompiler.lean` translates the accepted Lean fragment to JavaScript. Runtime coordinates are bounded to ten million micrometres and plane components to one million, keeping dot products below the exact integer limit of JavaScript numbers.

The trusted boundary includes extraction, vertex sampling, mesh partitioning, scene registration and the browser. Lean checks the mathematical model. There is no end-to-end proof of Three.js, the shader pipeline or the browser. Convex pieces can conservatively fill concavities. Only the active player is checked against the scene during navigation. Other scene objects retain the original scene certificates. The follow camera adjusts for occlusion independently.

The earlier box model in `Navigation.lean` and `Scenes/BarNavigation.lean` remains a regression reference. Its 320 mm and 240 mm bar examples describe that model. Live movement uses mesh contacts. Overlays show the original layout.

---

## Architecture

| Module | Role |
|---|---|
| `Veri3D/Core.lean` | Exact integer-millimeter 3D geometry (`Vec3`, `AABB`), exact `isqrtCeil`, conservative trigonometric `AngleBound`s, and `sweptSpinAABB` / `sweptSwingAABB`. |
| `Veri3D/Theorems.lean` | Foundational Lean 4 proofs: zero volumetric overlap (`disjointInterior_no_shared_interior_point`), compositional BVH monotonicity (`disjointInterior_mono`), zero coplanar same-normal Z-fighting on all 6 faces (`no_z_fighting_all_faces`), Lagrange 2D rotation soundness (`rotation_2d_radius_sound`), bounded-angle interval arithmetic (`swingInterval2D_sound`), oscillation & pulse swept-envelope soundness. |
| `Veri3D/DSL.lean` | Full 3D GUI & scene AST: inscribed primitives (`box`, `roundedBox`, `cylinder`, `sphere`, `cone`, `torus`, `capsule`), interactive 3D GUI widgets (`guiPanel`, `guiButton` with verified inward press-stroke, `guiGauge`, `guiSign`), PBR materials, verified animations (`oscillate`, `pulseY`, `spin`, `swing`), structural support modes (`grounded`, `supportedBy`, `wallMounted`, `ceilingHung`, `attachedTo`, `floatingUI`), hierarchical `SceneNode` (`leaf`, `kinematicGroup`, `zone`), and layout combinators. |
| `Veri3D/Shaders.lean` | WebGL GLSL shader library (`pbr_standard`, `vram_heatmap`, `cel_toon`, `holo_scan`, `neon_grid`) with kernel-checked bounds on declared resource metadata (loop cap, ALU estimate, std140 uniform size, varyings, texture units, and clamped-output flag; raw GLSL strings are part of the trusted boundary). |
| `Veri3D/Memory.lean` | Exact GPU/VRAM memory accounting (geometry VB+IB, RGBA8+mipmap textures, exact 6× PointLight cubemap shadow maps, framebuffer MSAA, std140 uniforms) across 4 hardware limit profiles (`16 MB Lean`, `48 MB Mobile`, `128 MB Desktop`, `256 MB Ultra`), plus monotonicity theorems (`zero_tex_shader_reduces_vram`, `shadows_off_zero_bytes`). |
| `Veri3D/Verify.lean` | Compositional kernel verifier + soundness proofs (`checkSceneValid_sound`, `checkAllProfilesShadersValid_sound`) yielding global flat corollaries (`global_no_collisions`, `global_no_z_fighting`, `global_room_contained`, `global_camera_clear`) and the `VerifiedScene` bundle. |
| `Veri3D/Compiler.lean` | Proof-carrying compiler emitting Three.js scene JSON bundles & Lean proof certificates. |
| `Veri3D/Components.lean` | Reusable articulated animated characters (standing, seated on bar stools, seated on booth benches), glassware, liquor bottles, pendant lamps, and spinning 4-blade ceiling fans. |
| `Veri3D/Scenes/AxiomBar.lean` | **Scene 1: The Axiom Lounge** — Full 3D cocktail bar with 6 animated characters, cocktail shaker, drinks, backlit bottle wall, interactive 3D POS & bar menu, retro 3D jukebox with animated equalizer, candlelit booth, and spinning ceiling fan (**20,100 rigid-body pairs covered**). |
| `Veri3D/Scenes/OrbitalDeck.lean` | **Scene 2: Orbital Command Deck** — Sci-fi 3D spatial GUI bridge with layered holographic solar orrery, interactive pushbuttons, sliding throttle, animated power columns, panoramic bridge telemetry, spinning sensor halo, and 2 animated officers (**3,160 rigid-body pairs covered**). |
| `Veri3D/Scenes/AutomatonPlaza.lean` | **Scene 3: VeriCity Automaton Courtyard** — Sunlit clockwork plaza with 6.2 m clock tower (swinging pendulum + Z-separated hour/minute hands), tiered fountain with 5 pulsing water jets, pergola colonnade, sculptural trees, interactive 3D wayfinding kiosk, 2 animated visitors, and hovering guide drone (**5,565 rigid-body pairs covered**). |
| `viewer/` | Interactive Three.js PBR viewer, raycasted clickable 3D GUI buttons, OrbitControls, verified camera presets, and live **Proof Inspector** (`[V]` Swept-Volume Envelopes, `[Z]` BVH Spatial Zones, `[H]` Hide HUD). |

---

## Quick Start

```bash
# 1. Formally verify all 3 scenes in Lean 4's kernel (zero sorry, axioms: [propext, Quot.sound])
lake build

# 2. Run the proof-carrying Lean 4 -> Three.js compiler
lake env lean --run Main.lean

# 3. Launch the interactive Three.js 3D viewer
cd viewer && npm install && npm run dev
# Open http://127.0.0.1:5173
```

### Audit and package

After installing viewer dependencies, run `sh scripts/check.sh` from the project root. It builds Lean, audits proof dependencies, runs regression cases, compares compiler output against the bundled JSON and generated contact checker and builds the viewer in a temporary folder. The scene bundles use only `propext` and `Quot.sound`. Some supporting lemmas also use `Classical.choice`.

Run `npm --prefix viewer run build` with Python 3 installed to produce `viewer/dist/Veri3D.zip` and the production viewer. Build once before using the ZIP link on the development server.

For browser regressions, run the Vite dev server and use `python3 scripts/test-contact.py` with Playwright Chromium installed. Set `CHROME_BIN` to use an existing Chrome executable. The optional argument is the local development URL. The test instruments only its own browser session. It exercises all ten characters and measures vertex-to-triangle distance at the stool and dancer.

### Interactive Viewer Controls
- **Orbit / Zoom / Pan:** Mouse drag & scroll wheel
- **Shader & Memory Options Panel (left):** Switch live between 5 shaders with verified resource metadata (`PBR`, `VRAM Heatmap`, `Cel Toon`, `Hologram`, `MM Grid`), 4 hardware VRAM limits (`16 MB Lean`, `48 MB Mobile`, `128 MB Desktop`, `256 MB Ultra`), and fine-grained `Mesh LOD` / `Shadow Map` overrides with live WebGL empirical memory verification
- **Click any glowing 3D button** in the scene (bar drink menu, POS kiosk, jukebox tracks, bridge alert switches, plaza wayfinding buttons) to trigger verified inward press-stroke animations and live scene updates
- **`[M]`** — Toggle the live **VRAM Memory Heatmap** GLSL shader
- **`[V]`** — Toggle Lean-verified swept-volume bounding envelopes (cyan = animated swept bounds including undulating noodly arms, green = static bounds, magenta = 150 mm camera clearance)
- **`[Z]`** — Toggle hierarchical BVH spatial verification zone envelopes
- **`[Space]`** — Pause / resume animations
- **`[1]`–`[5]`** — Smoothly glide between verified camera presets
- **`[H]`** — Toggle HUD overlay
