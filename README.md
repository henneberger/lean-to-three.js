# Veri3D — Formally Verified 3D GUI & Scene DSL (Lean 4 → Three.js)

**Veri3D** compiles three Lean 4 scenes to an interactive Three.js viewer. Extract the ZIP and double-click **Open Veri3D.html** to run it offline in a WebGL 2 browser. No server or installation is needed to play.

## Explore

Choose **Play as character** to enter third person. Choose **Walk freely** or press **F**. Press **C** to cycle through third-person character views, or choose one by name in the bottom menu. Hold the on-screen controls with a mouse or touchscreen, or move with **WASD**, hold **Shift** to run, and drag or use the arrow keys to look around. **H** hides the panels. **Esc** restores the scene and camera preset. Switching away from a character resets their position.

## What Lean checks

The compiler requires both a spatial certificate and a memory and shader certificate for each scene. The spatial proof covers disjoint rigid-body envelopes, room containment, local support rules and clearance at camera presets. Support references must name a different sibling. This local check does not establish that every attachment chain reaches the ground.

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
| `Veri3D/Scenes/AxiomBar.lean` | **Scene 1: The Axiom Lounge** — Full 3D cocktail bar with 6 animated characters, cocktail shaker, drinks, backlit bottle wall, interactive 3D POS & bar menu, retro 3D jukebox with animated equalizer, candlelit booth, and spinning ceiling fan (**20,100 pairwise collision proofs**). |
| `Veri3D/Scenes/OrbitalDeck.lean` | **Scene 2: Orbital Command Deck** — Sci-fi 3D spatial GUI bridge with layered holographic solar orrery, interactive pushbuttons, sliding throttle, animated power columns, panoramic bridge telemetry, spinning sensor halo, and 2 animated officers (**3,160 pairwise collision proofs**). |
| `Veri3D/Scenes/AutomatonPlaza.lean` | **Scene 3: VeriCity Automaton Courtyard** — Sunlit clockwork plaza with 6.2 m clock tower (swinging pendulum + Z-separated hour/minute hands), tiered fountain with 5 pulsing water jets, pergola colonnade, sculptural trees, interactive 3D wayfinding kiosk, 2 animated visitors, and hovering guide drone (**5,565 pairwise collision proofs**). |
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
- **Shader & Memory Options Panel (left):** Switch live between 5 Lean-verified shaders (`PBR`, `VRAM Heatmap`, `Cel Toon`, `Hologram`, `MM Grid`), 4 hardware VRAM limits (`16 MB Lean`, `48 MB Mobile`, `128 MB Desktop`, `256 MB Ultra`), and fine-grained `Mesh LOD` / `Shadow Map` overrides with live WebGL empirical memory verification
- **Click any glowing 3D button** in the scene (bar drink menu, POS kiosk, jukebox tracks, bridge alert switches, plaza wayfinding buttons) to trigger verified inward press-stroke animations and live scene updates
- **`[M]`** — Toggle the live **VRAM Memory Heatmap** GLSL shader
- **`[V]`** — Toggle Lean-verified swept-volume bounding envelopes (cyan = animated swept bounds including undulating noodly arms, green = static bounds, magenta = 150 mm camera clearance)
- **`[Z]`** — Toggle hierarchical BVH spatial verification zone envelopes
- **`[Space]`** — Pause / resume animations
- **`[1]`–`[5]`** — Smoothly glide between verified camera presets
- **`[H]`** — Toggle HUD overlay
