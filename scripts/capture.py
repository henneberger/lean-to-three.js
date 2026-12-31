#!/opt/homebrew/opt/python@3.11/bin/python3.11
"""
Capture high-resolution WebGL screenshots of all Lean-verified Veri3D scenes,
custom GLSL shader modes, and VRAM memory-limit views, AND empirically assert
that actual live Three.js WebGL GPU memory <= Lean 4's proven upper bounds!
"""
import subprocess
import sys
import time
from pathlib import Path
from playwright.sync_api import sync_playwright

ROOT = Path(__file__).resolve().parents[1]
OUT_DIR = ROOT / "screenshots"
OUT_DIR.mkdir(parents=True, exist_ok=True)

# (filename, scene_id, cam_idx, t_sec, shader_id, profile_id, overlay, zones, hud)
SHOTS = [
    ("01_axiom_bar_hero.png",     "axiom-bar",       0, 0.35, "pbr_standard", "desktop_128mb",   False, False, True),
    ("02_axiom_bar_closeup.png",  "axiom-bar",       1, 0.65, "pbr_standard", "desktop_128mb",   False, False, False),
    ("03_axiom_bar_booth.png",    "axiom-bar",       2, 1.10, "pbr_standard", "desktop_128mb",   False, False, False),
    ("04_axiom_bar_jukebox.png",  "axiom-bar",       3, 0.90, "pbr_standard", "desktop_128mb",   False, False, False),
    ("05_axiom_bar_proofs.png",   "axiom-bar",       0, 0.35, "pbr_standard", "desktop_128mb",   True,  True,  True),
    ("06_orbital_deck_hero.png",  "orbital-deck",    0, 0.80, "pbr_standard", "desktop_128mb",   False, False, True),
    ("07_orbital_deck_orrery.png","orbital-deck",    1, 1.40, "pbr_standard", "desktop_128mb",   False, False, False),
    ("08_orbital_deck_proofs.png","orbital-deck",    0, 0.80, "pbr_standard", "desktop_128mb",   True,  False, True),
    ("09_plaza_hero.png",         "automaton-plaza", 0, 0.70, "pbr_standard", "desktop_128mb",   False, False, True),
    ("10_plaza_clock_tower.png",  "automaton-plaza", 1, 1.25, "pbr_standard", "desktop_128mb",   False, False, False),
    ("11_plaza_proofs.png",       "automaton-plaza", 0, 0.70, "pbr_standard", "desktop_128mb",   True,  True,  True),
    # Verified Custom GLSL Shaders & Provable Memory Limit Renders!
    ("12_bar_vram_heatmap.png",   "axiom-bar",       0, 0.45, "vram_heatmap", "ultra_lean_16mb", False, False, True),
    ("13_bar_cel_toon.png",       "axiom-bar",       1, 0.65, "cel_toon",     "mobile_48mb",     False, False, True),
    ("14_bar_holo_scan.png",      "axiom-bar",       0, 0.85, "holo_scan",    "ultra_lean_16mb", False, False, True),
    ("15_deck_mm_grid.png",       "orbital-deck",    0, 0.80, "neon_grid",    "ultra_lean_16mb", False, False, True),
    ("16_plaza_vram_heatmap.png", "automaton-plaza", 0, 0.70, "vram_heatmap", "ultra_lean_16mb", False, False, True),
]

def main():
    srv = subprocess.Popen(
        ["npx", "vite", "preview", "--host", "127.0.0.1", "--port", "4173", "--strictPort"],
        cwd=str(ROOT / "viewer"),
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    time.sleep(1.5)
    errors = []

    try:
        with sync_playwright() as p:
            browser = p.chromium.launch(
                executable_path="/Applications/Google Chrome.app/Contents/MacOS/Google Chrome",
                headless=True,
                args=[
                    "--use-gl=angle",
                    "--use-angle=metal",
                    "--enable-webgl",
                    "--ignore-gpu-blocklist",
                    "--no-sandbox",
                ],
            )
            page = browser.new_page(viewport={"width": 1440, "height": 900}, device_scale_factor=1)
            page.on("pageerror", lambda err: errors.append(f"PAGEERROR: {err}"))
            page.on("console", lambda msg: errors.append(f"CONSOLE {msg.type}: {msg.text}") if msg.type == "error" else None)

            page.goto("http://127.0.0.1:4173/?scene=axiom-bar&cam=0&t=0.35", wait_until="networkidle")
            page.wait_for_function("() => Boolean(window.__VERI3D__)")
            time.sleep(0.4)

            # 1. Empirical WebGL GPU Memory Soundness Audit across ALL 3 scenes x 4 memory profiles!
            print("=== EMPIRICAL WEBGL GPU MEMORY SOUNDNESS AUDIT ===")
            for sid in ["axiom-bar", "orbital-deck", "automaton-plaza"]:
                for pid in ["ultra_lean_16mb", "mobile_48mb", "desktop_128mb", "workstation_256mb"]:
                    audit = page.evaluate(
                        "([s, p]) => {"
                        "  window.__VERI3D__.loadScene(s, 0);"
                        "  window.__VERI3D__.setProfile(p);"
                        "  window.__VERI3D__.setShader('vram_heatmap');"
                        "  return window.__VERI3D__.getMemoryAudit();"
                        "}",
                        [sid, pid],
                    )
                    live_g = audit["live"]["actualGeomBytes"]
                    prov_g = audit["proven"]["geomBytes"]
                    live_t = audit["live"]["actualTriangles"]
                    prov_t = audit["proven"]["triangles"]
                    tot_v  = audit["proven"]["totalVramBytes"]
                    max_v  = audit["proven"]["maxVramBytes"]
                    ok_g = live_g <= prov_g
                    ok_t = live_t <= prov_t
                    ok_v = tot_v <= max_v
                    print(
                        f"  [{sid:15s} | {pid:16s}] "
                        f"liveGeom={live_g/1e6:.2f}MB <= lean={prov_g/1e6:.2f}MB ({'OK' if ok_g else 'FAIL'}) | "
                        f"liveTris={live_t} <= lean={prov_t} ({'OK' if ok_t else 'FAIL'}) | "
                        f"vram={tot_v/(1024*1024):.2f}/{max_v/(1024*1024):.0f}MB ({'OK' if ok_v else 'FAIL'})"
                    )
                    if not (ok_g and ok_t and ok_v):
                        errors.append(f"SOUNDNESS VIOLATION on {sid}/{pid}: liveGeom={live_g} vs {prov_g}, liveTris={live_t} vs {prov_t}")

            # 2. Capture all 16 WebGL renders
            for fname, scene_id, cam_idx, t_sec, shader_id, profile_id, overlay, zones, hud in SHOTS:
                page.evaluate(
                    "([sid, cidx, t, sh, pr, ov, zn, h]) => {"
                    "  window.__VERI3D__.loadScene(sid, cidx);"
                    "  window.__VERI3D__.setProfile(pr);"
                    "  window.__VERI3D__.setShader(sh);"
                    "  window.__VERI3D__.setOverlay(ov, zn);"
                    "  window.__VERI3D__.setHud(h);"
                    "  window.__VERI3D__.setTime(t);"
                    "}",
                    [scene_id, cam_idx, t_sec, shader_id, profile_id, overlay, zones, hud],
                )
                page.evaluate("() => new Promise(r => requestAnimationFrame(() => requestAnimationFrame(r)))")
                out_path = OUT_DIR / fname
                page.screenshot(path=str(out_path))
                print(f"Captured {out_path.name}")

            browser.close()
    finally:
        srv.terminate()
        try:
            srv.wait(timeout=3)
        except subprocess.TimeoutExpired:
            srv.kill()

    if errors:
        print("ERRORS DETECTED:")
        for e in errors:
            print("  ", e)
        sys.exit(1)
    print(f"All {len(SHOTS)} renders & 12 empirical WebGL memory audits passed with 0 errors!")

if __name__ == "__main__":
    main()
