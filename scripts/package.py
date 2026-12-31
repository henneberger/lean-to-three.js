"""Package the built viewer for offline use along with the complete project source."""
from pathlib import Path
import re
from zipfile import ZipFile, ZIP_DEFLATED

root = Path(__file__).resolve().parents[1]
viewer = root / "viewer"
dist = viewer / "dist"
html = (dist / "index.html").read_text()
js, = (dist / "assets").glob("*.js")
css, = (dist / "assets").glob("*.css")
# Inline the module so Chrome and Firefox can open it directly over file://.
html = re.sub(r'<script [^>]*src="/assets/[^"]+"></script>',
              lambda _: '<script type="module">' + js.read_text().replace('</script', r'<\/script') + '</script>', html)
html = re.sub(r'<link rel="stylesheet" [^>]*href="/assets/[^"]+">',
              lambda _: '<style>' + css.read_text() + '</style>', html)
html = re.sub(r'<a id="download"[^>]*>Download ZIP</a>', '', html)
files = [root / name for name in (
    "README.md", "examples/ServiceButton.lean", "lake-manifest.json", "lean-toolchain", "wrangler.jsonc",
    "viewer/package.json", "viewer/package-lock.json", "viewer/index.html",
    "viewer/test-box-reference.js", "viewer/test-contact.js", "viewer/test-arms.js", "viewer/test-navigation.js", "viewer/vite.config.js", "viewer/wrangler.jsonc")]
files.extend(root.glob("*.lean"))
files.extend((root / "Veri3D").rglob("*.lean"))
files.extend(p for p in (root / "scripts").glob("*") if p.suffix in {".lean", ".sh", ".py", ".js"})
files.extend(p for p in (viewer / "src").rglob("*") if p.suffix in {".js", ".css", ".json"})
archive = dist / "Veri3D.zip"
with ZipFile(archive, "w", ZIP_DEFLATED) as z:
    z.writestr("Veri3D/Open Veri3D.html", html)
    z.write(viewer / "node_modules/three/LICENSE", "Veri3D/THREE-LICENSE.txt")
    for path in sorted(files):
        z.write(path, "Veri3D/" + path.relative_to(root).as_posix())
print(f"Packaged {archive}")
