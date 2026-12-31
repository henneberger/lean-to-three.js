#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
lake build veri3d-compile
lake env lean scripts/Audit.lean
lake env lean examples/ServiceButton.lean
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT
lake exe veri3d-compile "$out"
diff -r viewer/src/generated "$out"
cd viewer
node test-arms.js
node test-navigation.js
node test-contact.js
./node_modules/.bin/vite build --outDir "$out/dist" --emptyOutDir
