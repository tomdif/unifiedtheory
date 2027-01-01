#!/usr/bin/env bash
# Run with a built Clock checkout containing the BeadChain extension.
# Compile an isolated copy so we check the source and avoid stale oleans.
set -eu
src=$(cd "$(dirname "$0")" && pwd)
project=${1:?Pass a Clock root with the Doubling dependency built}
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT
cd "$project"
cp chain/Chain.lean "$stage/Chain.lean"
cp lean-toolchain "$stage/"
python3 - "$stage/Chain.lean" <<'PY'
from pathlib import Path
import sys,hashlib
source=Path(sys.argv[1]).read_bytes()
if hashlib.sha256(source).hexdigest()!='de2de7d5ee9585f6421d7d3c9375ed09ecac628c7e7df8c2fe4d8a71394bd8c3':
    sys.exit('Use the matching Chain.lean with the mirror theorems listed in the replay notes.')
PY
lake env sh -c 'set -e
cd "$1"
export LEAN_PATH="$PWD:$LEAN_PATH"
lean -o Chain.olean Chain.lean > upstream.log
lean -DwarningAsError=true "$2/BridgeButtons.lean"' sh "$stage" "$src"
