#!/usr/bin/env bash
# Usage: bash experiments/clock_flux/check_axis.sh /path/to/built/the-clock-with-one-button
set -eu
src=$(cd "$(dirname "$0")" && pwd)
project=${1:?Pass the root of the built Clock checkout}
digest=f6a04606e4a67e70d68c866d77db4412c4bc281289ed5a0447a237c052d8bf3b
cd "$project"
python3 - "$digest" <<'PY'
from pathlib import Path
import sys,hashlib
source=Path('chain/Chain.lean').read_bytes()
if hashlib.sha256(source).hexdigest()!=sys.argv[1]:
    sys.exit('Use the matching Chain.lean from commit 4e9797dcdb222e6a84377f6e58209eed1aa490b3.')
PY
lake env lean -DwarningAsError=true "$src/AxisWinding.lean"
