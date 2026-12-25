#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean_bin="${LEAN:-lean}"
"$lean_bin" --version
for proof in OneTest.lean OdorLearning.lean Mechanisms.lean; do
    echo "Checking $proof"
    "$lean_bin" -DwarningAsError=true "$proof"
done
