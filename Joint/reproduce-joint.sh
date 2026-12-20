#!/usr/bin/env bash
# Run in the extracted folder after rebuilding the pinned construction scope.
set -euo pipefail
umask 077
here=$(cd "$(dirname "$0")" && pwd)
port=$(realpath "${1:?Supply the compiled construction Port directory}")
test -f "$port/V14AllOptimalPairs.olean"
cd "$here"
sha256sum -c sources.sha256
(cd "$port"; sha256sum --quiet -c "$here/construction.sha256")
target=$(mktemp -d)
trap 'rm -f "$target"/{*.lean,*.olean,*.olean.private,*.olean.server,*.ir,*.ir.sig,stream.ndjson,queries.log};rmdir "$target"' EXIT
cp ConstructionPair.lean JointClaim.lean WitsProof.lean WitsJointSolution.lean WitsJointAudit.lean "$target/"
export LEAN_PATH="$target:$port:${LEAN_PATH:?Set LEAN_PATH from lake env in pinned Mathlib}"
export LEAN_NUM_THREADS=1
cd "$port"
lean --version | grep -F '611c117b'
bin="$(lean --print-prefix)/bin"
for m in ConstructionPair JointClaim WitsProof WitsJointSolution;do
 "$bin/lean" -j1 -R "$target" -o "$target/$m.olean" "$target/$m.lean"
done
"$bin/lean" -j1 -R "$target" "$target/WitsJointAudit.lean" | tee "$target/queries.log"
test "$(grep -Fc 'depends on axioms: [propext, Classical.choice, Quot.sound]' "$target/queries.log")" = 2
"$bin/leanexport" WitsJointSolution -- Wits.Gaussian.V14.Registration.v14_joint > "$target/stream.ndjson"
digest=$(sha256sum <"$target/stream.ndjson")
"$bin/leanchecker" --from-export "$target/stream.ndjson"
"$bin/con-ron" --verified --jobs=1 --progress=5000 "$target/stream.ndjson"
RAYON_NUM_THREADS=1 "$bin/nanoda_bin" "$here/nanoda.json" <"$target/stream.ndjson"
test "$(sha256sum <"$target/stream.ndjson")" = "$digest"
echo "Local joint export $digest"
