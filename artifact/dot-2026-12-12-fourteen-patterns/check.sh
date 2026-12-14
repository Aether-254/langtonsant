#!/usr/bin/env bash
set -euo pipefail
p=$(cd "$(dirname "$0")" && pwd)
: "${1:?provide the absolute colon-separated prerequisite LEAN_PATH}"
out=$(mktemp -d)
trap 'rm -rf -- "$out"' EXIT
(cd "$p"; sha256sum -c SHA256SUMS.txt)
export LEAN_PATH="$out:$1"
cp "$p/"*.lean "$out"/
cd "$out"
lean --version | grep -F 'version 4.36.0,'
for f in FourteenPattern FourteenPatternExamples; do
  lean -j1 -M1740 -DwarningAsError=true -o "$f.olean" "$f.lean" | tee "$f.log"
  cmp "$p/axioms-$f.txt" "$f.log"
  ! grep -Eq 'sorryAx|ofReduceBool' "$f.log"
done
lean -j1 -M1740 -DwarningAsError=true -o FourteenBinaryNat.olean FourteenBinaryNat.lean
printf '\001\002\203\377' > fixture.bin
cat > ReadFixture.lean <<'LEAN'
import FourteenBinaryNat
def loaded : Nat := natLE% "fixture.bin" bytes 4
theorem literal : loaded=0xff830201 := by decide +kernel
theorem endpoints : (loaded &&& 255)=1 ∧ (loaded >>> 24)=255 := by decide +kernel
#print axioms literal
#print axioms endpoints
LEAN
lean -j1 -M1740 -DwarningAsError=true ReadFixture.lean | tee ReadFixture.log
! grep -Eq 'sorryAx|ofReduceBool' ReadFixture.log
