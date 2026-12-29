#!/usr/bin/env bash
set -euo pipefail
audit="$(cd "$(dirname "$0")" && pwd)"
project="$(cd "$audit/.." && pwd)"
cd "$project"
if [[ "${1:-}" != "--use-existing-cache" ]]; then
  lake exe cache get
fi
tool="$(lake env lean --print-prefix)/bin/lean"
export LEAN_PATH="$(lake env printenv LEAN_PATH | python3 -c 'import os,sys;print(os.pathsep.join(os.path.abspath(p) for p in sys.stdin.read().strip().split(os.pathsep) if p))')"
work="$(mktemp -d)"
echo "Grouped verification directory: $work"
mkdir "$work/lib" "$work/LIN-PZK" "$work/additions" "$work/stack"
cp -R LinearTest Recovery Advance "$work/LIN-PZK/"
cp ./*.lean "$work/LIN-PZK/"
cp "$audit"/{additions,stack,batch,ext,alias}.txt "$work/"
for f in Batch BatchBase StackBuilder CheckStackAll ReplayStackAll; do cp "$audit/$f.lean.txt" "$work/$f.lean"; done
while read -r name; do cp "$name.lean" "$work/additions/"; done < "$work/additions.txt"
while read -r name; do cp "$name.lean" "$work/stack/"; done < "$work/stack.txt"
export LEAN_PATH="$work/lib:$LEAN_PATH"
cd "$work/LIN-PZK"
start=0
for end in 200 300 400 474 1010 1141 1315 1340 1406 1416; do
    driver=Batch.lean
    if ((end<=474)); then driver=BatchBase.lean; fi
    "$tool" -j2 -s65536 --run "../$driver" "$start" "$end" | tee "../run$end.log"
    start=$end
done
cd "$work"
awk '{print "additions/"$1".lean"; print "push"} END {print "write BatchComplete"; print "quit"}' additions.txt > verify.go
"$tool" -j2 -s65536 --run StackBuilder.lean Batch1416 verify | tee final.out
test -s lib/BatchComplete.olean
awk '{print "stack/"$1".lean"; print "push"} END {print "write BatchStack"; print "quit"}' stack.txt > buildall.go
"$tool" -j2 -s65536 --run StackBuilder.lean BatchComplete buildall | tee allstack.log
test -s lib/BatchStack.olean
"$tool" -j2 -s65536 --run ReplayStackAll.lean | tee kernelStack.log
"$tool" -j2 -s65536 CheckStackAll.lean | tee checkStack.log
