#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_NUM_THREADS="${LEAN_NUM_THREADS:-4}"
lake_cmd=(lake)
if [[ -n "${LAKE_PACKAGES_OVERRIDE:-}" ]]; then
  lake_cmd+=("--packages=$LAKE_PACKAGES_OVERRIDE")
fi
lean --version
lake --version
if [[ "${1:-}" != "--use-existing-cache" ]]; then
  "${lake_cmd[@]}" exe cache get
fi
"${lake_cmd[@]}" build
"${lake_cmd[@]}" env lean -s65536 CheckStack.lean
"${lake_cmd[@]}" env lean -s65536 --run ReplayStack.lean
"${lake_cmd[@]}" env lean -s65536 StackPaths.lean
