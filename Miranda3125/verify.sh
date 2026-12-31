#!/bin/sh
set -eu
d=$(CDPATH= cd "$(dirname "$0")" && pwd)
cd "$d/.."
tmp=$(mktemp -d "${TMPDIR:-/tmp}/miranda3125.XXXXXXXX")
lake env lean --version
lake build Miranda3125 > "$tmp/build.log" 2>&1 || { cat "$tmp/build.log"; exit 1; }
mkdir "$tmp/Miranda3125"
if grep -nE 'sorry|admit|axiom |Classical|native_decide|maxHeartbeats|Mathlib|unsafe|implemented_by' "$d"/*.lean; then
  exit 1
fi
echo 'Forbidden pattern matches  0'
for m in CransDiagramCheck CransTargetCheck ArtinWords ArtinGray ArtinClasses Reflection Truncation MirandaExample; do
  printf '\nCompiling %s\n' "$m"
  if ! lake env sh -c 'export LEAN_PATH="$1:$LEAN_PATH"; exec lean -DwarningAsError=true -R . -o "$1/Miranda3125/$2.olean" "Miranda3125/$2.lean"' verify "$tmp" "$m" > "$tmp/$m.log" 2>&1; then
    cat "$tmp/$m.log"
    exit 1
  fi
  cat "$tmp/$m.log"
  grep -E 'depends on axioms|does not depend on any axioms' "$tmp/$m.log" >> "$tmp/audit"
done
if grep -Ev "does not depend on any axioms|depends on axioms: \[(propext|Quot\.sound|propext, Quot\.sound|Quot\.sound, propext)\]$" "$tmp/audit"; then
  exit 1
fi
test "$(grep -h '^#print axioms ' "$d"/*.lean | wc -l)" -eq "$(wc -l < "$tmp/audit")"
printf '\nAudited declarations  '
wc -l < "$tmp/audit"
echo 'All eight modules passed'
