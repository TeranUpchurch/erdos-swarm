#!/usr/bin/env bash
# Merge per-cube results from finished jobs of cloud runs into a results file (unique by cube code).
# Usage: collect_cloud.sh <results-file> <run-id>...
R=$1; shift; REPO=TeranUpchurch/erdos-swarm; T=$(mktemp)
for RUN in "$@"; do
  for j in $(gh run view "$RUN" -R $REPO --json jobs --jq '.jobs[]|select(.status=="completed")|.databaseId' 2>/dev/null); do
    gh api --allow-escape-sequences repos/$REPO/actions/jobs/$j/logs 2>/dev/null | grep -ao "CUBE [0-9a-f]* [A-Z]* [0-9.]*s\|PART [0-9a-f]* .*\|=== WITNESS w_[0-9]*\.txt" >> $T || true
  done
done
{ [ -f "$R" ] && grep -a "^CUBE\|^PART\|^#" "$R"; grep -a "^CUBE\|^PART" $T; } | awk '/^#/{print; next} {k=$1" "$2" "$3" "$4" "$5; if(!s[k]++) print}' > "$R.tmp" && mv "$R.tmp" "$R"
grep -a "WITNESS" $T && echo "*** CLOUD WITNESS ***"
rm -f $T
echo "$(grep -c '^CUBE' "$R") cloud cubes, $(grep -c ' SAT ' "$R") SAT"
