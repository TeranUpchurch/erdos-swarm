#!/usr/bin/env bash
# Merge per-cube result lines from local solver logs into a results file (unique by cube code).
# Usage: gather_local.sh <log-dir> <results-file>
D=$1; R=$2
{ [ -f "$R" ] && grep -a "^CUBE" "$R"; cat "$D"/*.log 2>/dev/null | grep -a "^CUBE"; } | awk '!seen[$2]++' | sort -k2 > "$R.tmp" && mv "$R.tmp" "$R"
echo "$(grep -c . "$R") cubes, $(grep -c ' UNSAT ' "$R") UNSAT, $(grep -c ' SAT ' "$R") SAT"
