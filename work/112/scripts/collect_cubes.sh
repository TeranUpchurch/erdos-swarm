#!/usr/bin/env bash
# Collect per-cube results of an erdos112-sat cube run and list unfinished cubes.
# Usage: collect_cubes.sh <run-id> <cube-file>   (writes done.txt, todo.txt in the current directory)
set -e
RUN=$1; CUBES=$2; REPO=TeranUpchurch/erdos-swarm
: > results.txt
for j in $(gh run view "$RUN" -R $REPO --json jobs --jq '.jobs[]|select(.status=="completed")|.databaseId'); do
  gh api --allow-escape-sequences repos/$REPO/actions/jobs/$j/logs 2>/dev/null | grep -ao "CUBE [0-9a-f]* [A-Z]* [0-9.]*s\|WITNESS [0-9]* arcs" >> results.txt || true
done
grep -a "WITNESS" results.txt && echo "*** WITNESS FOUND ***" || true
grep -a " SAT " results.txt && echo "*** SAT CUBE ***" || true
awk '$1=="CUBE"{print $2}' results.txt | sort -u > done.txt
sort -u "$CUBES" | comm -23 - done.txt > todo.txt
echo "done $(wc -l < done.txt), todo $(wc -l < todo.txt), UNSAT $(grep -ac ' UNSAT ' results.txt)"
