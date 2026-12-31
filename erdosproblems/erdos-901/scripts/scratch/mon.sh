#!/bin/bash
# usage: mon.sh  -- exits on n=5 hit, orbit gen completion (once), or all runs complete
cd "$(dirname "$0")/wave1"
R=TeranUpchurch/erdos-swarm
for i in $(seq 1 100); do
  done_all=1; ev=""
  for r in 52411471127 52411430904 52411430835; do
    s=$(gh run view $r -R $R --json status,jobs --jq '.status, (.jobs[]|select(.status=="completed")|"\(.databaseId)|\(.name)|\(.conclusion)")' 2>/dev/null) || { done_all=0; continue; }
    st=$(echo "$s" | head -1); [ "$st" = completed ] || done_all=0
    while IFS='|' read -r id name concl; do
      [ -z "$id" ] && continue
      [ -f logs/$r.$id.log ] && continue
      gh api --allow-escape-sequences repos/$R/actions/jobs/$id/logs > tmp.log 2>/dev/null || continue
      sed 's/^[0-9T:.-]*Z //; s/\x1b\[[0-9;]*m//g' tmp.log > logs/$r.$id.log
      ev="$ev\n$r job $id $name $concl"
      h=$( { grep -E -A1 'FOUND n=5 .* m=([1-4][0-9]|50) ' logs/$r.$id.log; grep -E '^RESULT .* n=5 .*best=([0-9]|[1-4][0-9]|50) ' logs/$r.$id.log; } )
      if [ -n "$h" ]; then echo "HIT in run $r job $id"; echo "$h" | head -30; exit 0; fi
      if [ "$name" = gen ] && [ ! -f genseen ]; then touch genseen; echo "GEN done $concl id=$id"; exit 0; fi
      [ "$concl" != success ] && { echo "NONSUCCESS $r $name $concl $id"; exit 0; }
    done < <(echo "$s" | tail -n +2)
  done
  [ $done_all = 1 ] && { echo ALLDONE; exit 0; }
  sleep 300
done
echo "loop limit"
