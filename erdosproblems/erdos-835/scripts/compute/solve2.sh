#!/bin/bash
# solve2.sh file.cnf seconds label : CaDiCaL and Kissat in parallel, first answer wins, prints RESULT line
F=$1; T=$2; L=$3
( timeout $((T+30)) ./cadical/build/cadical -q -t $T $F > c.out 2>&1 ) & PC=$!
( timeout $((T+30)) ./kissat/build/kissat -q --time=$T $F > k.out 2>&1 ) & PK=$!
S=$(date +%s); R=UNKNOWN
while kill -0 $PC 2>/dev/null || kill -0 $PK 2>/dev/null; do
  for o in c.out k.out; do
    if grep -q '^s UNSATISFIABLE' $o 2>/dev/null; then R=UNSAT; elif grep -q '^s SATISFIABLE' $o 2>/dev/null; then R=SAT; fi
  done
  [ $R != UNKNOWN ] && { kill $PC $PK 2>/dev/null; break; }
  sleep 2
done
for o in c.out k.out; do grep -q '^s UNSATISFIABLE' $o 2>/dev/null && R=UNSAT; grep -q '^s SATISFIABLE' $o 2>/dev/null && R=SAT; done
echo "RESULT $L: $R $(( $(date +%s) - S ))s"
[ $R = SAT ] && (grep '^v' c.out k.out | head -50)
true
