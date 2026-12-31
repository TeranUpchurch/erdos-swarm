# Export generators of all transitive groups of degree DMIN..DMAX as orbsearch configs.
# Run: gap -q -b transitive.g  (with variables N, E, DMIN, DMAX set by a prefix file)
PermStr := function(p, d)
  return JoinStringsWithSeparator(List([1..d], i -> String(i^p - 1)), ",");
end;
out := OutputTextFile("transitive_configs.txt", false);
SetPrintFormattingStatus(out, false);
for d in [DMIN..DMAX] do
  nr := NrTransitiveGroups(d);
  for i in [1..nr] do
    G := TransitiveGroup(d, i);
    gens := GeneratorsOfGroup(G);
    if Length(gens) = 0 then continue; fi;
    s := JoinStringsWithSeparator(List(gens, g -> PermStr(g, d)), "/");
    AppendTo(out, String(N), " ", String(NE), " G:", String(d), ":", s, "\n");
  od;
  Print("degree ", d, ": ", nr, " groups\n");
od;
CloseStream(out);
QUIT;
