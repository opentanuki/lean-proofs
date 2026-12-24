# Permutation representations of the exceptional Coxeter groups on the cosets of a maximal
# parabolic subgroup, and commutator words for the generators s_1 s_i of the rotation subgroup.
Reset(GlobalMersenneTwister, 1);; Reset(GlobalRandomSource, 1);;
mats := rec(
  E6 := [[1,2,3,2,2,2],[2,1,2,3,2,2],[3,2,1,3,2,2],[2,3,3,1,3,2],[2,2,2,3,1,3],[2,2,2,2,3,1]],
  E7 := [[1,2,3,2,2,2,2],[2,1,2,3,2,2,2],[3,2,1,3,2,2,2],[2,3,3,1,3,2,2],[2,2,2,3,1,3,2],[2,2,2,2,3,1,3],[2,2,2,2,2,3,1]],
  E8 := [[1,2,3,2,2,2,2,2],[2,1,2,3,2,2,2,2],[3,2,1,3,2,2,2,2],[2,3,3,1,3,2,2,2],[2,2,2,3,1,3,2,2],[2,2,2,2,3,1,3,2],[2,2,2,2,2,3,1,3],[2,2,2,2,2,2,3,1]],
  F4 := [[1,3,2,2],[3,1,4,2],[2,4,1,3],[2,2,3,1]],
  G2 := [[1,6],[6,1]],
  H3 := [[1,3,2],[3,1,5],[2,5,1]],
  H4 := [[1,3,2,2],[3,1,3,2],[2,3,1,5],[2,2,5,1]]);;
drop := rec(E6 := 1, E7 := 7, E8 := 8, F4 := 4, G2 := 2, H3 := 1, H4 := 1);;
orders := rec(E6 := 51840, E7 := 2903040, E8 := 696729600, F4 := 1152, G2 := 12, H3 := 120, H4 := 14400);;
perfect := rec(E6 := true, E7 := true, E8 := true, F4 := false, G2 := false, H3 := true, H4 := true);;
out := OutputTextFile("coxeter.json", false);; SetPrintFormattingStatus(out, false);; PrintTo(out, "{");;
first := true;;
for name in ["G2", "H3", "F4", "E6", "H4", "E7", "E8"] do
  M := mats.(name);; r := Length(M);;
  F := FreeGroup(r);; g := GeneratorsOfGroup(F);;
  rels := [];;
  for i in [1..r] do for j in [i..r] do Add(rels, (g[i]*g[j])^M[i][j]); od; od;
  W := F / rels;; gw := GeneratorsOfGroup(W);;
  P := Subgroup(W, gw{Difference([1..r], [drop.(name)])});;
  hom := FactorCosetAction(W, P);;
  gens := List(gw, x -> Image(hom, x));;
  N := Index(W, P);;
  G := Group(gens);;
  Print(name, " degree ", N, " order ", Size(G), " expected ", orders.(name), "\n");
  imgs := List(gens, p -> List([1..N], i -> i^p - 1));;
  if not first then AppendTo(out, ","); fi; first := false;;
  AppendTo(out, "\"", name, "\": {\"degree\": ", N, ", \"order\": ", Size(G), ", \"generators\": ", imgs);
  if perfect.(name) then
    # Lean's generators of the rotation subgroup are phi(s_1) phi(s_i), the GAP products gens[i]*gens[1].
    kg := List([2..r], i -> gens[i]*gens[1]);;
    K := Group(kg);;
    Print(name, " rotation subgroup order ", Size(K), " perfect ", IsPerfect(K), "\n");
    FK := FreeGroup(r - 1);; hk := GroupHomomorphismByImagesNC(FK, K, GeneratorsOfGroup(FK), kg);;
    data := [];;
    for x0 in kg do
      repeat
        yw := PseudoRandom(FK : radius := 12);;
        y := Image(hk, yw);;
        x := RepresentativeAction(K, y, y*x0);;
      until x <> fail;
      xw := PreImagesRepresentative(hk, x);;
      Add(data, [LetterRepAssocWord(UnderlyingElement(xw)), LetterRepAssocWord(UnderlyingElement(yw))]);
    od;
    AppendTo(out, ", \"commutators\": ", data);
    Print(name, " words ", List(data, d -> List(d, Length)), "\n");
  fi;
  AppendTo(out, "}");
od;
AppendTo(out, "}");
CloseStream(out);
QUIT;
