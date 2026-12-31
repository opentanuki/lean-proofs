import Catalogue.Properties.Support.ChevalleyRootElementsPoly
import Catalogue.Data.SimpleGroupsDataG2

/-! The tables of the root elements `x_α(s)` of the Chevalley basis of type $G_2$ and the identities
used for the Chevalley groups `G_2(K)`, each checked on every basis vector for all values of the
parameters `t` and `u`. The roots are numbered as in the datum: `0` and `1` are the simple roots
`a` (short) and `b` (long), then `a + b`, `2a + b`, `3a + b`, `3a + 2b`, and their negatives `6` to
`11`. -/

namespace Catalogue.Properties.ChevalleyGroupsG2Checks

open Catalogue.Properties.ChevalleyRootElements Catalogue.Properties.ChevalleyRootElementsPoly
  Catalogue.SimpleGroupsData

/-- The tables of the root elements `x_0(s), …, x_{11}(s)` of type $G_2$. -/
def tabs : List ColTree :=
  [(.node (.node (.node (.node .leaf 1 [607, 929, 1247] .leaf) 2 [862, 1187] .leaf) 3 [1117] (.node .leaf 6 [3169, 159] .leaf)) 8 [1891] (.node (.node (.node .leaf 9 [2146, 1955] .leaf) 10 [2401, 2209, 2017] .leaf) 12 [94] (.node .leaf 13 [97] .leaf))),
    (.node (.node (.node .leaf 0 [609] .leaf) 4 [1375] (.node .leaf 7 [3425, 415] .leaf)) 8 [1631] (.node (.node .leaf 11 [2657] .leaf) 12 [355] (.node .leaf 13 [350] .leaf))),
    (.node (.node (.node (.node .leaf 0 [866, 1443] .leaf) 3 [1379] .leaf) 6 [355] (.node .leaf 7 [95, 927, 1503] .leaf)) 8 [3427, 3169, 671] (.node (.node (.node .leaf 9 [1630, 413] .leaf) 11 [2399, 1697, 481] .leaf) 12 [609] (.node .leaf 13 [607] .leaf))),
    (.node (.node (.node (.node .leaf 0 [1123] .leaf) 2 [1373] .leaf) 6 [610, 1437] (.node .leaf 8 [94, 1181] .leaf)) 9 [3427, 3170, 927] (.node (.node .leaf 10 [1631, 671, 1505] .leaf) 11 [2145, 159, 1247] (.node .leaf 12 [863] .leaf))),
    (.node (.node (.node .leaf 1 [1377] .leaf) 6 [865] (.node .leaf 9 [95] .leaf)) 10 [3425, 3169, 1183] (.node (.node .leaf 11 [1887] .leaf) 12 [1117] (.node .leaf 13 [1121] .leaf))),
    (.node (.node (.node .leaf 7 [1121] .leaf) 8 [863] (.node .leaf 9 [609] .leaf)) 10 [351] (.node (.node .leaf 11 [3426, 3169, 1439] .leaf) 13 [1375] .leaf)),
    (.node (.node (.node (.node .leaf 0 [3167, 1695] .leaf) 2 [349] .leaf) 3 [606, 419] (.node .leaf 4 [863, 673, 479] .leaf)) 7 [2145, 2465, 2785] (.node (.node (.node .leaf 8 [2402, 2723] .leaf) 9 [2659] .leaf) 12 [1634] (.node .leaf 13 [1631] .leaf))),
    (.node (.node (.node .leaf 1 [3423, 1951] .leaf) 2 [97] (.node .leaf 5 [1119] .leaf)) 6 [2143] (.node (.node .leaf 10 [2913] .leaf) 12 [1885] (.node .leaf 13 [1890] .leaf))),
    (.node (.node (.node (.node .leaf 0 [1885] .leaf) 1 [1633, 2463, 3041] .leaf) 2 [3421, 3167, 2207] (.node .leaf 3 [98, 1949] .leaf)) 5 [865, 161, 2015] (.node (.node (.node .leaf 6 [2398, 2979] .leaf) 9 [2909] .leaf) 12 [2143] (.node .leaf 13 [2145] .leaf))),
    (.node (.node (.node (.node .leaf 0 [2142, 2973] .leaf) 2 [1634, 2717] .leaf) 3 [3421, 3166, 2463] (.node .leaf 4 [97, 2207, 3039] .leaf)) 5 [607, 1695, 2785] (.node (.node .leaf 6 [2653] .leaf) 8 [2915] (.node .leaf 12 [2401] .leaf))),
    (.node (.node (.node .leaf 0 [2399] .leaf) 3 [1633] (.node .leaf 4 [3423, 3167, 2719] .leaf)) 5 [353] (.node (.node .leaf 7 [2911] .leaf) 12 [2659] (.node .leaf 13 [2655] .leaf))),
    (.node (.node (.node .leaf 1 [2655] .leaf) 2 [2401] (.node .leaf 3 [2143] .leaf)) 4 [1889] (.node (.node .leaf 5 [3422, 3167, 2975] .leaf) 13 [2913] .leaf))]

/-- The codes of the structure constants of type $G_2$ have distinct keys. -/
theorem sorted : keysSorted G2.data.codes = true := by decide +kernel

/-- The tables agree with the structure constants. -/
theorem ok : ∀ i < 12, ColTree.ok G2.data.dim (codesOf G2.data.codes i) i (tabs.getD i .leaf) = true := by
  decide +kernel

/-- Every root element satisfies `x_g(t) x_g(-t) = 1`. -/
theorem inv : ∀ g < 12, checkEqT G2.data.dim tabs 0 [(g, 1, 1, 0), (g, -1, 1, 0)] [] = true := by
  decide +kernel

/-- The long root element `x_{1}(t)` is the commutator `[x_{5}(-1 t), x_{10}(1)]`. -/
theorem long_1 : checkEqT G2.data.dim tabs 0 [(5, -1, 1, 0), (10, 1, 0, 0), (5, 1, 1, 0), (10, -1, 0, 0)]
    [(1, 1, 1, 0)] = true := by decide +kernel

/-- The long root element `x_{4}(t)` is the commutator `[x_{5}(1 t), x_{7}(1)]`. -/
theorem long_4 : checkEqT G2.data.dim tabs 0 [(5, 1, 1, 0), (7, 1, 0, 0), (5, -1, 1, 0), (7, -1, 0, 0)]
    [(4, 1, 1, 0)] = true := by decide +kernel

/-- The long root element `x_{5}(t)` is the commutator `[x_{1}(-1 t), x_{4}(1)]`. -/
theorem long_5 : checkEqT G2.data.dim tabs 0 [(1, -1, 1, 0), (4, 1, 0, 0), (1, 1, 1, 0), (4, -1, 0, 0)]
    [(5, 1, 1, 0)] = true := by decide +kernel

/-- The long root element `x_{7}(t)` is the commutator `[x_{4}(-1 t), x_{11}(1)]`. -/
theorem long_7 : checkEqT G2.data.dim tabs 0 [(4, -1, 1, 0), (11, 1, 0, 0), (4, 1, 1, 0), (11, -1, 0, 0)]
    [(7, 1, 1, 0)] = true := by decide +kernel

/-- The long root element `x_{10}(t)` is the commutator `[x_{1}(1 t), x_{11}(1)]`. -/
theorem long_10 : checkEqT G2.data.dim tabs 0 [(1, 1, 1, 0), (11, 1, 0, 0), (1, -1, 1, 0), (11, -1, 0, 0)]
    [(10, 1, 1, 0)] = true := by decide +kernel

/-- The long root element `x_{11}(t)` is the commutator `[x_{7}(1 t), x_{10}(1)]`. -/
theorem long_11 : checkEqT G2.data.dim tabs 0 [(7, 1, 1, 0), (10, 1, 0, 0), (7, -1, 1, 0), (10, -1, 0, 0)]
    [(11, 1, 1, 0)] = true := by decide +kernel

/-- The commutator `[x_{0}(t), x_{1}(u)]` is `x_{2}(-1 t u) x_{3}(1 t^2 u) x_{4}(-1 t^3 u) x_{5}(2 t^3 u^2)`. -/
theorem rel_0_1 : checkEqT G2.data.dim tabs 0 [(0, 1, 1, 0), (1, 1, 0, 1), (0, -1, 1, 0), (1, -1, 0, 1)]
    [(2, -1, 1, 1), (3, 1, 2, 1), (4, -1, 3, 1), (5, 2, 3, 2)] = true := by
  decide +kernel

/-- The commutator `[x_{2}(t), x_{7}(u)]` is `x_{0}(-1 t u) x_{3}(-1 t^2 u) x_{5}(-1 t^3 u) x_{4}(2 t^3 u^2)`. -/
theorem rel_2_7 : checkEqT G2.data.dim tabs 0 [(2, 1, 1, 0), (7, 1, 0, 1), (2, -1, 1, 0), (7, -1, 0, 1)]
    [(0, -1, 1, 1), (3, -1, 2, 1), (5, -1, 3, 1), (4, 2, 3, 2)] = true := by
  decide +kernel

/-- The commutator `[x_{6}(t), x_{7}(u)]` is `x_{8}(1 t u) x_{9}(1 t^2 u) x_{10}(1 t^3 u) x_{11}(2 t^3 u^2)`. -/
theorem rel_6_7 : checkEqT G2.data.dim tabs 0 [(6, 1, 1, 0), (7, 1, 0, 1), (6, -1, 1, 0), (7, -1, 0, 1)]
    [(8, 1, 1, 1), (9, 1, 2, 1), (10, 1, 3, 1), (11, 2, 3, 2)] = true := by
  decide +kernel

/-- The commutator `[x_{8}(t), x_{1}(u)]` is `x_{6}(1 t u) x_{9}(-1 t^2 u) x_{11}(1 t^3 u) x_{10}(2 t^3 u^2)`. -/
theorem rel_8_1 : checkEqT G2.data.dim tabs 0 [(8, 1, 1, 0), (1, 1, 0, 1), (8, -1, 1, 0), (1, -1, 0, 1)]
    [(6, 1, 1, 1), (9, -1, 2, 1), (11, 1, 3, 1), (10, 2, 3, 2)] = true := by
  decide +kernel

/-- The short root elements satisfy `x_g(t) x_g(u) = x_g(t + u)`. -/
theorem add : ∀ g ∈ [0, 2, 3, 6, 8, 9], checkEqP G2.data.dim tabs 0 [(g, [[], [1]]), (g, [[0, 1]])]
    [(g, [[0, 1], [1]])] = true := by
  decide +kernel

end Catalogue.Properties.ChevalleyGroupsG2Checks
