import Catalogue.Properties.Support.ChevalleyCommutators
import Catalogue.Data.SimpleGroupsDataD4

/-! The tables of the root elements `x_α(s)` of the Chevalley basis of type $D_4$, and the
commutator relations among the root elements of the roots fixed by the triality symmetry. -/

namespace Catalogue.Properties.ChevalleyGroupsD4Tables

open Catalogue.Properties.ChevalleyRootElements Catalogue.Properties.ChevalleyCommutators
  Catalogue.SimpleGroupsData

/-- The tables of the root elements `x_0(s), …, x_{23}(s)` of type $D_4$. -/
def tabs : List ColTree :=
  [(.node (.node (.node (.node .leaf 1 [1119] .leaf) 5 [1887] .leaf) 6 [2143] (.node (.node .leaf 9 [2655] .leaf) 12 [6241, 159] .leaf)) 16 [3425] (.node (.node (.node .leaf 19 [4449] .leaf) 20 [4705] .leaf) 22 [5473] (.node (.node .leaf 24 [94] .leaf) 25 [97] .leaf))),
    (.node (.node (.node (.node .leaf 0 [1121] .leaf) 2 [1375] (.node .leaf 3 [1631] .leaf)) 10 [2911] (.node (.node .leaf 13 [6497, 415] .leaf) 16 [3167] .leaf)) 17 [3681] (.node (.node (.node .leaf 18 [3937] .leaf) 23 [5729] (.node .leaf 24 [353] .leaf)) 25 [350] (.node (.node .leaf 26 [353] .leaf) 27 [353] .leaf))),
    (.node (.node (.node (.node .leaf 1 [1377] .leaf) 4 [1889] .leaf) 6 [2401] (.node (.node .leaf 8 [2657] .leaf) 14 [6753, 671] .leaf)) 17 [3423] (.node (.node (.node .leaf 19 [4191] .leaf) 21 [4703] .leaf) 22 [5215] (.node (.node .leaf 25 [609] .leaf) 26 [606] .leaf))),
    (.node (.node (.node (.node .leaf 1 [1633] .leaf) 4 [2145] .leaf) 5 [2401] (.node (.node .leaf 7 [2657] .leaf) 15 [7009, 927] .leaf)) 18 [3423] (.node (.node (.node .leaf 20 [4191] .leaf) 21 [4447] .leaf) 22 [4959] (.node (.node .leaf 25 [865] .leaf) 27 [862] .leaf))),
    (.node (.node (.node (.node .leaf 2 [1887] .leaf) 3 [2143] (.node .leaf 9 [2913] .leaf)) 12 [353] (.node (.node .leaf 13 [95] .leaf) 16 [6497, 6241, 1183] .leaf)) 19 [3681] (.node (.node (.node .leaf 20 [3937] .leaf) 23 [5471] (.node .leaf 24 [1119] .leaf)) 25 [1119] (.node (.node .leaf 26 [1121] .leaf) 27 [1121] .leaf))),
    (.node (.node (.node (.node .leaf 0 [1889] .leaf) 3 [2399] (.node .leaf 8 [2913] .leaf)) 13 [609] (.node (.node .leaf 14 [351] .leaf) 17 [6753, 6497, 1439] .leaf)) 19 [3167] (.node (.node (.node .leaf 21 [3937] .leaf) 23 [5215] (.node .leaf 24 [1377] .leaf)) 25 [1375] (.node (.node .leaf 26 [1375] .leaf) 27 [1377] .leaf))),
    (.node (.node (.node (.node .leaf 0 [2145] .leaf) 2 [2399] (.node .leaf 7 [2913] .leaf)) 13 [865] (.node (.node .leaf 15 [351] .leaf) 18 [7009, 6497, 1695] .leaf)) 20 [3167] (.node (.node (.node .leaf 21 [3681] .leaf) 23 [4959] (.node .leaf 24 [1633] .leaf)) 25 [1631] (.node (.node .leaf 26 [1633] .leaf) 27 [1631] .leaf))),
    (.node (.node (.node (.node .leaf 3 [2655] .leaf) 6 [2911] (.node .leaf 12 [1377] .leaf)) 14 [1119] (.node (.node .leaf 16 [609] .leaf) 17 [95] .leaf)) 19 [6753, 6497, 6241, 1951] (.node (.node (.node .leaf 22 [3937] .leaf) 23 [4705] .leaf) 24 [1887] (.node (.node .leaf 26 [1887] .leaf) 27 [1889] .leaf))),
    (.node (.node (.node (.node .leaf 2 [2655] .leaf) 5 [2911] (.node .leaf 12 [1633] .leaf)) 15 [1119] (.node (.node .leaf 16 [865] .leaf) 18 [95] .leaf)) 20 [7009, 6497, 6241, 2207] (.node (.node (.node .leaf 22 [3681] .leaf) 23 [4449] .leaf) 24 [2143] (.node (.node .leaf 26 [2145] .leaf) 27 [2143] .leaf))),
    (.node (.node (.node (.node .leaf 0 [2657] .leaf) 4 [2911] (.node .leaf 14 [1631] .leaf)) 15 [1375] (.node (.node .leaf 17 [865] .leaf) 18 [609] .leaf)) 21 [7009, 6753, 6497, 2463] (.node (.node (.node .leaf 22 [3167] .leaf) 23 [4193] .leaf) 24 [2401] (.node (.node .leaf 26 [2399] .leaf) 27 [2399] .leaf))),
    (.node (.node (.node (.node .leaf 1 [2913] .leaf) 12 [2401] (.node .leaf 14 [2143] .leaf)) 15 [1887] (.node (.node .leaf 19 [865] .leaf) 20 [609] .leaf)) 21 [95] (.node (.node (.node .leaf 22 [7009, 6753, 6497, 6241, 2719] .leaf) 23 [3423] (.node .leaf 24 [2655] .leaf)) 25 [2657] (.node (.node .leaf 26 [2655] .leaf) 27 [2655] .leaf))),
    (.node (.node (.node (.node .leaf 13 [2657] .leaf) 16 [2399] .leaf) 17 [2143] (.node (.node .leaf 18 [1887] .leaf) 19 [1633] .leaf)) 20 [1377] (.node (.node (.node .leaf 21 [1121] .leaf) 22 [351] .leaf) 23 [7009, 6753, 6498, 6241, 2975] (.node .leaf 25 [2911] .leaf))),
    (.node (.node (.node (.node .leaf 0 [6239, 3231] .leaf) 4 [351] .leaf) 7 [1375] (.node (.node .leaf 8 [1631] .leaf) 10 [2399] .leaf)) 13 [4193] (.node (.node (.node .leaf 17 [4961] .leaf) 18 [5217] .leaf) 21 [5729] (.node (.node .leaf 24 [3170] .leaf) 25 [3167] .leaf))),
    (.node (.node (.node (.node .leaf 1 [6495, 3487] .leaf) 4 [97] (.node .leaf 5 [607] .leaf)) 6 [863] (.node (.node .leaf 11 [2655] .leaf) 12 [4191] .leaf)) 14 [4449] (.node (.node (.node .leaf 15 [4705] .leaf) 22 [5985] (.node .leaf 24 [3423] .leaf)) 25 [3426] (.node (.node .leaf 26 [3423] .leaf) 27 [3423] .leaf))),
    (.node (.node (.node (.node .leaf 2 [6751, 3743] .leaf) 5 [353] .leaf) 7 [1121] (.node (.node .leaf 9 [1633] .leaf) 10 [2145] .leaf)) 13 [4447] (.node (.node (.node .leaf 16 [4959] .leaf) 18 [5471] .leaf) 20 [5727] (.node (.node .leaf 25 [3679] .leaf) 26 [3682] .leaf))),
    (.node (.node (.node (.node .leaf 3 [7007, 3999] .leaf) 6 [353] .leaf) 8 [1121] (.node (.node .leaf 9 [1377] .leaf) 10 [1889] .leaf)) 13 [4703] (.node (.node (.node .leaf 16 [5215] .leaf) 17 [5471] .leaf) 19 [5727] (.node (.node .leaf 25 [3935] .leaf) 27 [3938] .leaf))),
    (.node (.node (.node (.node .leaf 0 [3423] .leaf) 1 [3169] (.node .leaf 4 [6495, 6239, 4255] .leaf)) 7 [607] (.node (.node .leaf 8 [863] .leaf) 11 [2401] .leaf)) 14 [4961] (.node (.node (.node .leaf 15 [5217] .leaf) 21 [5983] (.node .leaf 24 [4193] .leaf)) 25 [4193] (.node (.node .leaf 26 [4191] .leaf) 27 [4191] .leaf))),
    (.node (.node (.node (.node .leaf 1 [3679] .leaf) 2 [3425] (.node .leaf 5 [6751, 6495, 4511] .leaf)) 7 [97] (.node (.node .leaf 9 [863] .leaf) 11 [2145] .leaf)) 12 [4959] (.node (.node (.node .leaf 15 [5473] .leaf) 20 [5983] (.node .leaf 24 [4447] .leaf)) 25 [4449] (.node (.node .leaf 26 [4449] .leaf) 27 [4447] .leaf))),
    (.node (.node (.node (.node .leaf 1 [3935] .leaf) 3 [3425] (.node .leaf 6 [7007, 6495, 4767] .leaf)) 8 [97] (.node (.node .leaf 9 [607] .leaf) 11 [1889] .leaf)) 12 [5215] (.node (.node (.node .leaf 14 [5473] .leaf) 19 [5983] (.node .leaf 24 [4703] .leaf)) 25 [4705] (.node (.node .leaf 26 [4703] .leaf) 27 [4705] .leaf))),
    (.node (.node (.node (.node .leaf 0 [4447] .leaf) 2 [4193] (.node .leaf 4 [3679] .leaf)) 5 [3169] (.node (.node .leaf 7 [6751, 6495, 6239, 5023] .leaf) 10 [863] .leaf)) 11 [1631] (.node (.node (.node .leaf 15 [5729] .leaf) 18 [5985] .leaf) 24 [4961] (.node (.node .leaf 26 [4961] .leaf) 27 [4959] .leaf))),
    (.node (.node (.node (.node .leaf 0 [4703] .leaf) 3 [4193] (.node .leaf 4 [3935] .leaf)) 6 [3169] (.node (.node .leaf 8 [7007, 6495, 6239, 5279] .leaf) 10 [607] .leaf)) 11 [1375] (.node (.node (.node .leaf 14 [5729] .leaf) 17 [5985] .leaf) 24 [5217] (.node (.node .leaf 26 [5215] .leaf) 27 [5217] .leaf))),
    (.node (.node (.node (.node .leaf 2 [4705] .leaf) 3 [4449] (.node .leaf 5 [3935] .leaf)) 6 [3679] (.node (.node .leaf 9 [7007, 6751, 6495, 5535] .leaf) 10 [97] .leaf)) 11 [1119] (.node (.node (.node .leaf 12 [5727] .leaf) 16 [5985] .leaf) 24 [5471] (.node (.node .leaf 26 [5473] .leaf) 27 [5473] .leaf))),
    (.node (.node (.node (.node .leaf 0 [5471] .leaf) 2 [5217] (.node .leaf 3 [4961] .leaf)) 7 [3935] (.node (.node .leaf 8 [3679] .leaf) 9 [3169] .leaf)) 10 [7007, 6751, 6495, 6239, 5791] (.node (.node (.node .leaf 11 [353] .leaf) 13 [5983] (.node .leaf 24 [5729] .leaf)) 25 [5727] (.node (.node .leaf 26 [5729] .leaf) 27 [5729] .leaf))),
    (.node (.node (.node (.node .leaf 1 [5727] .leaf) 4 [5473] .leaf) 5 [5217] (.node (.node .leaf 6 [4961] .leaf) 7 [4703] .leaf)) 8 [4447] (.node (.node (.node .leaf 9 [4191] .leaf) 10 [3425] .leaf) 11 [7007, 6751, 6494, 6239, 6047] (.node .leaf 25 [5985] .leaf)))]

/-- The codes of the structure constants of type $D_4$ have distinct keys. -/
theorem sorted : keysSorted D4.data.codes = true := by decide +kernel

/-- The tables agree with the structure constants. -/
theorem ok : ∀ i < 24, ColTree.ok D4.data.dim (codesOf D4.data.codes i) i (tabs.getD i .leaf) = true := by
  decide +kernel

/-- The tables describe the root elements of type $D_4$. -/
theorem tablesFor : TablesFor D4.data tabs where
  sorted := sorted
  dim_le := by decide
  len_le := by decide +kernel
  ok := by
    have hlen : tabs.length = 24 := by decide +kernel
    rw [hlen]
    exact ok

/-- The check of `x_a(s t) x_b(e) x_a(-s t) x_b(-e) = x_g(t)` for an entry `(g, a, b, s, e)`. -/
def checkComm (x : ℕ × ℕ × ℕ × ℤ × ℤ) : Bool :=
  checkEqT D4.data.dim tabs 0
    [(x.2.1, x.2.2.2.1, 1, 0), (x.2.2.1, x.2.2.2.2, 0, 0), (x.2.1, -x.2.2.2.1, 1, 0),
      (x.2.2.1, -x.2.2.2.2, 0, 0)] [(x.1, 1, 1, 0)]

/-- The check of `x_g(t) x_g(-t) = 1`. -/
def checkInv (g : ℕ) : Bool :=
  checkEqT D4.data.dim tabs 0 [(g, 1, 1, 0), (g, -1, 1, 0)] []

theorem inv_of (K : Type*) [Field K] {g : ℕ} (h : checkInv g = true) :
    HasInverses D4.data K g := by
  intro t
  have := rootProdM_eq tablesFor h K (by simp) t t
  simpa [rootProdM, monoEval] using this

theorem comm_of (K : Type*) [Field K] {x : ℕ × ℕ × ℕ × ℤ × ℤ} (h : checkComm x = true) (t : K) :
    D4.data.rootElement K x.2.1 (x.2.2.2.1 * t) * D4.data.rootElement K x.2.2.1 x.2.2.2.2 *
      D4.data.rootElement K x.2.1 (-(x.2.2.2.1 * t)) *
        D4.data.rootElement K x.2.2.1 (-x.2.2.2.2) = D4.data.rootElement K x.1 t := by
  have := rootProdM_eq tablesFor h K (by simp) t t
  simpa [rootProdM, monoEval, mul_assoc] using this

end Catalogue.Properties.ChevalleyGroupsD4Tables
