import Catalogue.Properties.Support.ChevalleyCommutators
import Catalogue.Data.SimpleGroupsDataB2

/-! The tables of the root elements `x_α(s)` of the Chevalley basis of type $B_2$, and their
inverses `x_α(t)^{-1} = x_α(-t)`. -/

namespace Catalogue.Properties.ChevalleyGroupsB2Tables

open Catalogue.Properties.ChevalleyRootElements Catalogue.Properties.ChevalleyCommutators
  Catalogue.SimpleGroupsData

/-- The tables of the root elements `x_0(s), …, x_{7}(s)` of type $B_2$. -/
def tabs : List ColTree :=
  [(.node (.node (.node .leaf 1 [609] .leaf) 4 [2145, 159] .leaf) 6 [1375] (.node (.node .leaf 8 [94] .leaf) 9 [98] .leaf)),
    (.node (.node (.node .leaf 0 [607, 929] .leaf) 2 [862] (.node .leaf 5 [2401, 415] .leaf)) 6 [1122] (.node (.node .leaf 7 [1633, 1185] .leaf) 8 [353] (.node .leaf 9 [350] .leaf))),
    (.node (.node (.node .leaf 1 [866] .leaf) 4 [351, 927] (.node .leaf 5 [98] .leaf)) 6 [2401, 2146, 671] (.node (.node .leaf 7 [1375, 159] .leaf) 8 [607] .leaf)),
    (.node (.node (.node .leaf 5 [609] .leaf) 6 [351] .leaf) 7 [2401, 2145, 927] (.node .leaf 9 [862] .leaf)),
    (.node (.node (.node .leaf 0 [2143, 1183] .leaf) 2 [353] .leaf) 5 [1631] (.node (.node .leaf 8 [1122] .leaf) 9 [1118] .leaf)),
    (.node (.node (.node .leaf 1 [2399, 1439] .leaf) 2 [94] (.node .leaf 3 [607, 161] .leaf)) 4 [1633, 1953] (.node (.node .leaf 6 [1890] .leaf) 8 [1375] (.node .leaf 9 [1378] .leaf))),
    (.node (.node (.node .leaf 0 [1377, 1951] .leaf) 1 [1118] (.node .leaf 2 [2399, 2142, 1695] .leaf)) 3 [353, 1183] (.node (.node .leaf 5 [1886] .leaf) 8 [1633] .leaf)),
    (.node (.node (.node .leaf 1 [1631] .leaf) 2 [1377] .leaf) 3 [2399, 2143, 1951] (.node .leaf 9 [1890] .leaf))]

/-- The codes of the structure constants of type $B_2$ have distinct keys. -/
theorem sorted : keysSorted B2.data.codes = true := by decide +kernel

/-- The tables agree with the structure constants. -/
theorem ok : ∀ i < 8, ColTree.ok B2.data.dim (codesOf B2.data.codes i) i (tabs.getD i .leaf) = true := by
  decide +kernel

/-- The tables describe the root elements of type $B_2$. -/
theorem tablesFor : TablesFor B2.data tabs where
  sorted := sorted
  dim_le := by decide
  len_le := by decide +kernel
  ok := by
    have hlen : tabs.length = 8 := by decide +kernel
    rw [hlen]
    exact ok

/-- Every root element satisfies `x_g(t) x_g(-t) = 1`. -/
theorem inv : ∀ g < 8, checkEqT B2.data.dim tabs 0 [(g, 1, 1, 0), (g, -1, 1, 0)] [] = true := by
  decide +kernel

/-- Let `K` be a field. Then every root element of `B_2(K)` has the inverse `x_i(t)^{-1} = x_i(-t)`. -/
theorem hasInverses (K : Type*) [Field K] : ∀ i < 2 * B2.data.npos, HasInverses B2.data K i := by
  intro i hi t
  have := rootProdM_eq tablesFor (inv i hi) K (by simp) t t
  simpa [rootProdM, monoEval] using this

end Catalogue.Properties.ChevalleyGroupsB2Tables
