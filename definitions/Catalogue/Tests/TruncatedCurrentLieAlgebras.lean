import Catalogue.TruncatedCurrentLieAlgebras

/-! Checks of the truncated current Lie algebra definitions against the records O000203 and
M000453. The expected values come from the independent program of the checks of O000202, which
computes the structure constants of `𝔤 ⊗ F[t]/(t^ℓ)` from those of `𝔤` by
`[b_i ⊗ t^j, b_k ⊗ t^m] = [b_i, b_k] ⊗ t^{j+m}` (zero when `j + m ≥ ℓ`) in the basis ordered first by
`j` and then by `i`: the full tables of `A_1` for `ℓ = 2` (the Takiff algebra of `sl_2`) and
`ℓ = 3`, sample brackets of `G_2` for `ℓ = 2`, and the bracket of two elements of
`𝔤_{A_1}(ℚ) ⊗ ℚ[t]/(t^2)`. The case `ℓ = 1` is `𝔤` itself by
`TruncatedCurrentLieAlgebras.tensor_one`. -/

namespace Catalogue.Tests.TruncatedCurrentLieAlgebras

open Catalogue Catalogue.SplitSimpleLieAlgebras

/-- The coefficient at `c` of a formal combination given as a list of `(index, coefficient)`. -/
def entry (tbl : List (List (List (ℕ × ℤ)))) (a b c : ℕ) : ℤ :=
  SplitSimpleLie.coeff (SplitSimpleLie.tableEntry tbl a b) c

/-- The brackets of the basis elements of `𝔤_{A_1} ⊗ F[t]/(t^2)` computed outside Lean. -/
def tableA1ell2 : List (List (List (ℕ × ℤ))) :=
  [[[], [(1, 2)], [(2, -2)], [], [(4, 2)], [(5, -2)]],
    [[(1, -2)], [], [(0, 1)], [(4, -2)], [], [(3, 1)]],
    [[(2, 2)], [(0, -1)], [], [(5, 2)], [(3, -1)], []],
    [[], [(4, 2)], [(5, -2)], [], [], []],
    [[(4, -2)], [], [(3, 1)], [], [], []],
    [[(5, 2)], [(3, -1)], [], [], [], []]]

example : ∀ a b c : Fin (2 * dim (.A 1)),
    TruncatedCurrentLieAlgebras.tensor (.A 1) 2 ℤ a b c = entry tableA1ell2 a b c := by
  decide +kernel

/-- The brackets of the basis elements of `𝔤_{A_1} ⊗ F[t]/(t^3)` computed outside Lean. -/
def tableA1ell3 : List (List (List (ℕ × ℤ))) :=
  [[[], [(1, 2)], [(2, -2)], [], [(4, 2)], [(5, -2)], [], [(7, 2)], [(8, -2)]],
    [[(1, -2)], [], [(0, 1)], [(4, -2)], [], [(3, 1)], [(7, -2)], [], [(6, 1)]],
    [[(2, 2)], [(0, -1)], [], [(5, 2)], [(3, -1)], [], [(8, 2)], [(6, -1)], []],
    [[], [(4, 2)], [(5, -2)], [], [(7, 2)], [(8, -2)], [], [], []],
    [[(4, -2)], [], [(3, 1)], [(7, -2)], [], [(6, 1)], [], [], []],
    [[(5, 2)], [(3, -1)], [], [(8, 2)], [(6, -1)], [], [], [], []],
    [[], [(7, 2)], [(8, -2)], [], [], [], [], [], []],
    [[(7, -2)], [], [(6, 1)], [], [], [], [], [], []],
    [[(8, 2)], [(6, -1)], [], [], [], [], [], [], []]]

example : ∀ a b c : Fin (3 * dim (.A 1)),
    TruncatedCurrentLieAlgebras.tensor (.A 1) 3 ℤ a b c = entry tableA1ell3 a b c := by
  decide +kernel

/-- `[b_{3} ⊗ t^0, b_{4} ⊗ t^1]` in `𝔤_{G_2} ⊗ F[t]/(t^2)`. -/
example : ∀ c : Fin (2 * dim .G2), TruncatedCurrentLieAlgebras.tensor .G2 2 ℤ ⟨2, by decide⟩ ⟨17, by decide⟩ c =
    SplitSimpleLie.coeff [(18, 1)] c := by
  decide +kernel

/-- `[b_{3} ⊗ t^1, b_{4} ⊗ t^1]` in `𝔤_{G_2} ⊗ F[t]/(t^2)`. -/
example : ∀ c : Fin (2 * dim .G2), TruncatedCurrentLieAlgebras.tensor .G2 2 ℤ ⟨16, by decide⟩ ⟨17, by decide⟩ c =
    SplitSimpleLie.coeff [] c := by
  decide +kernel

/-- `[b_{3} ⊗ t^1, b_{4} ⊗ t^0]` in `𝔤_{G_2} ⊗ F[t]/(t^2)`. -/
example : ∀ c : Fin (2 * dim .G2), TruncatedCurrentLieAlgebras.tensor .G2 2 ℤ ⟨16, by decide⟩ ⟨3, by decide⟩ c =
    SplitSimpleLie.coeff [(18, 1)] c := by
  decide +kernel

/-- `[b_{1} ⊗ t^1, b_{8} ⊗ t^0]` in `𝔤_{G_2} ⊗ F[t]/(t^2)`. -/
example : ∀ c : Fin (2 * dim .G2), TruncatedCurrentLieAlgebras.tensor .G2 2 ℤ ⟨14, by decide⟩ ⟨7, by decide⟩ c =
    SplitSimpleLie.coeff [] c := by
  decide +kernel

/-- `[b_{1} ⊗ t^0, b_{8} ⊗ t^1]` in `𝔤_{G_2} ⊗ F[t]/(t^2)`. -/
example : ∀ c : Fin (2 * dim .G2), TruncatedCurrentLieAlgebras.tensor .G2 2 ℤ ⟨0, by decide⟩ ⟨21, by decide⟩ c =
    SplitSimpleLie.coeff [] c := by
  decide +kernel

/-- `[b_{9} ⊗ t^1, b_{5} ⊗ t^1]` in `𝔤_{G_2} ⊗ F[t]/(t^2)`. -/
example : ∀ c : Fin (2 * dim .G2), TruncatedCurrentLieAlgebras.tensor .G2 2 ℤ ⟨22, by decide⟩ ⟨18, by decide⟩ c =
    SplitSimpleLie.coeff [] c := by
  decide +kernel

/-- `[b_{9} ⊗ t^0, b_{3} ⊗ t^1]` in `𝔤_{G_2} ⊗ F[t]/(t^2)`. -/
example : ∀ c : Fin (2 * dim .G2), TruncatedCurrentLieAlgebras.tensor .G2 2 ℤ ⟨8, by decide⟩ ⟨16, by decide⟩ c =
    SplitSimpleLie.coeff [(14, -1)] c := by
  decide +kernel

/-- A sample element of `𝔤_{A_1}(ℚ) ⊗ ℚ[t]/(t^2)`. -/
abbrev x : TruncatedCurrentLieAlgebras (.A 1) 2 ℚ :=
  StructAlg.equivFun.symm fun k => (([1, 2, -1, 3, 0, 2] : List ℤ).getD k 0 : ℚ)

/-- A sample element of `𝔤_{A_1}(ℚ) ⊗ ℚ[t]/(t^2)`. -/
abbrev y : TruncatedCurrentLieAlgebras (.A 1) 2 ℚ :=
  StructAlg.equivFun.symm fun k => (([2, -1, 1, 1, -2, 1] : List ℤ).getD k 0 : ℚ)

example : (StructAlg.equivFun (truncatedCurrentLieBracket (.A 1) 2 ℚ x y) :
    Fin (2 * dim (.A 1)) → ℚ) = fun k : Fin (2 * dim (.A 1)) => (([1, -10, -6, 2, -14, -2] : List ℤ).getD k 0 : ℚ) := by
  decide +kernel

/-- The bracket map is the Lie bracket of the instance of `A_1`. -/
example (x y : TruncatedCurrentLieAlgebras (.A 1) 2 ℚ) :
    truncatedCurrentLieBracket (.A 1) 2 ℚ x y = ⁅x, y⁆ :=
  rfl

end Catalogue.Tests.TruncatedCurrentLieAlgebras
