import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.OneParametricFiliformLeibnizAlgebras

/-! Over every field and for every `θ`, multiplication in the filiform Leibniz algebra `F_n(θ)` has
tensor rank at least `n - 2`. The products `e_i e_1 = e_(i+1)` for `2 ≤ i ≤ n - 1` make the left
multiplications by `e_2, …, e_(n-1)` linearly independent: the first flattening has a diagonal
submatrix with entries `1`. -/

namespace OneParametricFiliformLeibnizAlgebras.R007089

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F` and for every `θ ∈ F`, multiplication in `F_n(θ)` has tensor rank at least
`n - 2`: the products `e_i e_1 = e_(i+1)` make the left multiplications by `e_2, …, e_(n-1)`
linearly independent. -/
theorem main (n : ℕ) (F : Type*) [Field F] (θ : F) :
    n - 2 ≤ bilinearRank (filiformLeibnizMultiplication n F θ) := by
  have h := le_tensorRank_of_triangular_first (OneParametricFiliformLeibnizAlgebras.tensor n θ)
    (fun a : Fin (n - 2) => (⟨a + 1, by have := a.isLt; omega⟩ : Fin n))
    (fun a => ((⟨0, by have := a.isLt; omega⟩ : Fin n),
      (⟨a + 2, by have := a.isLt; omega⟩ : Fin n)))
    (fun a b hab => by
      have ha := a.isLt
      have hab' : (b : ℕ) < a := hab
      simp only [OneParametricFiliformLeibnizAlgebras.tensor, true_and]
      split_ifs <;> first | omega | simp)
    (fun a => by
      have ha := a.isLt
      simp only [OneParametricFiliformLeibnizAlgebras.tensor, true_and, and_true]
      split_ifs <;> first | omega | simp)
  exact h.trans_eq (algebraRank_structAlg (OneParametricFiliformLeibnizAlgebras.tensor n θ)).symm

end OneParametricFiliformLeibnizAlgebras.R007089
