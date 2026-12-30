import Catalogue.ProductsOfMatrixAlgebras
import OpenTanuki.Algebra.AlderStrassen
import OpenTanuki.Algebra.Wedderburn
import OpenTanuki.Standard.Strassen
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in `ℂ^a × M_2(ℂ)^b` has tensor rank `a + 7b`. The
Alder-Strassen bound for a product of simple algebras adds `2 · 1 - 1 = 1` for each scalar factor
and `2 · 4 - 1 = 7` for each factor `M_2`, and the rank of a product is at most the sum of the
ranks of its factors, which are `1` and `7` by Strassen's algorithm. -/

namespace ProductsOfMatrixAlgebras.R003736
open OpenTanuki Catalogue Module

/-- Every factor of `ℂ^a × M_2(ℂ)^b` has a positive size. -/
theorem sizes_pos (a b : ℕ) (l : Fin (a + b)) : 0 < scalarAndTwoByTwoSizes a b l := by
  unfold scalarAndTwoByTwoSizes
  split <;> omega

/-- The sizes of the factors are `1` and `2`. -/
theorem sizes_cases (a b : ℕ) (l : Fin (a + b)) :
    scalarAndTwoByTwoSizes a b l = 1 ∨ scalarAndTwoByTwoSizes a b l = 2 := by
  unfold scalarAndTwoByTwoSizes
  split <;> simp

/-- The algebra `M_k(ℂ)` has dimension `k²`. -/
theorem finrank_factor (k : ℕ) : finrank ℂ (Matrix (Fin k) (Fin k) ℂ) = k * k := by
  simp [Module.finrank_matrix]

/-- The algebras `M_1(ℂ)` and `M_2(ℂ)` have multiplication rank at most `1` and `7`. -/
theorem algebraRank_factor_le (k : ℕ) (hk : k = 1 ∨ k = 2) :
    algebraRank ℂ (Matrix (Fin k) (Fin k) ℂ) ≤ 6 * k - 5 := by
  rw [algebraRank_matrix_eq]
  rcases hk with rfl | rfl
  · simpa using tensorRank_matMul_two_pow_le (R := ℂ) 0
  · exact tensorRank_matMul_two_le

theorem main (a b : ℕ) :
    OpenTanuki.bilinearRank (Catalogue.multiplicationInProductsOfScalarAnd2x2MatrixAlgebras a b ℂ) = (a + 7 * b) := by
  have hpos : ∀ l, NeZero (scalarAndTwoByTwoSizes a b l) := fun l => ⟨(sizes_pos a b l).ne'⟩
  have hlt : ∀ i : Fin b, ¬ (a + (i : ℕ) < a) := fun i => by omega
  apply le_antisymm
  · have h := algebraRank_pi_le (R := ℂ)
      (fun l : Fin (a + b) => Matrix (Fin (scalarAndTwoByTwoSizes a b l))
        (Fin (scalarAndTwoByTwoSizes a b l)) ℂ)
    refine h.trans ((Finset.sum_le_sum fun l _ =>
      algebraRank_factor_le _ (sizes_cases a b l)).trans ?_)
    rw [Fin.sum_univ_add]
    simp [scalarAndTwoByTwoSizes, hlt]
    omega
  · have h := sum_simple_algebraRank_le ℂ
      (fun l : Fin (a + b) => Matrix (Fin (scalarAndTwoByTwoSizes a b l))
        (Fin (scalarAndTwoByTwoSizes a b l)) ℂ)
    simp only [finrank_factor] at h
    refine le_trans (le_of_eq ?_) h
    rw [Fin.sum_univ_add]
    simp [scalarAndTwoByTwoSizes, hlt]
    omega

end ProductsOfMatrixAlgebras.R003736