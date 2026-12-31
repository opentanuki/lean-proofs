import Catalogue.ProductsOfMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Algebra.AlderStrassen
import OpenTanuki.Algebra.Wedderburn
import OpenTanuki.Algebra.QuadraticAlderStrassen
import OpenTanuki.Standard.Strassen
import Mathlib.RingTheory.SimpleRing.Matrix
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, a quadratic algorithm for multiplication in `ℂ^a × M_2(ℂ)^b` needs
`a + 7b` products. The Alder–Strassen bound for products of simple algebras adds `2 · 1 - 1 = 1`
for each scalar factor and `2 · 4 - 1 = 7` for each factor `M_2`; the tensor rank is at most
`a + 7b` by Strassen's algorithm in each factor, and a decomposition is a quadratic algorithm. -/

namespace ProductsOfMatrixAlgebras.R003739
open OpenTanuki Catalogue Module

/-- Every factor has a positive size. -/
theorem sizes_pos (a b : ℕ) (l : Fin (a + b)) : 0 < scalarAndTwoByTwoSizes a b l := by
  unfold scalarAndTwoByTwoSizes
  split <;> omega

/-- The sizes of the factors are `1` and `2`. -/
theorem sizes_cases (a b : ℕ) (l : Fin (a + b)) :
    scalarAndTwoByTwoSizes a b l = 1 ∨ scalarAndTwoByTwoSizes a b l = 2 := by
  unfold scalarAndTwoByTwoSizes
  split <;> simp

/-- The algebras `M_1(ℂ)` and `M_2(ℂ)` have multiplication rank at most `1` and `7`. -/
theorem algebraRank_factor_le (k : ℕ) (hk : k = 1 ∨ k = 2) :
    algebraRank ℂ (Matrix (Fin k) (Fin k) ℂ) ≤ 6 * k - 5 := by
  rw [algebraRank_matrix_eq]
  rcases hk with rfl | rfl
  · simpa using tensorRank_matMul_two_pow_le (R := ℂ) 0
  · exact tensorRank_matMul_two_le

/-- The tensor rank of multiplication in `ℂ^a × M_2(ℂ)^b` is at most `a + 7b`. -/
theorem rank_le (a b : ℕ) :
    OpenTanuki.bilinearRank (Catalogue.multiplicationInProductsOfScalarAnd2x2MatrixAlgebras a b ℂ) ≤
      a + 7 * b := by
  have hpos : ∀ l, NeZero (scalarAndTwoByTwoSizes a b l) := fun l => ⟨(sizes_pos a b l).ne'⟩
  have hlt : ∀ i : Fin b, ¬ (a + (i : ℕ) < a) := fun i => by omega
  have h := algebraRank_pi_le (R := ℂ)
    (fun l : Fin (a + b) => Matrix (Fin (scalarAndTwoByTwoSizes a b l))
      (Fin (scalarAndTwoByTwoSizes a b l)) ℂ)
  refine h.trans ((Finset.sum_le_sum fun l _ =>
    algebraRank_factor_le _ (sizes_cases a b l)).trans ?_)
  rw [Fin.sum_univ_add]
  simp [scalarAndTwoByTwoSizes, hlt]
  omega

/-- The Alder–Strassen bound for quadratic algorithms in `ℂ^a × M_2(ℂ)^b`. -/
theorem lower (a b : ℕ) : a + 7 * b ≤ OpenTanuki.StraightLine.quadraticComplexity
    (OpenTanuki.bilinearPolynomials
      (Catalogue.multiplicationInProductsOfScalarAnd2x2MatrixAlgebras a b ℂ)) := by
  have hne (l : Fin (a + b)) : NeZero (scalarAndTwoByTwoSizes a b l) := ⟨by
    unfold scalarAndTwoByTwoSizes; split_ifs <;> norm_num⟩
  have h := sum_simple_le_quadraticComplexity ℂ (fun l : Fin (a + b) =>
    Matrix (Fin (scalarAndTwoByTwoSizes a b l)) (Fin (scalarAndTwoByTwoSizes a b l)) ℂ)
  have hs : (∑ l : Fin (a + b), (2 * finrank ℂ (Matrix (Fin (scalarAndTwoByTwoSizes a b l))
      (Fin (scalarAndTwoByTwoSizes a b l)) ℂ) - 1)) = a + 7 * b := by
    simp only [Module.finrank_matrix, Module.finrank_self, Fintype.card_fin, mul_one]
    rw [Fin.sum_univ_add]
    simp [scalarAndTwoByTwoSizes]
    ring
  rw [hs] at h
  exact h

theorem main (a b : ℕ) :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.multiplicationInProductsOfScalarAnd2x2MatrixAlgebras a b ℂ)) = (a + 7 * b) := by
  apply le_antisymm
  · exact (quadraticComplexity_bilinearPolynomials_le_bilinearRank _).trans (rank_le a b)
  · exact lower a b

end ProductsOfMatrixAlgebras.R003739