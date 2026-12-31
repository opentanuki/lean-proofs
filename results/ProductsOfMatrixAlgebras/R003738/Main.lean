import Catalogue.ProductsOfMatrixAlgebras
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Algebra.Product
import OpenTanuki.Algebra.Wedderburn
import OpenTanuki.Standard.Strassen
import Mathlib.Basic.Complex.Basic

/-! Multiplication in `ℂ^a × M_2(ℂ)^b` has border rank at most `a + 7b`. Border rank is at most
tensor rank, the tensor rank of a finite product of algebras is at most the sum of the ranks of the
factors, a scalar factor has rank `1`, and a factor `M_2(ℂ)` has rank at most `7` by Strassen's
algorithm. -/

namespace ProductsOfMatrixAlgebras.R003738
open OpenTanuki Catalogue

theorem main (a b : ℕ) :
    OpenTanuki.bilinearBorderRank (Catalogue.multiplicationInProductsOfScalarAnd2x2MatrixAlgebras a b ℂ) ≤ (a + 7 * b) := by
  refine (bilinearBorderRank_le_bilinearRank _).trans ?_
  change algebraRank ℂ (ProductsOfMatrixAlgebras (a + b) (scalarAndTwoByTwoSizes a b) ℂ) ≤ _
  refine (algebraRank_pi_le (R := ℂ) (fun l => Matrix (Fin (scalarAndTwoByTwoSizes a b l))
    (Fin (scalarAndTwoByTwoSizes a b l)) ℂ)).trans ?_
  simp only [algebraRank_matrix_eq]
  have h11 : tensorRank (Tensor.matMul 1 1 1 : Tensor _ _ _ ℂ) ≤ 1 :=
    tensorRank_le
      { a := fun _ _ => 1
        b := fun _ _ => 1
        c := fun _ _ => 1
        coefficients := by
          intro i j o
          fin_cases i; fin_cases j; fin_cases o
          simp [Tensor.matMul, Subsingleton.elim (finProdFinEquiv.symm (0 : Fin (1 * 1))).1 0,
            Subsingleton.elim (finProdFinEquiv.symm (0 : Fin (1 * 1))).2 0] }
  have key : ∀ l : Fin (a + b), tensorRank (Tensor.matMul (scalarAndTwoByTwoSizes a b l)
      (scalarAndTwoByTwoSizes a b l) (scalarAndTwoByTwoSizes a b l) : Tensor _ _ _ ℂ) ≤
      if (l : ℕ) < a then 1 else 7 := by
    intro l
    generalize hs : scalarAndTwoByTwoSizes a b l = s
    by_cases hl : (l : ℕ) < a
    · have e : s = 1 := by rw [← hs]; simp [scalarAndTwoByTwoSizes, hl]
      subst e
      simpa [hl] using h11
    · have e : s = 2 := by rw [← hs]; simp [scalarAndTwoByTwoSizes, hl]
      subst e
      simpa [hl] using tensorRank_matMul_two_le
  refine (Finset.sum_le_sum fun l _ => key l).trans ?_
  rw [Fin.sum_univ_add]
  simp only [Fin.val_castAdd, Fin.is_lt, ↓reduceIte, Fin.val_natAdd, add_lt_iff_neg_left,
    not_lt_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  omega

end ProductsOfMatrixAlgebras.R003738