import Catalogue.Maps.SparseMatrixVectorProduct
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Catalogue.SelectionFlattening

/-! The product of a matrix supported on `N` distinct positions and a vector has tensor rank `N` over every field. One product per position gives the upper bound. The entry at the position `(i, j)` is the coordinate `i` of the product with the basis vector `e_j`, and no other coordinate contributes to it, so the first flattening has an identity submatrix of size `N`; this bounds the border rank, and so the tensor rank, from below. -/

namespace MatrixAlgebras.R000162
open OpenTanuki Catalogue

theorem lower (R : Type) [Field R] (m n N : ℕ) (S : Fin N → Fin m × Fin n) (h_S : Function.Injective S) :
    N ≤ borderRank (sparseMatVecTensor (R := R) S) := by
  refine le_borderRank_of_selection_first _ (fun a => ((S a).2, (S a).1)) fun a a' => ?_
  simp only [sparseMatVecTensor, Prod.mk.eta]
  by_cases h : a = a'
  · subst h
    simp
  · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (h_S h'))),
      ite_eq_right_of_eq_false _ _ (eq_false h)]

theorem rank_le (R : Type) [Field R] (m n N : ℕ) (S : Fin N → Fin m × Fin n) :
    tensorRank (sparseMatVecTensor (R := R) S) ≤ N :=
  tensorRank_le
    { a := fun t a => if a = t then 1 else 0
      b := fun t j => if j = (S t).2 then 1 else 0
      c := fun t i => if i = (S t).1 then 1 else 0
      coefficients := fun a j i => by
        rw [Finset.sum_eq_single a]
        · simp only [↓reduceIte, one_mul, sparseMatVecTensor, Prod.ext_iff]
          split_ifs <;> simp_all
        · intro t _ ht
          rw [ite_eq_right_of_eq_false _ _ (eq_false (Ne.symm ht))]
          simp
        · simp }

theorem main (R : Type) [Field R] (m n N : ℕ) (S : Fin N → Fin m × Fin n) (h_S : Function.Injective S) :
    OpenTanuki.bilinearRank (Catalogue.sparseMatrixVectorProduct R m n N S) = (N) := by
  rw [show Catalogue.sparseMatrixVectorProduct R m n N S = tensorBilin (sparseMatVecTensor (R := R) S) from rfl,
    OpenTanuki.Phase1.bilinearRank_tensorBilin]
  exact le_antisymm (rank_le R m n N S) ((lower R m n N S h_S).trans (borderRank_le_tensorRank _))

end MatrixAlgebras.R000162