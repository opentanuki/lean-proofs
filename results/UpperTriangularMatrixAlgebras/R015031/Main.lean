import Catalogue.UpperTriangularMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.MoreInstances
import OpenTanuki.Bilinear.NaiveBounds

namespace UpperTriangularMatrixAlgebras.R015031
open OpenTanuki Catalogue

/-- The positions `(i, j)`, `i ≤ j`, of the upper triangular `3 × 3` matrices in row-major
order. -/
def pos : Fin (3 * (3 + 1) / 2) → Fin 3 × Fin 3 :=
  ![(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]

theorem pos_le : ∀ I : Fin (3 * (3 + 1) / 2), (pos I).1 ≤ (pos I).2 := by decide

theorem upperCoord_pos :
    ∀ I : Fin (3 * (3 + 1) / 2), upperCoord 3 (pos I).1 (pos I).2 (pos_le I) = I := by decide

/-- The pairs of basis elements `E_ij`, `E_kl` with `j = k`, whose product is not zero. -/
def support : Finset (Fin (3 * (3 + 1) / 2) × Fin (3 * (3 + 1) / 2)) :=
  Finset.univ.filter fun p => (pos p.1).2 = (pos p.2).1

theorem card_support : support.card = 10 := by decide

/-- The products `E_ij E_kl` with `j ≠ k` vanish, so the ten products `x_ij y_jk`, `i ≤ j ≤ k`,
compute the product of two upper triangular `3 × 3` matrices. -/
theorem main (R : Type) [CommRing R] [StrongRankCondition R] :
    OpenTanuki.bilinearRank (Catalogue.upperTriangularMatrixMultiplication 3 R) ≤ 10 := by
  have h := bilinearRank_le_card_support (UpperTriangularMatrixAlgebras.basis 3 R)
    (UpperTriangularMatrixAlgebras.basis 3 R) (f := upperTriangularMatrixMultiplication 3 R)
    support fun i j hij => by
      have hne : ¬(pos i).2 = (pos j).1 := by
        simpa [support] using hij
      change UpperTriangularMatrixAlgebras.basis 3 R i * UpperTriangularMatrixAlgebras.basis 3 R j = 0
      rw [← upperCoord_pos i, ← upperCoord_pos j, UpperTriangularMatrixAlgebras.basis_mul_basis]
      simp only [hne, dite_false]
  rwa [card_support] at h

end UpperTriangularMatrixAlgebras.R015031