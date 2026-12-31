import Catalogue.CliffordAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.StructuredMatMul

/-! The coordinates of the blades of `Cl_{3,0}` are a signed permutation of those of the biquaternions,
and the product is carried along. A bilinear algorithm with 21 products for the biquaternions therefore
gives one for `Cl_{3,0}`, whose integer decomposition the sparse checker verifies against the
structure constants of `Cl_{3,0}`. -/

namespace CliffordAlgebras.R013518
open OpenTanuki Catalogue SparseDecomposition

/-- The structure constants of `Cl_{p,q}` over a commutative ring are the casts of the integer
ones. -/
theorem tensor_cast (p q : ℕ) (R : Type) [CommRing R] :
    CliffordAlgebras.tensor p q R =
      fun a b c => ((CliffordAlgebras.tensor p q ℤ a b c : ℤ) : R) := by
  funext a b c
  simp only [CliffordAlgebras.tensor, CliffordAlgebras.sign]
  split_ifs <;> simp

/-- 21 terms of a decomposition of twice the structure tensor `Cl_{3,0}` over the integers. -/
def terms : List (Term 8 8 8 ℤ) := [
  ⟨[(0, 1)], [(0, 1)], [(0, 8), (7, -8)]⟩,
  ⟨[(7, 1)], [(7, 1)], [(0, -8), (7, -8)]⟩,
  ⟨[(0, 1), (7, 1)], [(0, 1), (7, 1)], [(7, 8)]⟩,
  ⟨[(0, 1), (1, 1), (4, -1), (5, -1)], [(0, 1), (1, -1)], [(0, -1), (1, -1), (2, 1), (3, 1), (4, -1), (5, -1), (6, 1), (7, 1)]⟩,
  ⟨[(2, -1), (3, -1), (6, 1), (7, 1)], [(6, -1), (7, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, -1), (3, -1), (4, -1), (5, -1), (6, 1), (7, 1)], [(0, 1), (1, -1), (6, -1), (7, 1)], [(2, -1), (3, -1), (6, -1), (7, -1)]⟩,
  ⟨[(0, 1), (1, -1)], [(0, -1), (1, -1), (4, -1), (5, 1)], [(0, 1), (1, 1), (2, -1), (3, 1), (4, -1), (5, 1), (6, -1), (7, -1)]⟩,
  ⟨[(6, -1), (7, 1)], [(2, 1), (3, -1), (6, -1), (7, -1)], [(0, -1), (1, -1), (2, -1), (3, 1), (4, 1), (5, -1), (6, -1), (7, -1)]⟩,
  ⟨[(0, 1), (1, -1), (6, -1), (7, 1)], [(0, -1), (1, -1), (2, 1), (3, -1), (4, -1), (5, 1), (6, -1), (7, -1)], [(2, 1), (3, -1), (6, 1), (7, 1)]⟩,
  ⟨[(0, 1), (1, 1)], [(0, -1), (1, 1), (4, -1), (5, -1)], [(0, 1), (1, -1), (2, 1), (3, 1), (4, -1), (5, -1), (6, 1), (7, -1)]⟩,
  ⟨[(6, 1), (7, 1)], [(2, -1), (3, -1), (6, 1), (7, -1)], [(0, -1), (1, 1), (2, 1), (3, 1), (4, 1), (5, 1), (6, 1), (7, -1)]⟩,
  ⟨[(0, 1), (1, 1), (6, 1), (7, 1)], [(0, -1), (1, 1), (2, -1), (3, -1), (4, -1), (5, -1), (6, 1), (7, -1)], [(2, -1), (3, -1), (6, -1), (7, 1)]⟩,
  ⟨[(0, 1), (1, -1), (4, -1), (5, 1)], [(0, 1), (1, 1)], [(0, -1), (1, 1), (2, -1), (3, 1), (4, -1), (5, 1), (6, -1), (7, 1)]⟩,
  ⟨[(2, 1), (3, -1), (6, -1), (7, 1)], [(6, 1), (7, 1)], [(0, 1), (1, -1), (2, -1), (3, 1), (4, 1), (5, -1), (6, -1), (7, 1)]⟩,
  ⟨[(0, 1), (1, -1), (2, 1), (3, -1), (4, -1), (5, 1), (6, -1), (7, 1)], [(0, 1), (1, 1), (6, 1), (7, 1)], [(2, 1), (3, -1), (6, 1), (7, -1)]⟩,
  ⟨[(0, -1), (1, 1), (4, -1), (5, -1)], [(0, 1), (1, -1), (4, -1), (5, 1)], [(0, 1), (1, 1), (6, -1), (7, -1)]⟩,
  ⟨[(2, -1), (3, -1), (6, 1), (7, -1)], [(2, 1), (3, -1), (6, -1), (7, 1)], [(0, -1), (1, -1), (6, -1), (7, -1)]⟩,
  ⟨[(0, -1), (1, 1), (2, -1), (3, -1), (4, -1), (5, -1), (6, 1), (7, -1)], [(0, 1), (1, -1), (2, 1), (3, -1), (4, -1), (5, 1), (6, -1), (7, 1)], [(6, 1), (7, 1)]⟩,
  ⟨[(0, -1), (1, -1), (4, -1), (5, 1)], [(0, 1), (1, 1), (4, -1), (5, -1)], [(0, 1), (1, -1), (6, 1), (7, -1)]⟩,
  ⟨[(2, 1), (3, -1), (6, -1), (7, -1)], [(2, -1), (3, -1), (6, 1), (7, 1)], [(0, -1), (1, 1), (6, 1), (7, -1)]⟩,
  ⟨[(0, -1), (1, -1), (2, 1), (3, -1), (4, -1), (5, 1), (6, -1), (7, -1)], [(0, 1), (1, 1), (2, -1), (3, -1), (4, -1), (5, -1), (6, 1), (7, 1)], [(6, -1), (7, 1)]⟩]

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    2 * CliffordAlgebras.tensor 3 0 ℤ i j o) = true := by
  decide +kernel

theorem main (R : Type) [CommRing R] [StrongRankCondition R] [Invertible (2 : R)] :
    OpenTanuki.bilinearRank (Catalogue.cliffordProduct 3 0 R) ≤ 21 := by
  change algebraRank R (StructAlg R (CliffordAlgebras.tensor 3 0 R)) ≤ 21
  rw [OpenTanuki.Phase1.algebraRank_structAlg, tensor_cast]
  exact StructuredMatMul.tensorRank_le_of_check _ 2 terms checked R (by exact_mod_cast isUnit_of_invertible (2 : R))

end CliffordAlgebras.R013518