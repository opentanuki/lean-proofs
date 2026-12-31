import Catalogue.CliffordAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.StructuredMatMul

/-! The coordinates of the blades of `Cl_{1,1}` are a signed permutation of those of the split quaternions,
and the product is carried along. A bilinear algorithm with 7 products for the split quaternions therefore
gives one for `Cl_{1,1}`, whose integer decomposition the sparse checker verifies against the
structure constants of `Cl_{1,1}`. -/

namespace CliffordAlgebras.R013500
open OpenTanuki Catalogue SparseDecomposition

/-- The structure constants of `Cl_{p,q}` over a commutative ring are the casts of the integer
ones. -/
theorem tensor_cast (p q : ℕ) (R : Type) [CommRing R] :
    CliffordAlgebras.tensor p q R =
      fun a b c => ((CliffordAlgebras.tensor p q ℤ a b c : ℤ) : R) := by
  funext a b c
  simp only [CliffordAlgebras.tensor, CliffordAlgebras.sign]
  split_ifs <;> simp

/-- 7 terms of a decomposition of twice the structure tensor `Cl_{1,1}` over the integers. -/
def terms : List (Term 4 4 4 ℤ) := [
  ⟨[(0, 2), (2, -1), (3, 1)], [(0, 2), (2, 1), (3, -1)], [(0, 2)]⟩,
  ⟨[(0, 1), (3, 1)], [(0, 1), (1, -1), (2, 1), (3, -1)], [(0, -2), (1, -2)]⟩,
  ⟨[(0, 1), (1, -1)], [(0, 1), (1, 1), (2, 1), (3, -1)], [(0, -1), (1, 1), (2, 1), (3, -1)]⟩,
  ⟨[(0, 1), (1, 1), (2, -1), (3, 1)], [(0, 1), (3, -1)], [(0, -2), (1, 2)]⟩,
  ⟨[(0, 1), (1, -1), (2, -1), (3, 1)], [(0, 1), (1, 1)], [(0, -1), (1, -1), (2, -1), (3, 1)]⟩,
  ⟨[(2, 1), (3, 1)], [(0, 1), (1, -1)], [(0, 1), (1, 1), (2, 1), (3, 1)]⟩,
  ⟨[(0, 1), (1, 1)], [(2, 1), (3, 1)], [(0, -1), (1, 1), (2, 1), (3, 1)]⟩]

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    2 * CliffordAlgebras.tensor 1 1 ℤ i j o) = true := by
  decide +kernel

theorem main (R : Type) [CommRing R] [StrongRankCondition R] [Invertible (2 : R)] :
    OpenTanuki.bilinearRank (Catalogue.cliffordProduct 1 1 R) ≤ 7 := by
  change algebraRank R (StructAlg R (CliffordAlgebras.tensor 1 1 R)) ≤ 7
  rw [OpenTanuki.Phase1.algebraRank_structAlg, tensor_cast]
  exact StructuredMatMul.tensorRank_le_of_check _ 2 terms checked R (by exact_mod_cast isUnit_of_invertible (2 : R))

end CliffordAlgebras.R013500