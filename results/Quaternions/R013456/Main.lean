import Catalogue.Quaternions
import Catalogue.CayleyDicksonAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Catalogue.StructuredMatMul

/-! Over every commutative ring, eight products of a linear form in each factor compute the product
of two quaternions: the structure tensor of the quaternions in the basis `1, i, j, k` is the
integer Cayley-Dickson tensor after two doublings, and an integer decomposition with eight terms
reproduces it. -/

namespace Quaternions.R013456
open OpenTanuki Catalogue SparseDecomposition

/-- The Cayley-Dickson tensor over a commutative ring is the cast of the integer one. -/
theorem cd_cast (R : Type) [CommRing R] (n : ℕ) :
    Tensor.cayleyDickson R n = fun i j o => ((Tensor.cayleyDickson ℤ n i j o : ℤ) : R) := by
  funext i j o
  simp only [Tensor.cayleyDickson]
  split_ifs <;> simp

/-- Eight terms of a decomposition of the quaternion structure tensor over the integers. -/
def terms : List (Term 4 4 4 ℤ) := [
  ⟨[(3, 1)], [(0, 1), (1, -1), (2, 1), (3, 1)], [(0, -1), (3, 1)]⟩,
  ⟨[(2, 1)], [(0, 1), (1, 1), (2, -1), (3, 1)], [(1, 1), (2, 1)]⟩,
  ⟨[(1, 1), (3, 1)], [(1, 1)], [(0, -1), (1, -1), (2, 1), (3, 1)]⟩,
  ⟨[(1, 1), (2, 1)], [(1, 1), (3, 1)], [(2, -1), (3, -1)]⟩,
  ⟨[(0, 1), (3, 1)], [(0, 1), (2, 1)], [(0, 1), (1, -1)]⟩,
  ⟨[(0, 1), (2, 1)], [(2, 1)], [(0, -1), (1, 1), (2, 1), (3, -1)]⟩,
  ⟨[(0, 1), (1, 1), (2, -1), (3, 1)], [(0, 1), (1, 1)], [(1, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (3, -1)], [(2, 1), (3, 1)], [(3, 1)]⟩]

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.cayleyDickson ℤ 2 i j o) = true := by
  decide +kernel

theorem main (R : Type) [CommRing R] [StrongRankCondition R] :
    OpenTanuki.bilinearRank (Catalogue.quaternionMultiplication R) ≤ 8 := by
  change algebraRank R (Quaternions R) ≤ 8
  rw [algebraRank_eq (Quaternions.basis R), CayleyDicksonAlgebras.structureTensor_quaternions,
    cd_cast]
  exact StructuredMatMul.tensorRank_le_of_check _ 1 terms checked R (by simp)

end Quaternions.R013456