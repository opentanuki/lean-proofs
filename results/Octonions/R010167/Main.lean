import Catalogue.Octonions
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Catalogue.StructuredMatMul

/-! The commutator of two octonions is real-free and its imaginary part is twice the cross product
of their imaginary parts. A bilinear algorithm with 24 products of integer linear forms computes the
commutator with even output coefficients, so halving them gives an integer decomposition of the
cross product of pure octonions with 24 terms, valid over every commutative ring. -/

namespace Octonions.R010167
open OpenTanuki Catalogue SparseDecomposition

/-- The structure constants of the cross product of pure octonions: `e_a × e_b = s(a, b) e_{a ⊕ b}`
with `a := i + 1`, `b := j + 1`. -/
def crossTable (i j k : Fin 7) : ℤ :=
  if ((i : ℕ) + 1) ^^^ ((j : ℕ) + 1) = (k : ℕ) + 1 then cdSign 3 ((i : ℕ) + 1) ((j : ℕ) + 1) else 0

/-- The coordinate tensor of the cross product of pure octonions in the standard bases. -/
theorem crossTensor_eq (R : Type) [CommRing R] :
    bilinearTensor (Pi.basisFun R (Fin 7)) (Pi.basisFun R (Fin 7)) (Pi.basisFun R (Fin 7))
      (pureOctonionCrossProduct R) = fun i j k => ((crossTable i j k : ℤ) : R) := by
  funext i j k
  simp only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr]
  change cayleyDicksonCrossProduct 3 R (Pi.single i 1) (Pi.single j 1) k = _
  rw [CayleyDicksonAlgebras.crossProduct_single, Pi.smul_apply,
    CayleyDicksonAlgebras.imPart_basis, smul_eq_mul, crossTable]
  split_ifs <;> simp

/-- Twenty-four terms of an integer decomposition of the cross product of pure octonions. -/
def terms : List (Term 7 7 7 ℤ) := [
  ⟨[(1, 1)], [(0, -1), (1, 1), (2, -1), (5, 1), (6, 1)], [(2, 1), (3, -1), (6, -1)]⟩,
  ⟨[(6, 1)], [(0, -1), (1, 1), (2, 1)], [(4, 1), (5, 1)]⟩,
  ⟨[(6, 1)], [(3, -1), (4, -1), (5, 1), (6, 1)], [(0, 1), (2, 1)]⟩,
  ⟨[(0, -1), (1, 1)], [(1, -1), (2, 1)], [(0, 1), (2, 1)]⟩,
  ⟨[(0, -1), (1, 1), (2, 1)], [(4, 1), (5, 1)], [(6, 1)]⟩,
  ⟨[(3, -1), (4, -1), (5, 1), (6, 1)], [(0, 1), (2, 1)], [(6, 1)]⟩,
  ⟨[(4, 1), (5, 1)], [(1, -1), (2, 1)], [(3, -1), (5, 1)]⟩,
  ⟨[(0, 1)], [(4, 1)], [(3, -1), (4, 1), (5, 1), (6, 1)]⟩,
  ⟨[(3, -1), (6, 1)], [(0, 1)], [(4, 1), (6, -1)]⟩,
  ⟨[(1, 1), (3, -1), (4, 1), (5, 1), (6, 1)], [(5, 1), (6, 1)], [(2, -1)]⟩,
  ⟨[(5, 1)], [(3, 1), (4, -1), (5, -1), (6, 1)], [(1, -1)]⟩,
  ⟨[(2, 1)], [(3, 1), (4, -1), (5, -1), (6, 1)], [(4, -1), (6, 1)]⟩,
  ⟨[(0, 1)], [(2, 1)], [(0, 1), (1, -1), (2, 1)]⟩,
  ⟨[(0, 1), (2, 1)], [(3, -1), (4, 1)], [(4, -1), (5, -1)]⟩,
  ⟨[(4, 1), (5, 1)], [(6, 1)], [(0, -1), (1, 1), (2, 1)]⟩,
  ⟨[(5, 1), (6, 1)], [(2, 1)], [(3, 1), (4, -1), (5, -1), (6, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, 1)], [(1, -1), (3, -1), (6, 1)], [(0, 1), (5, 1)]⟩,
  ⟨[(0, -1), (1, 1), (2, -1), (3, 1), (4, -1), (5, -1), (6, 1)], [(1, 1)], [(5, -1)]⟩,
  ⟨[(1, -1), (2, 1)], [(6, 1)], [(3, -1), (4, 1), (5, -1), (6, -1)]⟩,
  ⟨[(0, 1), (1, -1), (2, 1), (4, -1), (6, 1)], [(3, -1), (6, 1)], [(0, -1)]⟩,
  ⟨[(3, -1), (5, 1)], [(4, 1), (5, 1)], [(1, -1), (2, 1)]⟩,
  ⟨[(1, -1), (4, 1)], [(0, 1), (1, -1), (2, 1)], [(3, 1), (6, 1)]⟩,
  ⟨[(2, 1)], [(0, 1)], [(1, 1)]⟩,
  ⟨[(3, 1), (6, 1)], [(4, 1)], [(0, 1), (1, -1), (2, 1)]⟩]

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j k => 1 * crossTable i j k) =
    true := by
  decide +kernel

/-- Over every commutative ring the cross product of pure octonions has tensor rank at most 24. -/
theorem rank_le (R : Type) [CommRing R] [StrongRankCondition R] :
    bilinearRank (pureOctonionCrossProduct R) ≤ 24 := by
  rw [bilinearRank_eq (Pi.basisFun R (Fin 7)) (Pi.basisFun R (Fin 7)) (Pi.basisFun R (Fin 7)),
    crossTensor_eq]
  exact StructuredMatMul.tensorRank_le_of_check _ 1 terms checked R (by simp)

theorem main (R : Type) [Field R] (hchar2 : (2 : R) ≠ 0) (hchar3 : (3 : R) ≠ 0) (hchar5 : (5 : R) ≠ 0) :
    OpenTanuki.bilinearRank (Catalogue.pureOctonionCrossProduct R) ≤ 24 := by
  have _h := And.intro hchar2 (And.intro hchar3 hchar5)
  exact rank_le R

end Octonions.R010167