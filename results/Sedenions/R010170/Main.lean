import Catalogue.RankHelpers.FiniteInstances
import Catalogue.Sedenions
import OpenTanuki.Catalogue.StructuredMatMul

/-! The sedenions double the octonions: for pure `x = (a, b)` and `y = (c, d)` the cross product is `(a × c + Im(b̄ d), d a - b c)`. The octonion cross product has an integer decomposition with 24 terms, and octonion multiplication one with 30, so the three products of octonions give an integer decomposition of the sedenion cross product with 110 terms after the vanishing terms are dropped, valid over every commutative ring. -/

namespace Sedenions.R010170
open OpenTanuki Catalogue SparseDecomposition

/-- The structure constants of the cross product of pure elements of `A_4`:
`e_a × e_b = s(a, b) e_{a ⊕ b}` with `a := i + 1`, `b := j + 1`. -/
def crossTable (i j k : Fin 15) : ℤ :=
  if ((i : ℕ) + 1) ^^^ ((j : ℕ) + 1) = (k : ℕ) + 1 then cdSign 4 ((i : ℕ) + 1) ((j : ℕ) + 1) else 0

/-- The coordinate tensor of the cross product in the standard bases. -/
theorem crossTensor_eq (R : Type) [CommRing R] :
    bilinearTensor (Pi.basisFun R (Fin 15)) (Pi.basisFun R (Fin 15)) (Pi.basisFun R (Fin 15))
      (pureSedenionCrossProduct R) = fun i j k => ((crossTable i j k : ℤ) : R) := by
  funext i j k
  simp only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr]
  change cayleyDicksonCrossProduct 4 R (Pi.single i 1) (Pi.single j 1) k = _
  rw [CayleyDicksonAlgebras.crossProduct_single, Pi.smul_apply,
    CayleyDicksonAlgebras.imPart_basis, smul_eq_mul, crossTable]
  split_ifs <;> simp

/-- 110 terms of an integer decomposition of the cross product. -/
def terms : List (Term 15 15 15 ℤ) := [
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
  ⟨[(3, 1), (6, 1)], [(4, 1)], [(0, 1), (1, -1), (2, 1)]⟩,
  ⟨[(9, 1), (10, -1)], [(8, -1), (9, 1)], [(1, -1)]⟩,
  ⟨[(1, 1), (2, -1)], [(8, 1), (9, -1)], [(7, 1), (9, 1)]⟩,
  ⟨[(8, 1), (9, -1)], [(1, -1), (2, 1)], [(7, 1), (9, 1)]⟩,
  ⟨[(7, 1), (8, 1)], [(7, 1), (10, -1)], [(0, -1), (2, -1)]⟩,
  ⟨[(0, 1)], [(7, 1), (10, 1)], [(8, 1), (10, 1)]⟩,
  ⟨[(7, 1), (10, 1)], [(0, -1)], [(8, 1), (10, 1)]⟩,
  ⟨[(7, 1), (8, 1), (9, 1), (10, 1)], [(10, -1)], [(0, 1), (1, -1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1)], [(10, 1)], [(8, -1), (9, 1)]⟩,
  ⟨[(10, 1)], [(0, -1), (1, -1), (2, -1)], [(8, -1), (9, 1)]⟩,
  ⟨[(7, 1), (8, -1), (9, -1), (10, 1)], [(8, -1)], [(2, 1)]⟩,
  ⟨[(0, -1), (1, -1), (2, 1)], [(8, 1)], [(7, 1), (10, -1)]⟩,
  ⟨[(8, 1)], [(0, 1), (1, 1), (2, -1)], [(7, 1), (10, -1)]⟩,
  ⟨[(7, 1)], [(7, 1), (8, 1)], [(0, 1), (1, 1), (2, 1)]⟩,
  ⟨[(10, 1)], [(9, -1), (10, -1)], [(0, -1), (1, 1), (2, 1)]⟩,
  ⟨[(2, 1)], [(9, 1), (10, 1)], [(7, -1), (8, 1), (9, -1), (10, -1)]⟩,
  ⟨[(9, 1), (10, 1)], [(2, -1)], [(7, -1), (8, 1), (9, -1), (10, -1)]⟩,
  ⟨[(13, 1)], [(7, 1), (10, -1)], [(3, -1), (4, -1), (5, -1), (6, 1)]⟩,
  ⟨[(5, 1)], [(7, 1), (10, 1)], [(11, 1), (12, 1), (13, 1), (14, -1)]⟩,
  ⟨[(7, 1), (10, 1)], [(5, -1)], [(11, 1), (12, 1), (13, 1), (14, -1)]⟩,
  ⟨[(14, 1)], [(8, -1), (9, 1)], [(3, 1), (4, -1), (5, -1), (6, -1)]⟩,
  ⟨[(6, 1)], [(8, 1), (9, -1)], [(11, -1), (12, 1), (13, 1), (14, 1)]⟩,
  ⟨[(8, 1), (9, -1)], [(6, -1)], [(11, -1), (12, 1), (13, 1), (14, 1)]⟩,
  ⟨[(12, 1), (13, -1)], [(7, 1), (8, 1)], [(4, -1), (6, 1)]⟩,
  ⟨[(4, 1), (5, -1)], [(7, 1), (8, -1)], [(12, 1), (14, -1)]⟩,
  ⟨[(7, 1), (8, -1)], [(4, -1), (5, 1)], [(12, 1), (14, -1)]⟩,
  ⟨[(11, 1), (14, 1)], [(9, -1), (10, -1)], [(3, 1), (5, -1)]⟩,
  ⟨[(3, 1), (6, 1)], [(9, 1), (10, 1)], [(11, -1), (13, 1)]⟩,
  ⟨[(9, 1), (10, 1)], [(3, -1), (6, -1)], [(11, -1), (13, 1)]⟩,
  ⟨[(11, 1), (12, 1), (13, -1), (14, -1)], [(8, -1)], [(3, 1), (4, -1)]⟩,
  ⟨[(3, 1), (4, 1), (5, -1), (6, -1)], [(8, 1)], [(11, -1), (12, 1)]⟩,
  ⟨[(8, 1)], [(3, -1), (4, -1), (5, 1), (6, 1)], [(11, -1), (12, 1)]⟩,
  ⟨[(11, 1), (12, 1), (13, 1), (14, 1)], [(10, -1)], [(5, 1), (6, -1)]⟩,
  ⟨[(3, 1), (4, 1), (5, 1), (6, 1)], [(10, 1)], [(13, -1), (14, 1)]⟩,
  ⟨[(10, 1)], [(3, -1), (4, -1), (5, -1), (6, -1)], [(13, -1), (14, 1)]⟩,
  ⟨[(8, 1), (9, 1)], [(13, -1), (14, 1)], [(4, 1), (6, -1)]⟩,
  ⟨[(0, 1), (1, 1)], [(13, 1), (14, -1)], [(12, -1), (14, 1)]⟩,
  ⟨[(13, 1), (14, -1)], [(0, -1), (1, -1)], [(12, -1), (14, 1)]⟩,
  ⟨[(8, 1)], [(11, -1), (14, -1)], [(3, -1), (4, 1), (5, 1), (6, -1)]⟩,
  ⟨[(0, 1)], [(11, 1), (14, 1)], [(11, 1), (12, -1), (13, -1), (14, 1)]⟩,
  ⟨[(11, 1), (14, 1)], [(0, -1)], [(11, 1), (12, -1), (13, -1), (14, 1)]⟩,
  ⟨[(7, 1)], [(12, -1), (13, -1)], [(3, -1), (4, -1), (5, -1), (6, -1)]⟩,
  ⟨[(7, 1), (10, -1)], [(11, -1), (12, 1)], [(3, -1), (5, -1)]⟩,
  ⟨[(2, -1)], [(11, 1), (12, -1)], [(11, 1), (13, 1)]⟩,
  ⟨[(11, 1), (12, -1)], [(2, 1)], [(11, 1), (13, 1)]⟩,
  ⟨[(7, 1), (8, -1), (9, -1), (10, 1)], [(13, -1)], [(3, 1), (4, 1)]⟩,
  ⟨[(0, -1), (1, -1), (2, 1)], [(13, 1)], [(11, -1), (12, -1)]⟩,
  ⟨[(13, 1)], [(0, 1), (1, 1), (2, -1)], [(11, -1), (12, -1)]⟩,
  ⟨[(7, 1), (8, -1), (9, 1), (10, -1)], [(11, -1)], [(5, 1), (6, -1)]⟩,
  ⟨[(0, -1), (1, 1), (2, -1)], [(11, 1)], [(13, -1), (14, 1)]⟩,
  ⟨[(11, 1)], [(0, 1), (1, -1), (2, 1)], [(13, -1), (14, 1)]⟩,
  ⟨[(11, 1), (12, 1), (13, -1), (14, -1)], [(13, -1)], [(2, -1)]⟩,
  ⟨[(3, 1), (4, 1), (5, -1), (6, -1)], [(13, 1)], [(7, 1), (10, 1)]⟩,
  ⟨[(13, 1)], [(3, -1), (4, -1), (5, 1), (6, 1)], [(7, 1), (10, 1)]⟩,
  ⟨[(11, 1), (12, -1), (13, 1), (14, -1)], [(11, -1)], [(0, 1), (1, -1)]⟩,
  ⟨[(3, 1), (4, -1), (5, 1), (6, -1)], [(11, 1)], [(8, -1), (9, 1)]⟩,
  ⟨[(11, 1)], [(3, -1), (4, 1), (5, -1), (6, 1)], [(8, -1), (9, 1)]⟩,
  ⟨[(13, 1), (14, -1)], [(11, -1), (14, -1)], [(0, -1), (2, 1)]⟩,
  ⟨[(5, 1), (6, -1)], [(11, 1), (14, 1)], [(8, 1), (10, -1)]⟩,
  ⟨[(11, 1), (14, 1)], [(5, -1), (6, 1)], [(8, 1), (10, -1)]⟩,
  ⟨[(11, 1), (12, 1)], [(12, -1), (13, -1)], [(1, 1)]⟩,
  ⟨[(3, 1), (4, 1)], [(12, 1), (13, 1)], [(7, -1), (9, -1)]⟩,
  ⟨[(12, 1), (13, 1)], [(3, -1), (4, -1)], [(7, -1), (9, -1)]⟩,
  ⟨[(11, 1)], [(11, -1), (12, 1)], [(0, -1), (1, 1), (2, -1)]⟩,
  ⟨[(3, 1)], [(11, 1), (12, -1)], [(7, -1), (8, 1), (9, -1), (10, 1)]⟩,
  ⟨[(11, 1), (12, -1)], [(3, -1)], [(7, -1), (8, 1), (9, -1), (10, 1)]⟩,
  ⟨[(14, 1)], [(13, -1), (14, 1)], [(0, 1), (1, 1), (2, -1)]⟩,
  ⟨[(6, 1)], [(13, 1), (14, -1)], [(7, 1), (8, -1), (9, -1), (10, 1)]⟩,
  ⟨[(13, 1), (14, -1)], [(6, -1)], [(7, 1), (8, -1), (9, -1), (10, 1)]⟩,
  ⟨[(7, 1), (9, 1)], [(7, 1), (8, 1), (9, -1), (10, 1)], [(1, -1), (6, 1)]⟩,
  ⟨[(1, 1)], [(7, 1), (8, -1), (9, 1), (10, -1)], [(9, 1), (14, -1)]⟩,
  ⟨[(7, 1), (8, -1), (9, 1), (10, -1)], [(1, -1)], [(9, 1), (14, -1)]⟩,
  ⟨[(12, 1), (14, 1)], [(11, -1), (12, -1), (13, -1), (14, 1)], [(1, -1), (6, -1)]⟩,
  ⟨[(4, 1), (6, 1)], [(11, 1), (12, 1), (13, 1), (14, -1)], [(9, 1), (14, 1)]⟩,
  ⟨[(11, 1), (12, 1), (13, 1), (14, -1)], [(4, -1), (6, -1)], [(9, 1), (14, 1)]⟩,
  ⟨[(7, 1), (9, 1), (12, 1), (14, 1)], [(7, 1), (8, 1), (9, -1), (10, 1), (11, 1), (12, 1), (13, 1), (14, -1)], [(6, -1)]⟩,
  ⟨[(1, 1), (4, 1), (6, 1)], [(7, 1), (8, -1), (9, 1), (10, -1), (11, -1), (12, -1), (13, -1), (14, 1)], [(14, 1)]⟩,
  ⟨[(7, 1), (8, -1), (9, 1), (10, -1), (11, -1), (12, -1), (13, -1), (14, 1)], [(1, -1), (4, -1), (6, -1)], [(14, 1)]⟩,
  ⟨[(8, 1), (10, -1)], [(7, 1), (8, -1), (9, -1), (10, -1)], [(2, 1), (3, 1)]⟩,
  ⟨[(0, 1), (2, -1)], [(7, 1), (8, 1), (9, 1), (10, 1)], [(10, -1), (11, -1)]⟩,
  ⟨[(7, 1), (8, 1), (9, 1), (10, 1)], [(0, -1), (2, 1)], [(10, -1), (11, -1)]⟩,
  ⟨[(11, 1), (13, -1)], [(11, -1), (12, 1), (13, -1), (14, -1)], [(2, 1), (3, -1)]⟩,
  ⟨[(3, 1), (5, -1)], [(11, 1), (12, -1), (13, 1), (14, 1)], [(10, -1), (11, 1)]⟩,
  ⟨[(11, 1), (12, -1), (13, 1), (14, 1)], [(3, -1), (5, 1)], [(10, -1), (11, 1)]⟩,
  ⟨[(8, 1), (10, -1), (11, 1), (13, -1)], [(7, 1), (8, -1), (9, -1), (10, -1), (11, 1), (12, -1), (13, 1), (14, 1)], [(3, -1)]⟩,
  ⟨[(0, 1), (2, -1), (3, 1), (5, -1)], [(7, 1), (8, 1), (9, 1), (10, 1), (11, -1), (12, 1), (13, -1), (14, -1)], [(11, 1)]⟩,
  ⟨[(7, 1), (8, 1), (9, 1), (10, 1), (11, -1), (12, 1), (13, -1), (14, -1)], [(0, -1), (2, 1), (3, -1), (5, 1)], [(11, 1)]⟩]

/-- The sparse checker accepts slice `0` of the first mode. -/
theorem checked_0 : checkSlice terms (0 : Fin 15) ((StructuredMatMul.denseSlices fun i j k => 1 * crossTable i j k) (0 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `1` of the first mode. -/
theorem checked_1 : checkSlice terms (1 : Fin 15) ((StructuredMatMul.denseSlices fun i j k => 1 * crossTable i j k) (1 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `2` of the first mode. -/
theorem checked_2 : checkSlice terms (2 : Fin 15) ((StructuredMatMul.denseSlices fun i j k => 1 * crossTable i j k) (2 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `3` of the first mode. -/
theorem checked_3 : checkSlice terms (3 : Fin 15) ((StructuredMatMul.denseSlices fun i j k => 1 * crossTable i j k) (3 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `4` of the first mode. -/
theorem checked_4 : checkSlice terms (4 : Fin 15) ((StructuredMatMul.denseSlices fun i j k => 1 * crossTable i j k) (4 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `5` of the first mode. -/
theorem checked_5 : checkSlice terms (5 : Fin 15) ((StructuredMatMul.denseSlices fun i j k => 1 * crossTable i j k) (5 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `6` of the first mode. -/
theorem checked_6 : checkSlice terms (6 : Fin 15) ((StructuredMatMul.denseSlices fun i j k => 1 * crossTable i j k) (6 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `7` of the first mode. -/
theorem checked_7 : checkSlice terms (7 : Fin 15) ((StructuredMatMul.denseSlices fun i j k => 1 * crossTable i j k) (7 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `8` of the first mode. -/
theorem checked_8 : checkSlice terms (8 : Fin 15) ((StructuredMatMul.denseSlices fun i j k => 1 * crossTable i j k) (8 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `9` of the first mode. -/
theorem checked_9 : checkSlice terms (9 : Fin 15) ((StructuredMatMul.denseSlices fun i j k => 1 * crossTable i j k) (9 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `10` of the first mode. -/
theorem checked_10 : checkSlice terms (10 : Fin 15) ((StructuredMatMul.denseSlices fun i j k => 1 * crossTable i j k) (10 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `11` of the first mode. -/
theorem checked_11 : checkSlice terms (11 : Fin 15) ((StructuredMatMul.denseSlices fun i j k => 1 * crossTable i j k) (11 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `12` of the first mode. -/
theorem checked_12 : checkSlice terms (12 : Fin 15) ((StructuredMatMul.denseSlices fun i j k => 1 * crossTable i j k) (12 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `13` of the first mode. -/
theorem checked_13 : checkSlice terms (13 : Fin 15) ((StructuredMatMul.denseSlices fun i j k => 1 * crossTable i j k) (13 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts slice `14` of the first mode. -/
theorem checked_14 : checkSlice terms (14 : Fin 15) ((StructuredMatMul.denseSlices fun i j k => 1 * crossTable i j k) (14 : Fin 15)) = true := by
  decide +kernel

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j k => 1 * crossTable i j k) = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact checked_0
  · exact checked_1
  · exact checked_2
  · exact checked_3
  · exact checked_4
  · exact checked_5
  · exact checked_6
  · exact checked_7
  · exact checked_8
  · exact checked_9
  · exact checked_10
  · exact checked_11
  · exact checked_12
  · exact checked_13
  · exact checked_14

/-- Over every commutative ring the cross product has tensor rank at most 110. -/
theorem rank_le (R : Type) [CommRing R] [StrongRankCondition R] :
    bilinearRank (pureSedenionCrossProduct R) ≤ 110 := by
  rw [bilinearRank_eq (Pi.basisFun R (Fin 15)) (Pi.basisFun R (Fin 15)) (Pi.basisFun R (Fin 15)),
    crossTensor_eq]
  exact StructuredMatMul.tensorRank_le_of_check _ 1 terms checked R (by simp)

theorem main (R : Type) [CommRing R] [StrongRankCondition R] [Invertible (2 : R)] :
    OpenTanuki.bilinearRank (Catalogue.pureSedenionCrossProduct R) ≤ 178 := by
  have _h := ‹Invertible (2 : R)›
  exact (rank_le R).trans (by norm_num)

end Sedenions.R010170