import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.TetrahedralNicholsAlgebra

/-! Over every field `F`, the commutator `x y - y x` of the tetrahedral Nichols algebra `𝓑` has
tensor rank at least `60`. The first flattening of the commutator tensor, the matrix of
`x ↦ (y ↦ x y - y x)`, has a `60 × 60` triangular submatrix with diagonal entries `1` or `-1`, so it
has rank at least `60` and the center of the algebra has dimension at most `12`. The submatrix is
checked over the integers by `decide`. -/

namespace TetrahedralNicholsAlgebra.R008105

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- The structure constants of `𝓑` over the integers, the sums of the terms of the table. -/
def Tz : Tensor 72 72 72 ℤ := fun i j k =>
  (((TetrahedralNicholsAlgebra.terms i j).filter fun t => t.head? = some (k : ℕ)).map
    fun t => (-1 : ℤ) ^ t.getD 1 0 * (t.getD 2 0 : ℤ)).sum

/-- The structure constants of the commutator over the integers. -/
def Cz : Tensor 72 72 72 ℤ := fun i j k => Tz i j k - Tz j i k

/-- The rows of a triangular submatrix of the first flattening of the commutator tensor. -/
def rows : Fin 60 → Fin 72 := ![3, 1, 24, 48, 30, 6, 7, 18, 12, 2, 13, 25, 21, 36, 32, 26, 15, 4, 50, 27, 52, 34, 68, 11, 9, 38, 55, 66, 20, 39, 61, 51, 67, 33, 43, 45, 42, 16, 62, 44, 56, 57, 29, 17, 40, 22, 54, 31, 14, 19, 49, 60, 37, 10, 28, 23, 69, 46, 53, 41]

/-- The columns of the triangular submatrix, as pairs of indices of the second and third modes. -/
def cols : Fin 60 → Fin 72 × Fin 72 := ![(60, 29), (10, 29), (54, 50), (21, 64), (19, 51), (15, 33), (14, 39), (14, 56), (21, 63), (39, 23), (52, 47), (28, 64), (24, 17), (6, 54), (19, 64), (20, 58), (42, 23), (25, 17), (20, 70), (61, 47), (1, 58), (1, 46), (7, 65), (12, 35), (48, 17), (66, 70), (38, 65), (36, 68), (32, 70), (36, 41), (2, 57), (8, 47), (2, 41), (2, 53), (26, 41), (12, 41), (36, 44), (25, 35), (42, 70), (26, 70), (12, 68), (6, 69), (12, 53), (18, 47), (6, 58), (12, 64), (6, 4), (7, 21), (2, 10), (38, 41), (12, 55), (6, 32), (18, 21), (24, 22), (13, 64), (24, 59), (24, 65), (12, 70), (24, 70), (6, 59)]

/-- Over every field `F`, the commutator of the tetrahedral Nichols algebra `𝓑` has tensor rank at
least `60`. -/
theorem main (F : Type*) [Field F] :
    60 ≤ bilinearRank (tetrahedralNicholsCommutator F) := by
  have hT : ∀ a b c, TetrahedralNicholsAlgebra.tensor F a b c = (Tz a b c : F) := by
    intro a b c
    simp [TetrahedralNicholsAlgebra.tensor, Tz, Int.cast_list_sum, List.map_map,
      Function.comp_def]
  have hC : ∀ a b c, TetrahedralNicholsAlgebra.tensor F a b c - TetrahedralNicholsAlgebra.tensor F b a c = (Cz a b c : F) :=
    fun a b c => commutator_cast hT a b c
  have hlow : ∀ a b : Fin 60, b < a → Cz (rows a) (cols b).1 (cols b).2 = 0 := by
    decide +kernel
  show 60 ≤ bilinearRank (LinearMap.mul F (TetrahedralNicholsAlgebra F) - (LinearMap.mul F (TetrahedralNicholsAlgebra F)).flip)
  rw [bilinearRank_structAlg_commutator]
  have hdiag : ∀ a : Fin 60, Cz (rows a) (cols a).1 (cols a).2 = 1 ∨
      Cz (rows a) (cols a).1 (cols a).2 = -1 := by
    decide +kernel
  exact le_tensorRank_of_int_first _ Cz hC rows cols hlow hdiag

end TetrahedralNicholsAlgebra.R008105
