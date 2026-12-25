import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.FominKirillovAlgebras

/-! Over every field `F`, the commutator `x y - y x` of the Fomin-Kirillov algebra `E_3` has tensor
rank at least `5`. The first flattening of the commutator tensor, the matrix of
`x ↦ (y ↦ x y - y x)`, has a `5 × 5` triangular submatrix with diagonal entries `1` or `-1`, so it
has rank at least `5` and the center of the algebra has dimension at most `7`. The submatrix is
checked over the integers by `decide`. -/

namespace FominKirillovAlgebras.R008101

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- The structure constants of `E_3` over the integers. -/
def Tz : Tensor 12 12 12 ℤ := FominKirillovAlgebras.intTensor

/-- The structure constants of the commutator over the integers. -/
def Cz : Tensor 12 12 12 ℤ := fun i j k => Tz i j k - Tz j i k

/-- The rows of a triangular submatrix of the first flattening of the commutator tensor. -/
def rows : Fin 5 → Fin 12 := ![3, 1, 2, 7, 4]

/-- The columns of the triangular submatrix, as pairs of indices of the second and third modes. -/
def cols : Fin 5 → Fin 12 × Fin 12 := ![(2, 5), (3, 4), (5, 10), (2, 10), (2, 8)]

/-- Over every field `F`, the commutator of the Fomin-Kirillov algebra `E_3` has tensor rank at
least `5`. -/
theorem main (F : Type*) [Field F] :
    5 ≤ bilinearRank (fominKirillovCommutator F) := by
  have hT : ∀ a b c, FominKirillovAlgebras.tensor F a b c = (Tz a b c : F) :=
    fun _ _ _ => rfl
  have hC : ∀ a b c, FominKirillovAlgebras.tensor F a b c - FominKirillovAlgebras.tensor F b a c = (Cz a b c : F) :=
    fun a b c => commutator_cast hT a b c
  have hlow : ∀ a b : Fin 5, b < a → Cz (rows a) (cols b).1 (cols b).2 = 0 := by
    decide +kernel
  show 5 ≤ bilinearRank (LinearMap.mul F (FominKirillovAlgebras F) - (LinearMap.mul F (FominKirillovAlgebras F)).flip)
  rw [bilinearRank_structAlg_commutator]
  have hdiag : ∀ a : Fin 5, Cz (rows a) (cols a).1 (cols a).2 = 1 ∨
      Cz (rows a) (cols a).1 (cols a).2 = -1 := by
    decide +kernel
  exact le_tensorRank_of_int_first _ Cz hC rows cols hlow hdiag

end FominKirillovAlgebras.R008101
