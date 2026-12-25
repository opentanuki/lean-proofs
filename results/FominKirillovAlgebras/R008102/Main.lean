import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.FominKirillovAlgebras

/-! Over every field `F` of characteristic other than `2`, the commutator `x y - y x` of the
Fomin-Kirillov algebra `E_3` has tensor rank at least `8`. The first flattening of the commutator
tensor, the matrix of `x ↦ (y ↦ x y - y x)`, has a `8 × 8` triangular submatrix with diagonal
entries `1`, `-1`, `2`, or `-2`, which are nonzero when `2 ≠ 0`, so it has rank at least `8` and the
center of the algebra has dimension at most `4`. The submatrix is checked over the integers by
`decide`. -/

namespace FominKirillovAlgebras.R008102

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- The structure constants of `E_3` over the integers. -/
def Tz : Tensor 12 12 12 ℤ := FominKirillovAlgebras.intTensor

/-- The structure constants of the commutator over the integers. -/
def Cz : Tensor 12 12 12 ℤ := fun i j k => Tz i j k - Tz j i k

/-- The rows of a triangular submatrix of the first flattening of the commutator tensor. -/
def rows : Fin 8 → Fin 12 := ![1, 2, 3, 9, 10, 8, 7, 6]

/-- The columns of the triangular submatrix, as pairs of indices of the second and third modes. -/
def cols : Fin 8 → Fin 12 × Fin 12 := ![(2, 4), (3, 5), (8, 11), (2, 11), (1, 11), (3, 11), (2, 10), (1, 8)]

/-- Over every field `F` of characteristic other than `2`, the commutator of the Fomin-Kirillov
algebra `E_3` has tensor rank at least `8`. -/
theorem main (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    8 ≤ bilinearRank (fominKirillovCommutator F) := by
  have hT : ∀ a b c, FominKirillovAlgebras.tensor F a b c = (Tz a b c : F) :=
    fun _ _ _ => rfl
  have hC : ∀ a b c, FominKirillovAlgebras.tensor F a b c - FominKirillovAlgebras.tensor F b a c = (Cz a b c : F) :=
    fun a b c => commutator_cast hT a b c
  have hlow : ∀ a b : Fin 8, b < a → Cz (rows a) (cols b).1 (cols b).2 = 0 := by
    decide +kernel
  show 8 ≤ bilinearRank (LinearMap.mul F (FominKirillovAlgebras F) - (LinearMap.mul F (FominKirillovAlgebras F)).flip)
  rw [bilinearRank_structAlg_commutator]
  have hdiag : ∀ a : Fin 8, Cz (rows a) (cols a).1 (cols a).2 ∈ ({1, -1, 2, -2} : Finset ℤ) := by
    decide +kernel
  have hS : ∀ s ∈ ({1, -1, 2, -2} : Finset ℤ), (s : F) ≠ 0 := by
    intro s hs
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl <;> simp [h2]
  exact le_tensorRank_of_triangular_first _ rows cols
    (fun a b hab => (hC _ _ _).trans (by rw [hlow a b hab, Int.cast_zero]))
    (fun a => (hC _ _ _).trans_ne (hS _ (hdiag a)))

end FominKirillovAlgebras.R008102
