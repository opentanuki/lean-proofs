import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.ErdmannSchrollAlgebra

/-! Over every field `F`, the commutator `x y - y x` of the Erdmann-Schroll algebra `A_ES` has
tensor rank at least `6`. The first flattening of the commutator tensor, the matrix of
`x ↦ (y ↦ x y - y x)`, has a `6 × 6` triangular submatrix with diagonal entries `1` or `-1`, so it
has rank at least `6` and the center of the algebra has dimension at most `5`. The submatrix is
checked over the integers by `decide`. -/

namespace ErdmannSchrollAlgebra.R008098

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- The structure constants of `A_ES` over the integers: `1` at `(i, j, k)` when the product of the `i`-th and `j`-th basis paths is the `k`-th, and `0` otherwise. -/
def Tz : Tensor 11 11 11 ℤ := fun i j k =>
  if ErdmannSchrollAlgebra.product i j = some k then 1 else 0

/-- The structure constants of the commutator over the integers. -/
def Cz : Tensor 11 11 11 ℤ := fun i j k => Tz i j k - Tz j i k

/-- The rows of a triangular submatrix of the first flattening of the commutator tensor. -/
def rows : Fin 6 → Fin 11 := ![2, 8, 7, 3, 5, 0]

/-- The columns of the triangular submatrix, as pairs of indices of the second and third modes. -/
def cols : Fin 6 → Fin 11 × Fin 11 := ![(1, 2), (2, 9), (3, 10), (7, 10), (2, 7), (8, 8)]

/-- Over every field `F`, the commutator of the Erdmann-Schroll algebra `A_ES` has tensor rank at
least `6`. -/
theorem main (F : Type*) [Field F] :
    6 ≤ bilinearRank (erdmannSchrollCommutator F) := by
  have hT : ∀ a b c, ErdmannSchrollAlgebra.tensor F a b c = (Tz a b c : F) := by
    intro a b c
    simp only [ErdmannSchrollAlgebra.tensor, HopfQuiverLocal.relTensor, Tz]
    split_ifs <;> simp
  have hC : ∀ a b c, ErdmannSchrollAlgebra.tensor F a b c - ErdmannSchrollAlgebra.tensor F b a c = (Cz a b c : F) :=
    fun a b c => commutator_cast hT a b c
  have hlow : ∀ a b : Fin 6, b < a → Cz (rows a) (cols b).1 (cols b).2 = 0 := by
    decide +kernel
  show 6 ≤ bilinearRank (LinearMap.mul F (ErdmannSchrollAlgebra F) - (LinearMap.mul F (ErdmannSchrollAlgebra F)).flip)
  rw [bilinearRank_structAlg_commutator]
  have hdiag : ∀ a : Fin 6, Cz (rows a) (cols a).1 (cols a).2 = 1 ∨
      Cz (rows a) (cols a).1 (cols a).2 = -1 := by
    decide +kernel
  exact le_tensorRank_of_int_first _ Cz hC rows cols hlow hdiag

end ErdmannSchrollAlgebra.R008098
