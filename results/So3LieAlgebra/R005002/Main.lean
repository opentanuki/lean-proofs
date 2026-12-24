import OrthogonalLieAlgebras.R004480.Main

/-! Over every field of characteristic zero, in particular over the real numbers, the bracket of
`so(3)` in the basis `L_1, L_2, L_3` has tensor rank five. Its structure constants are the
Levi-Civita symbol, and the signed change of basis `L_1 = -A₂₃`, `L_2 = A₁₃`, `L_3 = -A₁₂` carries
the bracket of `𝔰𝔬₃` in the basis `A₁₂, A₁₃, A₂₃` to it, so the five products and the Koszul
flattening of result R004480 transfer. -/

namespace So3LieAlgebra.R005002

open OpenTanuki

/-- The structure tensor of the bracket of `so(3)` in the basis `L_1, L_2, L_3`: the Levi-Civita
symbol `ε_abc`, which is `1` on the even permutations of `(1, 2, 3)`, `-1` on the odd ones, and `0`
when two indices agree, as in the catalogue definition `Catalogue.So3LieAlgebra.tensor`. -/
def tensor (R : Type*) [CommRing R] : Tensor 3 3 3 R :=
  fun a b c =>
    if (a, b, c) = (0, 1, 2) ∨ (a, b, c) = (1, 2, 0) ∨ (a, b, c) = (2, 0, 1) then 1
    else if (a, b, c) = (0, 2, 1) ∨ (a, b, c) = (2, 1, 0) ∨ (a, b, c) = (1, 0, 2) then -1
    else 0

/-- The signed permutation matrix of the change of basis `L_1 = -A₂₃`, `L_2 = A₁₃`, `L_3 = -A₁₂`. -/
def change (R : Type*) [CommRing R] : Matrix (Fin 3) (Fin 3) R :=
  !![0, 0, -1; 0, 1, 0; -1, 0, 0]

/-- The change of basis is its own inverse. -/
theorem change_mul_change (R : Type*) [CommRing R] : change R * change R = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [change, Matrix.mul_apply, Fin.sum_univ_three]

/-- The change of basis carries the bracket of `𝔰𝔬₃` in the basis `A₁₂, A₁₃, A₂₃` to the bracket of
`so(3)` in the basis `L_1, L_2, L_3`. -/
theorem tensor_eq (R : Type*) [CommRing R] :
    tensor R = (Tensor.structureConstants (R := R) OrthogonalLieAlgebras.R004480.c).transform
      (change R) (change R) (change R) := by
  funext a b o
  fin_cases a <;> fin_cases b <;> fin_cases o <;>
    simp [tensor, change, Tensor.transform_apply, Tensor.structureConstants,
      OrthogonalLieAlgebras.R004480.c, Fin.sum_univ_three]

/-- Over every field of characteristic zero, the tensor rank is five. -/
theorem main (F : Type) [Field F] [CharZero F] : tensorRank (tensor F) = 5 := by
  rw [tensor_eq, tensorRank_transform_eq _ _ _ _ (change F) (change F) (change F)
    (change_mul_change F) (change_mul_change F) (change_mul_change F)]
  exact le_antisymm
    (OrthogonalLieAlgebras.R004480.rank_le F (isUnit_iff_ne_zero.mpr two_ne_zero))
    ((OrthogonalLieAlgebras.R004480.le_borderRank F).trans (borderRank_le_tensorRank _))

/-- Over the real numbers, the tensor rank is five. -/
theorem main_real : tensorRank (tensor ℝ) = 5 := main ℝ

end So3LieAlgebra.R005002
