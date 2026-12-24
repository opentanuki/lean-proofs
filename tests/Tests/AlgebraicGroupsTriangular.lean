import OpenTanuki.AlgebraicGroups.HeisenbergLie
import OpenTanuki.AlgebraicGroups.TriangularLie
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Checks of the Borel, unipotent, torus, and Heisenberg groups and of `B_n ∩ SL_n`, their Lie
algebras, and the identifications of the Lie algebras of the Heisenberg group, the unipotent group,
and `B_n ∩ SL_n` with the catalogue's records, against values computed independently with sympy. -/

namespace OpenTanuki.Tests

open Matrix OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup Catalogue

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The invertible matrix `A` with inverse `B`. -/
private def unitOf {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℚ) (h1 : A * B = 1) (h2 : B * A = 1) :
    GL (Fin m) ℚ := ⟨A, B, h1, h2⟩

example : unitOf !![1, 2; 0, 3] !![1, -2 / 3; 0, 1 / 3] (by decide +kernel) (by decide +kernel) ∈
    (borel.{0, 0} ℚ 2).points ℚ := by
  rw [mem_points_borel]
  decide +kernel

example : unitOf !![1, 0; 1, 1] !![1, 0; -1, 1] (by decide +kernel) (by decide +kernel) ∉
    (borel.{0, 0} ℚ 2).points ℚ := by
  rw [mem_points_borel]
  decide +kernel

example : unitOf !![1, 2; 0, 1] !![1, -2; 0, 1] (by decide +kernel) (by decide +kernel) ∈
    (unipotent.{0, 0} ℚ 2).points ℚ := by
  rw [mem_points_unipotent]
  decide +kernel

example : unitOf !![2, 0; 0, 3] !![1 / 2, 0; 0, 1 / 3] (by decide +kernel) (by decide +kernel) ∈
    (torus.{0, 0} ℚ 2).points ℚ := by
  rw [mem_points_torus]
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl

example : !![1, 2; 0, 3] ∈ (borel.{0, 0} ℚ 2).lieAlgebra ℚ := by
  rw [mem_lieAlgebra_borel]
  decide +kernel

example : !![0, 0; 1, 0] ∉ (borel.{0, 0} ℚ 2).lieAlgebra ℚ := by
  rw [mem_lieAlgebra_borel]
  decide +kernel

example : !![0, 2; 0, 0] ∈ (unipotent.{0, 0} ℚ 2).lieAlgebra ℚ := by
  rw [mem_lieAlgebra_unipotent]
  decide +kernel

example : !![1, 2; 0, 0] ∉ (unipotent.{0, 0} ℚ 2).lieAlgebra ℚ := by
  rw [mem_lieAlgebra_unipotent]
  decide +kernel

example : !![2, 0; 0, 3] ∈ (torus.{0, 0} ℚ 2).lieAlgebra ℚ := by
  rw [mem_lieAlgebra_torus]
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | rfl

/-- `[[1, 2, 3], [0, 1, 4], [0, 0, 1]]` is a Heisenberg matrix, with inverse
`[[1, -2, 5], [0, 1, -4], [0, 0, 1]]`. -/
example : unitOf !![1, 2, 3; 0, 1, 4; 0, 0, 1] !![1, -2, 5; 0, 1, -4; 0, 0, 1] (by decide +kernel)
    (by decide +kernel) ∈ (heisenberg.{0, 0} ℚ 1).points ℚ := by
  rw [mem_points_heisenberg]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [HeisenbergFree, unitOf]

example : unitOf !![1, 0, 0; 5, 1, 0; 0, 0, 1] !![1, 0, 0; -5, 1, 0; 0, 0, 1] (by decide +kernel)
    (by decide +kernel) ∉ (heisenberg.{0, 0} ℚ 1).points ℚ := by
  rw [mem_points_heisenberg]
  intro h
  have := h 1 0 (by simp [HeisenbergFree])
  simp [unitOf] at this

example : !![0, 1, 2; 0, 0, 3; 0, 0, 0] ∈ (heisenberg.{0, 0} ℚ 1).lieAlgebra ℚ := by
  rw [mem_lieAlgebra_heisenberg]
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp_all [HeisenbergFree]

/-- The basis `x_1, y_1, z` of `𝔥_3` sits at the matrix units `E_01`, `E_12`, `E_02`. -/
example : heisenbergPos 1 0 = (0, 1) ∧ heisenbergPos 1 1 = (1, 2) ∧ heisenbergPos 1 2 = (0, 2) := by
  decide +kernel

/-- `[x_1, y_1] = z` in `𝔥_3`, through the identification with the Lie algebra of the Heisenberg
group, is `E_02`. -/
example : ((heisenbergLieEquiv 1 ℚ
    ⁅HeisenbergLieAlgebras.basis 1 ℚ 0, HeisenbergLieAlgebras.basis 1 ℚ 1⁆ :
      (heisenberg.{0, 0} ℚ 1).lieAlgebra ℚ) : Matrix (Fin (1 + 2)) (Fin (1 + 2)) ℚ) =
        !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
  rw [LieEquiv.map_lie, lieAlgebra_lie_coe, heisenbergLieEquiv_basis, heisenbergLieEquiv_basis]
  decide +kernel

/-- `[E_01, E_12] = E_02` in `𝔫_3`, through the identification with the Lie algebra of `U_3`: the
basis of `𝔫_3` is `E_01, E_02, E_12`. -/
example : ((unipotentLieEquiv 3 ℚ
    ⁅TriangularLieAlgebras.basis 3 true ℚ ⟨0, by decide⟩,
      TriangularLieAlgebras.basis 3 true ℚ ⟨2, by decide⟩⁆ :
      (unipotent.{0, 0} ℚ 3).lieAlgebra ℚ) : Matrix (Fin 3) (Fin 3) ℚ) =
        !![0, 0, 1; 0, 0, 0; 0, 0, 0] := by
  rw [LieEquiv.map_lie, lieAlgebra_lie_coe, unipotentLieEquiv_basis, unipotentLieEquiv_basis]
  decide +kernel

/-- `[H, E] = 2E` in `𝔟_2` for `E = E_01` and `H = E_00 - E_11`, through the identification with
the Lie algebra of `B_2 ∩ SL_2`. -/
example : ((borelSpecialLinearLieEquiv 2 ℚ
    ⁅TriangularLieAlgebras.basis 2 false ℚ ⟨1, by decide⟩,
      TriangularLieAlgebras.basis 2 false ℚ ⟨0, by decide⟩⁆ :
      (borelSpecialLinear.{0, 0} ℚ 2).lieAlgebra ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
        !![0, 2; 0, 0] := by
  rw [LieEquiv.map_lie, lieAlgebra_lie_coe, borelSpecialLinearLieEquiv_basis,
    borelSpecialLinearLieEquiv_basis]
  decide +kernel

/-- The basis of `𝔟_3` ends with `E_00 - E_11` and `E_11 - E_22`. -/
example : (((borelSpecialLinearLieEquiv 3 ℚ
    (TriangularLieAlgebras.basis 3 false ℚ ⟨4, by decide⟩) :
    (borelSpecialLinear.{0, 0} ℚ 3).lieAlgebra ℚ) : Matrix (Fin 3) (Fin 3) ℚ)) =
      !![0, 0, 0; 0, 1, 0; 0, 0, -1] := by
  rw [borelSpecialLinearLieEquiv_basis]
  decide +kernel

/-- `[[2, 1], [0, 1/2]]` lies in `B_2 ∩ SL_2`, and `diag(2, 1)` lies in `B_2` but not in
`B_2 ∩ SL_2`. -/
example : unitOf !![2, 1; 0, 1 / 2] !![1 / 2, -1; 0, 2] (by decide +kernel) (by decide +kernel) ∈
    (borelSpecialLinear.{0, 0} ℚ 2).points ℚ := by
  rw [mem_points_borelSpecialLinear, Matrix.det_fin_two]
  exact ⟨by decide +kernel, by decide +kernel⟩

example : unitOf !![2, 0; 0, 1] !![1 / 2, 0; 0, 1] (by decide +kernel) (by decide +kernel) ∉
    (borelSpecialLinear.{0, 0} ℚ 2).points ℚ := by
  rw [mem_points_borelSpecialLinear, Matrix.det_fin_two]
  rintro ⟨-, h⟩
  revert h
  decide +kernel

/-- `diag(1, -1)` lies in the Lie algebra of `B_2 ∩ SL_2`, and `E_00` lies in that of `B_2` but not
in that of `B_2 ∩ SL_2`. -/
example : !![1, 0; 0, -1] ∈ (borelSpecialLinear.{0, 0} ℚ 2).lieAlgebra ℚ := by
  rw [mem_lieAlgebra_borelSpecialLinear, Matrix.trace_fin_two]
  exact ⟨by decide +kernel, by decide +kernel⟩

example : !![1, 0; 0, 0] ∉ (borelSpecialLinear.{0, 0} ℚ 2).lieAlgebra ℚ := by
  rw [mem_lieAlgebra_borelSpecialLinear, Matrix.trace_fin_two]
  rintro ⟨-, h⟩
  revert h
  decide +kernel

end OpenTanuki.Tests
