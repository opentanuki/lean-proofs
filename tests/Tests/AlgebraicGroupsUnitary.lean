import OpenTanuki.AlgebraicGroups.Unitary
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Checks of the real forms of complex and quaternionic matrices and of the unitary, special
unitary, and compact symplectic groups, against values computed independently with sympy. The
matrices are given over `ℚ` and `ℚ[i]` and carried to `ℝ`. -/

namespace OpenTanuki.Tests

open Matrix OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The special unitary matrix `[[3/5, 4i/5], [4i/5, 3/5]]` over `ℚ[i]`. -/
private def zU : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0) :=
  !![⟨3 / 5, 0⟩, ⟨0, 4 / 5⟩; ⟨0, 4 / 5⟩, ⟨3 / 5, 0⟩]

/-- Its real form, computed with sympy. -/
private def gU : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℚ :=
  !![3 / 5, 0, 0, -4 / 5; 0, 3 / 5, -4 / 5, 0; 0, 4 / 5, 3 / 5, 0; 4 / 5, 0, 0, 3 / 5]

example : realForm zU = gU := by decide +kernel

example : complexPart gU = zU := by decide +kernel

example : gUᵀ * gU = 1 := by decide +kernel

example : gU * complexStructure 2 ℚ = complexStructure 2 ℚ * gU := by decide +kernel

example : (complexPart gU).det = 1 := by
  rw [Matrix.det_fin_two]
  decide +kernel

/-- The unitary matrix `diag(i, 1)`, of determinant `i`. -/
private def gV : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℚ :=
  !![0, 0, -1, 0; 0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1]

example : realForm (!![⟨0, 1⟩, 0; 0, 1] : Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0)) = gV := by
  decide +kernel

example : gVᵀ * gV = 1 ∧ gV * complexStructure 2 ℚ = complexStructure 2 ℚ * gV := by
  decide +kernel

example : (complexPart gV).det = ⟨0, 1⟩ := by
  rw [Matrix.det_fin_two]
  decide +kernel

/-- The real form of the traceless skew-Hermitian matrix `[[i, 1], [-1, -i]]`. -/
private def xZ : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℚ :=
  !![0, 1, -1, 0; -1, 0, 0, 1; 1, 0, 0, 1; 0, -1, -1, 0]

example : realForm (!![⟨0, 1⟩, 1; -1, ⟨0, -1⟩] :
    Matrix (Fin 2) (Fin 2) (QuadraticAlgebra ℚ (-1) 0)) = xZ := by
  decide +kernel

private theorem xZ_props : xZᵀ = -xZ ∧ xZ * complexStructure 2 ℚ = complexStructure 2 ℚ * xZ ∧
    (complexPart xZ).trace = 0 := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [Matrix.trace_fin_two]
  decide +kernel

/-- The real form of `diag(i, 0)`, whose complex trace is `i`. -/
private def yW : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℚ :=
  !![0, 0, -1, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0]

private theorem yW_props : yWᵀ = -yW ∧ yW * complexStructure 2 ℚ = complexStructure 2 ℚ * yW ∧
    (complexPart yW).trace = ⟨0, 1⟩ := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rw [Matrix.trace_fin_two]
  decide +kernel

private theorem map_transpose_q {m : ℕ} (M : Matrix (Fin m) (Fin m) ℚ) :
    (Mᵀ).map (Rat.castHom ℝ) = (M.map (Rat.castHom ℝ))ᵀ := rfl

/-- The real form of `[[i, 1], [-1, -i]]` lies in the Lie algebra of `SU(2)` over `ℝ`. -/
example : xZ.map (Rat.castHom ℝ) ∈ (specialUnitary.{0} 2).lieAlgebra ℝ := by
  obtain ⟨h1, h2, h3⟩ := xZ_props
  rw [mem_lieAlgebra_specialUnitary, mem_lieAlgebra_unitary]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rw [← map_transpose_q, h1]
    exact Matrix.map_neg _ (map_neg _) _
  · rw [← map_complexStructure (Rat.castHom ℝ)]
    have := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) h2
    simpa only [map_mul, RingHom.mapMatrix_apply] using this
  · rw [complexPart_map, ← AddMonoidHom.map_trace, h3, map_zero]

/-- The real form of `diag(i, 0)` lies in the Lie algebra of `U(2)` but not in that of `SU(2)`. -/
example : yW.map (Rat.castHom ℝ) ∈ (unitary.{0} 2).lieAlgebra ℝ ∧
    yW.map (Rat.castHom ℝ) ∉ (specialUnitary.{0} 2).lieAlgebra ℝ := by
  obtain ⟨h1, h2, h3⟩ := yW_props
  have hu : yW.map (Rat.castHom ℝ) ∈ (unitary.{0} 2).lieAlgebra ℝ := by
    rw [mem_lieAlgebra_unitary]
    refine ⟨?_, ?_⟩
    · rw [← map_transpose_q, h1]
      exact Matrix.map_neg _ (map_neg _) _
    · rw [← map_complexStructure (Rat.castHom ℝ)]
      have := congrArg (RingHom.mapMatrix (Rat.castHom ℝ)) h2
      simpa only [map_mul, RingHom.mapMatrix_apply] using this
  refine ⟨hu, fun h => ?_⟩
  have ht := ((mem_lieAlgebra_specialUnitary ℝ _).mp h).2
  rw [complexPart_map, ← AddMonoidHom.map_trace, h3] at ht
  have := congrArg QuadraticAlgebra.im ht
  simp at this

/-- The matrix of left multiplication by `1 + 2i + 3j + 4k` sends the coordinates of
`5 + 6i + 7j + 8k` to those of the product `-60 + 12i + 30j + 24k`. -/
example : quaternionLeftMatrix (⟨1, 2, 3, 4⟩ : Quaternion ℚ) *ᵥ ![5, 6, 7, 8] = ![-60, 12, 30, 24] := by
  decide +kernel

/-- The left multiplication by the unit quaternion `(1 + i + j + k)/2`, computed with sympy. -/
private def lq : Matrix (Fin (1 * 4)) (Fin (1 * 4)) ℚ :=
  !![1 / 2, -1 / 2, -1 / 2, -1 / 2; 1 / 2, 1 / 2, -1 / 2, 1 / 2; 1 / 2, 1 / 2, 1 / 2, -1 / 2;
    1 / 2, -1 / 2, 1 / 2, 1 / 2]

example : quaternionLeftMatrix (⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩ : Quaternion ℚ) = lq := by
  decide +kernel

example : lqᵀ * lq = 1 ∧ lq * quaternionRightBlock 1 (quaternionRightI ℚ) =
    quaternionRightBlock 1 (quaternionRightI ℚ) * lq ∧
    lq * quaternionRightBlock 1 (quaternionRightJ ℚ) =
      quaternionRightBlock 1 (quaternionRightJ ℚ) * lq := by
  decide +kernel

/-- Left multiplication by `2` is not orthogonal. -/
example : (quaternionLeftMatrix (⟨2, 0, 0, 0⟩ : Quaternion ℚ))ᵀ *
    quaternionLeftMatrix (⟨2, 0, 0, 0⟩ : Quaternion ℚ) = !![4, 0, 0, 0; 0, 4, 0, 0; 0, 0, 4, 0;
      0, 0, 0, 4] := by
  decide +kernel

/-- The Cayley transform of the real form of `i` is the real form of `-i`. -/
example : cayley (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ) = !![0, 1; -1, 0] := by
  have hinv : (1 + !![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) ℚ)⁻¹ = !![1 / 2, 1 / 2; -1 / 2, 1 / 2] :=
    Matrix.inv_eq_right_inv (by decide +kernel)
  rw [cayley, hinv]
  decide +kernel

end OpenTanuki.Tests
