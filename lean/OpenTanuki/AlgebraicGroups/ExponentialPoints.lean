import OpenTanuki.AlgebraicGroups.Exponential
import OpenTanuki.AlgebraicGroups.Triangular

/-! The truncated exponential of an element of the Lie algebra is a point of the group, for the
unipotent group and for isometry groups of bilinear forms.

A strictly upper triangular matrix `X` has an upper unitriangular exponential `exp_N(X)` for every
`N ≥ 1`, so the exponential of an element of the Lie algebra of the unipotent group is a point of
the unipotent group. Let `B` be the matrix of a bilinear form and `X` a matrix skew-adjoint for
`B`, `Xᵀ B = -B X`, with `X^a = 0`. Then `exp_N(X)ᵀ B exp_N(X) = B` whenever `N ≥ 2a - 1` and
`(N - 1)!` is a unit, so the exponential of a nilpotent element of the Lie algebra of the isometry
group of `B` is a point of that group, with inverse `exp_N(-X)`. -/

namespace OpenTanuki.AlgebraicGroups

open Matrix
open scoped Nat

universe u v

namespace MatrixAlgGroup

variable {S : Type*} [CommRing S] {n : ℕ}

/-- The product of a strictly upper triangular matrix and an upper triangular matrix is strictly
upper triangular. -/
theorem strictUpper_mul {X Y : Matrix (Fin n) (Fin n) S} (hX : ∀ i j, j ≤ i → X i j = 0)
    (hY : Y.BlockTriangular id) : ∀ i j, j ≤ i → (X * Y) i j = 0 := by
  intro i j hji
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun k _ => ?_
  rcases le_or_gt k i with hki | hik
  · rw [hX i k hki, zero_mul]
  · rw [hY (show id j < id k from lt_of_le_of_lt hji hik), mul_zero]

/-- The positive powers of a strictly upper triangular matrix are strictly upper triangular. -/
theorem strictUpper_pow {X : Matrix (Fin n) (Fin n) S} (hX : ∀ i j, j ≤ i → X i j = 0) :
    ∀ k, 0 < k → ∀ i j, j ≤ i → (X ^ k) i j = 0 := by
  have hupper : ∀ k, (X ^ k).BlockTriangular id := by
    intro k
    induction k with
    | zero => rw [pow_zero]; exact Matrix.blockTriangular_one
    | succ k ih =>
      rw [pow_succ']
      exact Matrix.BlockTriangular.mul (fun i j hij => hX i j (le_of_lt hij)) ih
  intro k hk
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [zero_add, pow_succ']
  exact strictUpper_mul hX (hupper k)

/-- The truncated exponential of a strictly upper triangular matrix is upper unitriangular. -/
theorem expTrunc_unitriangular {X : Matrix (Fin n) (Fin n) S} (hX : ∀ i j, j ≤ i → X i j = 0)
    {N : ℕ} (hN : 0 < N) :
    (expTrunc S N X).BlockTriangular id ∧ ∀ i, expTrunc S N X i i = 1 := by
  have hk : ∀ i j, j ≤ i → expTrunc S N X i j =
      Ring.inverse ((0 ! : ℕ) : S) * (1 : Matrix (Fin n) (Fin n) S) i j := by
    intro i j hji
    rw [expTrunc, Matrix.sum_apply, Finset.sum_eq_single 0]
    · rw [pow_zero, Matrix.smul_apply, smul_eq_mul]
    · intro k _ hk0
      rw [Matrix.smul_apply, strictUpper_pow hX k (Nat.pos_of_ne_zero hk0) i j hji, smul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr hN) h
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · have hji : j < i := hij
    rw [hk i j (le_of_lt hji), Matrix.one_apply_ne (ne_of_lt hji).symm, mul_zero]
  · rw [hk i i le_rfl, Matrix.one_apply_eq, mul_one, Nat.factorial_zero, Nat.cast_one,
      Ring.inverse_one]

variable (R : Type u) [CommRing R] {S : Type v} [CommRing S] [Algebra R S]

/-- The truncated exponential of an element of the Lie algebra of the unipotent group, a strictly
upper triangular matrix, is a point of the unipotent group, for every `N ≥ 1`. -/
theorem exists_mem_points_unipotent_expTrunc {X : Matrix (Fin n) (Fin n) S}
    (hX : X ∈ (unipotent.{u, v} R n).lieAlgebra S) {N : ℕ} (hN : 0 < N) :
    ∃ g ∈ (unipotent.{u, v} R n).points S, g.val = expTrunc S N X := by
  rw [mem_lieAlgebra_unipotent] at hX
  have hs : ∀ i j, j ≤ i → X i j = 0 := fun i j hji =>
    (hji.lt_or_eq).elim (fun h => hX.1 h) (fun h => h ▸ hX.2 i)
  obtain ⟨ht, hd⟩ := expTrunc_unitriangular hs hN
  have hdet : (expTrunc S N X).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular ht]
    simp [hd]
  have hu : IsUnit (expTrunc S N X) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [hdet]; exact isUnit_one)
  exact ⟨hu.unit, (mem_points_unipotent R S hu.unit).mpr ⟨ht, hd⟩, rfl⟩

omit [Algebra R S] in
/-- The truncated exponential of a nilpotent matrix `X` skew-adjoint for `B` is an isometry of
`B`: `exp_N(X)ᵀ B exp_N(X) = B`, when `X^a = 0`, `N ≥ 2a - 1`, and `(N - 1)!` is a unit. -/
theorem expTrunc_transpose_mul_mul {B X : Matrix (Fin n) (Fin n) S} (hX : B.IsSkewAdjoint X)
    {a N : ℕ} (ha : X ^ a = 0) (hN : a + a ≤ N + 1) (hu : IsUnit ((N - 1)! : S)) :
    (expTrunc S N X)ᵀ * B * expTrunc S N X = B := by
  have hpow : ∀ k, (Xᵀ) ^ k * B = B * (-X) ^ k := by
    intro k
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.one_mul, Matrix.mul_one]
    | succ k ih =>
      have hX' : Xᵀ * B = B * -X := hX
      rw [pow_succ, Matrix.mul_assoc, hX', ← Matrix.mul_assoc, ih, Matrix.mul_assoc, ← pow_succ]
  have htr : (expTrunc S N X)ᵀ = expTrunc S N Xᵀ := by
    simp only [expTrunc, Matrix.transpose_sum, Matrix.transpose_smul, Matrix.transpose_pow]
  have hcomm : expTrunc S N Xᵀ * B = B * expTrunc S N (-X) := by
    simp only [expTrunc, Finset.sum_mul, Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, hpow]
  have hinv : expTrunc S N (-X) * expTrunc S N X = 1 := by
    have h := expTrunc_mul_expTrunc_neg (R := S) (X := -X) (a := a)
      (by rw [neg_pow, ha, mul_zero]) hN hu
    rwa [neg_neg] at h
  rw [htr, hcomm, Matrix.mul_assoc, hinv, Matrix.mul_one]

/-- The truncated exponential of a nilpotent element `X` of the Lie algebra of the isometry group
of `B` is a point of that group, with inverse `exp_N(-X)`, when `X^a = 0`, `N ≥ 2a - 1`, and
`(N - 1)!` is a unit. -/
theorem exists_mem_points_formIsometry_expTrunc (B : Matrix (Fin n) (Fin n) R)
    {X : Matrix (Fin n) (Fin n) S} (hX : X ∈ (formIsometry.{u, v} B).lieAlgebra S) {a N : ℕ}
    (ha : X ^ a = 0) (hN : a + a ≤ N + 1) (hu : IsUnit ((N - 1)! : S)) :
    ∃ g ∈ (formIsometry.{u, v} B).points S, g.val = expTrunc S N X := by
  rw [lieAlgebra_formIsometry, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule] at hX
  have h1 : expTrunc S N X * expTrunc S N (-X) = 1 := expTrunc_mul_expTrunc_neg ha hN hu
  have h2 : expTrunc S N (-X) * expTrunc S N X = 1 := by
    have h := expTrunc_mul_expTrunc_neg (R := S) (X := -X) (a := a)
      (by rw [neg_pow, ha, mul_zero]) hN hu
    rwa [neg_neg] at h
  refine ⟨⟨expTrunc S N X, expTrunc S N (-X), h1, h2⟩, ?_, rfl⟩
  rw [mem_points_formIsometry]
  exact expTrunc_transpose_mul_mul hX ha hN hu

end MatrixAlgGroup

end OpenTanuki.AlgebraicGroups
