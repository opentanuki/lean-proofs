import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Algebra.CharP.Frobenius

/-! O000737 (Unitary groups over finite fields). For the field `𝔽_{q^2}` with the automorphism
`x̄ := x^q`, the group `U_n(q)` consists of the `n × n` matrices `A` over `𝔽_{q^2}` with
`Āᵀ A = I`. In Lean the condition is stated for a field `K` with a ring endomorphism `σ` as
`(A.map σ)ᵀ * A = 1`, and the record's group is the one for `K := GaloisField p (2f)`, the field
with `q^2` elements for `q = p^f`, and `σ` the `f`-th power of the Frobenius `x ↦ x^p`. -/

namespace Catalogue

open Matrix

/-- The matrices `A ∈ GL_n(K)` with `(A.map σ)ᵀ * A = 1`, the unitary group of the Hermitian form
`(u, v) ↦ σ(u)ᵀ v` when `σ` is an automorphism of order two. -/
def UnitaryGroupsOverFiniteFields.unitary (n : ℕ) (K : Type*) [Field K] (σ : K →+* K) :
    Subgroup (GL (Fin n) K) where
  carrier := {A | (A.val.map σ)ᵀ * A.val = 1}
  one_mem' := by simp
  mul_mem' := fun {A B} hA hB => by
    simp only [Set.mem_ofPred_eq, Units.val_mul, Matrix.map_mul, Matrix.transpose_mul] at hA hB ⊢
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc (A.val.map σ)ᵀ, hA, Matrix.one_mul, hB]
  inv_mem' := fun {A} hA => by
    simp only [Set.mem_ofPred_eq] at hA ⊢
    have h1 : (A.val.map σ)ᵀ = (A⁻¹).val := by
      calc (A.val.map σ)ᵀ = (A.val.map σ)ᵀ * (A.val * (A⁻¹).val) := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.mul_one]
        _ = (A⁻¹).val := by rw [← Matrix.mul_assoc, hA, Matrix.one_mul]
    have h2 : (A.val.map σ)ᵀ * ((A⁻¹).val.map σ)ᵀ = 1 := by
      rw [← Matrix.transpose_mul, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
        Matrix.map_one _ (map_zero σ) (map_one σ), Matrix.transpose_one]
    rw [h1] at h2
    have h3 : ((A⁻¹).val.map σ)ᵀ = A.val := by
      calc ((A⁻¹).val.map σ)ᵀ = (A.val * (A⁻¹).val) * ((A⁻¹).val.map σ)ᵀ := by
            rw [← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mul]
        _ = A.val := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
    rw [h3, ← Units.val_mul, mul_inv_cancel, Units.val_one]

/-- The unitary group `U_n(q)` for `q = p^f`: the matrices `A` over the field `GaloisField p (2f)`
with `q^2` elements with `Āᵀ A = I`, where `x̄ := x^q`. -/
abbrev UnitaryGroupsOverFiniteFields (n p f : ℕ) [Fact p.Prime] : Type :=
  ↥(UnitaryGroupsOverFiniteFields.unitary n (GaloisField p (2 * f))
    (iterateFrobenius (GaloisField p (2 * f)) p f))

end Catalogue
