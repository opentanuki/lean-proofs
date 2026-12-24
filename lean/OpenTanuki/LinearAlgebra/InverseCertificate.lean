import Mathlib.LinearAlgebra.Matrix.ToLin

/-! A pair of matrices whose products in both orders are the identity certifies an explicit
linear equivalence of the coordinate spaces. -/

namespace OpenTanuki

open scoped Matrix

/-- A proposed coordinate change, with a matrix for each direction. -/
structure MatrixInverseCert (R : Type*) (m n : ℕ) where
  forward : Matrix (Fin n) (Fin m) R
  inverse : Matrix (Fin m) (Fin n) R

namespace MatrixInverseCert

variable {R : Type*} [CommSemiring R] {m n : ℕ} (c : MatrixInverseCert R m n)

/-- Multiply both matrix pairs and compare with their respective identities. -/
def check [DecidableEq R] : Bool :=
  decide (c.forward * c.inverse = 1 ∧ c.inverse * c.forward = 1)

/-- Acceptance is equivalent to the two inverse identities. -/
theorem check_iff [DecidableEq R] :
    c.check = true ↔ c.forward * c.inverse = 1 ∧ c.inverse * c.forward = 1 := by
  simp only [check, decide_eq_true_eq]

/-- The forward and inverse matrices of an accepted certificate are mutually inverse linear maps. -/
def linearEquiv [DecidableEq R] (h : c.check = true) : (Fin m → R) ≃ₗ[R] (Fin n → R) :=
  LinearEquiv.ofLinearMap c.forward.mulVecLin c.inverse.mulVecLin
    (LinearMap.ext fun v => by
      change c.forward *ᵥ (c.inverse *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, (c.check_iff.mp h).1, Matrix.one_mulVec])
    (LinearMap.ext fun v => by
      change c.inverse *ᵥ (c.forward *ᵥ v) = v
      rw [Matrix.mulVec_mulVec, (c.check_iff.mp h).2, Matrix.one_mulVec])

@[simp] theorem linearEquiv_apply [DecidableEq R] (h : c.check = true) (v : Fin m → R) :
    c.linearEquiv h v = c.forward *ᵥ v := rfl

@[simp] theorem linearEquiv_symm_apply [DecidableEq R] (h : c.check = true) (v : Fin n → R) :
    (c.linearEquiv h).symm v = c.inverse *ᵥ v := rfl

end MatrixInverseCert

end OpenTanuki
