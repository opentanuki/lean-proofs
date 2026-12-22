import OpenTanuki.Tensor.Kronecker

/-! Kronecker powers with the scalar unit as the zeroth power. Rank upper bounds
and ring homomorphisms commute with these powers. -/

namespace OpenTanuki

variable {R S : Type*} [CommRing R] [CommRing S] {m n k r : ℕ}

namespace Tensor

/-- The `N`-fold Kronecker product of `T`. -/
def kronPow (T : Tensor m n k R) : (N : ℕ) → Tensor (m ^ N) (n ^ N) (k ^ N) R
  | 0 => unit 1
  | N + 1 => (T.kronPow N).kron T

@[simp] theorem kronPow_zero (T : Tensor m n k R) : T.kronPow 0 = unit 1 := rfl

@[simp] theorem kronPow_succ (T : Tensor m n k R) (N : ℕ) :
    T.kronPow (N + 1) = (T.kronPow N).kron T := rfl

/-- A coefficient ring homomorphism commutes with taking Kronecker powers. -/
theorem kronPow_map (f : R →+* S) (T : Tensor m n k R) (N : ℕ) :
    (fun i j o => f (T.kronPow N i j o)) = kronPow (fun i j o => f (T i j o)) N := by
  induction N with
  | zero => funext i j o; simp [unit, apply_ite f]
  | succ N ih =>
    funext i j o
    simp only [kronPow_succ, kron, map_mul]
    exact congrArg₂ (· * ·) (congrFun (congrFun (congrFun ih _) _) _) rfl

end Tensor

namespace Decomposition

/-- A decomposition with `r` terms gives one with `r ^ N` terms for the `N`-th power. -/
def kronPow {T : Tensor m n k R} (d : Decomposition T r) :
    (N : ℕ) → Decomposition (T.kronPow N) (r ^ N)
  | 0 => unit 1
  | N + 1 => (d.kronPow N).kron d

end Decomposition

theorem tensorRank_kronPow_le (T : Tensor m n k R) (N : ℕ) :
    tensorRank (T.kronPow N) ≤ tensorRank T ^ N := by
  obtain ⟨d⟩ := hasDecomposition_tensorRank T
  exact tensorRank_le (d.kronPow N)

end OpenTanuki
