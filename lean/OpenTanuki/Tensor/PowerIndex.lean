import OpenTanuki.Tensor.Power
import Mathlib.Data.Fin.Tuple.Basic

/-! The coordinates of a Kronecker power are words. Its coefficient on three
words is the product of the coefficients at corresponding letters. -/

namespace OpenTanuki.Tensor

variable {R : Type*} [CommRing R] {m n k : ℕ}

/-- The word index obtained by adjoining the last letter at each Kronecker step. -/
def powerIndex (d : ℕ) : (N : ℕ) → Fin (d ^ N) ≃ (Fin N → Fin d)
  | 0 => by
    letI : Unique (Fin 0 → Fin d) := ⟨⟨fun i => i.elim0⟩, fun _ => funext fun i => i.elim0⟩
    exact Equiv.ofUnique (Fin 1) (Fin 0 → Fin d)
  | N + 1 => finProdFinEquiv.symm.trans <|
    ((powerIndex d N).prodCongr (Equiv.refl (Fin d))).trans <|
      (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ => Fin d)

@[simp] theorem powerIndex_symm_apply_succ {d N : ℕ} (w : Fin (N + 1) → Fin d) :
    (powerIndex d (N + 1)).symm w =
      finProdFinEquiv ((powerIndex d N).symm (Fin.init w), w (Fin.last N)) := rfl

/-- The coefficients of a Kronecker power are products over the word positions. -/
theorem kronPow_apply_powerIndex_symm (T : Tensor m n k R) (N : ℕ)
    (x : Fin N → Fin m) (y : Fin N → Fin n) (z : Fin N → Fin k) :
    T.kronPow N ((powerIndex m N).symm x) ((powerIndex n N).symm y) ((powerIndex k N).symm z) =
      ∏ j, T (x j) (y j) (z j) := by
  induction N with
  | zero =>
    let i : Fin 1 := (powerIndex m 0).symm x
    let j : Fin 1 := (powerIndex n 0).symm y
    let o : Fin 1 := (powerIndex k 0).symm z
    rw [Fin.prod_univ_zero]
    change (if i = j ∧ j = o then (1 : R) else 0) = 1
    exact ite_eq_left (And.intro (Subsingleton.elim i j) (Subsingleton.elim j o))
  | succ N ih =>
    simp only [kronPow_succ, powerIndex_symm_apply_succ, kron_apply, ih, Fin.prod_univ_castSucc, Fin.init]

end OpenTanuki.Tensor
