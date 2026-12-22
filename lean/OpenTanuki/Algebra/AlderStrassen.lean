import OpenTanuki.Algebra.MaximalIdeals
import OpenTanuki.Algebra.RadicalRank
import OpenTanuki.Algebra.SimpleRank

/-! The multiplication rank of a finite-dimensional associative algebra is at least
twice its dimension minus the number of its maximal two-sided ideals. -/

namespace OpenTanuki

open Finset Module

universe u

variable (F : Type*) [Field F]

private def algEquivPiFinSucc {n : ℕ} (A : Fin (n + 1) → Type u) [∀ i, Ring (A i)]
    [∀ i, Algebra F (A i)] : (∀ i, A i) ≃ₐ[F] A 0 × (∀ i : Fin n, A i.succ) where
  toFun x := (x 0, Fin.tail x)
  invFun x := Fin.cons x.1 x.2
  left_inv x := Fin.cons_self_tail x
  right_inv x := Prod.ext (Fin.cons_zero x.1 x.2) (Fin.tail_cons x.1 x.2)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The contributions of finitely many simple factors add in the Alder–Strassen bound. -/
theorem sum_simple_algebraRank_le {n : ℕ} (A : Fin n → Type u) [∀ i, Ring (A i)]
    [∀ i, Algebra F (A i)] [∀ i, Module.Finite F (A i)] [∀ i, IsSimpleRing (A i)] :
    (∑ i, (2 * finrank F (A i) - 1)) ≤ algebraRank F (∀ i, A i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    let e := algEquivPiFinSucc F A
    rw [Fin.sum_univ_succ, ← algebraRank_congr e.toLinearEquiv (map_mul e)]
    have ha := algebraRank_prod_simple_add_le F (∀ i : Fin n, A i.succ) (A := A 0)
    have hb := ih (fun i : Fin n => A i.succ)
    simpa only [add_comm] using (Nat.add_le_add_right hb (2 * finrank F (A 0) - 1)).trans ha

private theorem finite_and_alderStrassen_of_semisimple (A : Type u) [Ring A] [Algebra F A]
    [Module.Finite F A] [IsSemisimpleRing A] :
    Finite (MaximalTwoSidedIdeal A) ∧
      2 * finrank F A - Nat.card (MaximalTwoSidedIdeal A) ≤ algebraRank F A := by
  classical
  obtain ⟨n, D, d, _, _, _, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite F A
  let S (i : Fin n) := Matrix (Fin (d i)) (Fin (d i)) (D i)
  let dimNonzero (i : Fin n) : NeZero (d i) := hd i
  let E := e.toRingEquiv.mapTwoSidedIdeal
  let eq := E.toEquiv.subtypeEquiv (fun I => (E.isCoatom_iff I).symm)
  let equiv := (maximalTwoSidedIdealPiEquiv S).trans eq.symm
  have hn : Nat.card (MaximalTwoSidedIdeal A) = n := by
    rw [← Nat.card_congr equiv, Nat.card_fin]
  refine ⟨Finite.of_equiv (Fin n) equiv, ?_⟩
  rw [hn, e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype,
    ← algebraRank_congr e.toLinearEquiv (map_mul e)]
  have hp (i : Fin n) : 1 ≤ 2 * finrank F (S i) := by
    have h := Module.finrank_pos (R := F) (M := S i)
    omega
  have hs := sum_simple_algebraRank_le F S
  rw [Finset.sum_tsub_distrib univ (fun i _ => hp i), ← Finset.mul_sum] at hs
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using hs

variable (A : Type u) [Ring A] [Algebra F A] [Module.Finite F A]

private theorem finite_and_alderStrassen : Finite (MaximalTwoSidedIdeal A) ∧
    2 * finrank F A - Nat.card (MaximalTwoSidedIdeal A) ≤ algebraRank F A := by
  have : IsArtinianRing A := isArtinian_of_tower F (inferInstance : IsArtinian F A)
  let I := Ring.jacobson A
  have hI : IsNilpotent I := IsSemiprimaryRing.isNilpotent
  let e := maximalTwoSidedIdealQuotientEquiv I hI
  obtain ⟨hfin, hr⟩ := finite_and_alderStrassen_of_semisimple F (A ⧸ I)
  refine ⟨Finite.of_equiv _ e, ?_⟩
  have he := Nat.card_congr e
  have hdim := (I.restrictScalars F).finrank_quotient_add_finrank
  change finrank F (A ⧸ I) + finrank F (I.restrictScalars F) = finrank F A at hdim
  have hq := algebraRank_quotient_add_two_finrank_le F I hI
  omega

/-- A finite-dimensional associative algebra has finitely many maximal two-sided ideals. -/
theorem finite_maximalTwoSidedIdeal (F : Type*) [Field F] (A : Type u) [Ring A] [Algebra F A]
    [Module.Finite F A] : Finite (MaximalTwoSidedIdeal A) :=
  (finite_and_alderStrassen F A).1

/-- The Alder–Strassen lower bound for multiplication rank. -/
theorem algebraRank_alderStrassen :
    2 * finrank F A - Nat.card (MaximalTwoSidedIdeal A) ≤ algebraRank F A :=
  (finite_and_alderStrassen F A).2

/-- A finite-dimensional simple algebra has multiplication rank at least twice its dimension minus one. -/
theorem algebraRank_alderStrassen_simple [IsSimpleRing A] :
    2 * finrank F A - 1 ≤ algebraRank F A := by
  simpa only [natCard_maximalTwoSidedIdeal_simple] using algebraRank_alderStrassen F A

end OpenTanuki
