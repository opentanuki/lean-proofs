import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Finiteness.Basic

/-! The degree filtration obtained by adjoining one element to a generating subspace of an
algebra. A polynomial relation of degree at most `e` over the filtered algebra gives a shifted
subspace of the kernel of evaluation. This gives the Hilbert-function bound for a hypersurface
cut, and a factor of at most two for a quadratic relation. -/

namespace OpenTanuki

open Finset
open scoped Pointwise Polynomial

variable {F K : Type*} [Field F] [CommRing K] [Algebra F K]

/-- Polynomials in one additional variable of degree at most `t` for the filtration generated
by `V` and that variable. Their coefficient of degree `i ≤ t` belongs to `V ^ (t - i)`. -/
def filteredPolynomial (V : Submodule F K) (t : ℕ) : Submodule F K[X] where
  carrier := {p | ∀ i, p.coeff i ∈ if i ≤ t then V ^ (t - i) else ⊥}
  zero_mem' := by exact fun i => by rw [Polynomial.coeff_zero]; exact Submodule.zero_mem _
  add_mem' {p q} hp hq i := by
    rw [Polynomial.coeff_add]
    exact Submodule.add_mem _ (hp i) (hq i)
  smul_mem' c p hp i := by
    rw [Polynomial.coeff_smul]
    exact Submodule.smul_mem _ c (hp i)

theorem filteredPolynomial_mul {V : Submodule F K} {t u : ℕ} {p q : K[X]}
    (hp : p ∈ filteredPolynomial V t) (hq : q ∈ filteredPolynomial V u) :
    p * q ∈ filteredPolynomial V (t + u) := by
  intro i
  rw [Polynomial.coeff_mul]
  apply Submodule.sum_mem
  intro j hj
  have heq := Finset.mem_antidiagonal.mp hj
  have hpj := hp j.1
  have hqj := hq j.2
  by_cases h₁ : j.1 ≤ t
  · by_cases h₂ : j.2 ≤ u
    · have hi : i ≤ t + u := by omega
      simp only [h₁, h₂, hi, ↓reduceIte] at hpj hqj ⊢
      have hshift : t + u - i = (t - j.1) + (u - j.2) := by omega
      rw [hshift, pow_add]
      exact Submodule.mul_mem_mul hpj hqj
    · simp only [h₂, ↓reduceIte, Submodule.mem_bot] at hqj
      rw [hqj, mul_zero]
      exact Submodule.zero_mem _
  · simp only [h₁, ↓reduceIte, Submodule.mem_bot] at hpj
    rw [hpj, zero_mul]
    exact Submodule.zero_mem _

theorem monomial_mem_filteredPolynomial {V : Submodule F K} {t i : ℕ} (hi : i ≤ t)
    {v : K} (hv : v ∈ V ^ (t - i)) : Polynomial.monomial i v ∈ filteredPolynomial V t := by
  intro j
  rw [Polynomial.coeff_monomial]
  by_cases hji : i = j
  · subst j
    simpa only [↓reduceIte, hi] using hv
  · simp only [hji, ↓reduceIte]
    exact Submodule.zero_mem _

private noncomputable def filteredPolynomialEquiv (V : Submodule F K) (t : ℕ) :
    filteredPolynomial V t ≃ₗ[F] (∀ i : Fin (t + 1), ↥(V ^ (t - i.val))) := by
  classical
  let c (i : Fin (t + 1)) : filteredPolynomial V t →ₗ[F] (V ^ (t - i.val) : Submodule F K) :=
    (((Polynomial.lcoeff K i.val).restrictScalars F).domRestrict _).codRestrict _ fun p => by
      have hp := p.property i.val
      simp only [Nat.le_of_lt_succ i.isLt, ↓reduceIte] at hp
      exact hp
  refine LinearEquiv.ofBijective (LinearMap.pi c) ⟨?_, ?_⟩
  · intro p q hpq
    apply Subtype.ext
    ext i
    by_cases hi : i ≤ t
    · exact congrArg (fun v : ∀ j : Fin (t + 1), ↥(V ^ (t - j.val)) =>
        (v ⟨i, Nat.lt_succ_of_le hi⟩).val) hpq
    · have hp := p.property i
      have hq := q.property i
      simp only [hi, ↓reduceIte, Submodule.mem_bot] at hp hq
      exact hp.trans hq.symm
  · intro v
    let p := Polynomial.ofFn (t + 1) (fun i => (v i).val)
    have hp : p ∈ filteredPolynomial V t := by
      intro i
      by_cases hi : i ≤ t
      · rw [show p.coeff i = (v ⟨i, Nat.lt_succ_of_le hi⟩).val from
          Polynomial.ofFn_coeff_eq_val_of_lt _ _]
        simpa only [hi, ↓reduceIte] using (v ⟨i, Nat.lt_succ_of_le hi⟩).property
      · rw [show p.coeff i = 0 from Polynomial.ofFn_coeff_eq_zero_of_ge _ (by omega)]
        exact Submodule.zero_mem _
    refine ⟨⟨p, hp⟩, ?_⟩
    funext i
    exact Subtype.ext (Polynomial.ofFn_coeff_eq_val_of_lt _ i.isLt)

instance (V : Submodule F K) (t : ℕ) [∀ a : ℕ, Module.Finite F (V ^ a : Submodule F K)] :
    Module.Finite F (filteredPolynomial V t) :=
  Module.Finite.of_surjective (filteredPolynomialEquiv V t).symm.toLinearMap
    (filteredPolynomialEquiv V t).symm.surjective

private theorem filteredPolynomial_finrank (V : Submodule F K)
    [∀ a : ℕ, Module.Finite F (V ^ a : Submodule F K)] (t : ℕ) :
    Module.finrank F (filteredPolynomial V t) =
      ∑ i : Fin (t + 1), Module.finrank F (V ^ (t - i.val) : Submodule F K) := by
  rw [(filteredPolynomialEquiv V t).finrank_eq, Module.finrank_pi_fintype]

private theorem filteredPolynomial_finrank_succ (V : Submodule F K)
    [∀ a : ℕ, Module.Finite F (V ^ a : Submodule F K)] (t : ℕ) :
    Module.finrank F (filteredPolynomial V (t + 1)) =
      Module.finrank F (V ^ (t + 1) : Submodule F K) +
        Module.finrank F (filteredPolynomial V t) := by
  rw [filteredPolynomial_finrank, filteredPolynomial_finrank, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.sub_zero, Fin.val_succ]
  congr 1
  apply sum_congr rfl
  intro i _
  exact congrArg (fun a : ℕ => Module.finrank F (V ^ a : Submodule F K)) (by omega)

private noncomputable def evalLinear (w : K) : K[X] →ₗ[F] K :=
  ((Polynomial.aeval (R := K) w).toLinearMap).restrictScalars F

private theorem pow_sup_span_le_eval (V : Submodule F K) (w : K) (t : ℕ) :
    (V ⊔ Submodule.span F {w}) ^ t ≤ (filteredPolynomial V t).map (evalLinear w) := by
  have hV : V ≤ (filteredPolynomial V 1).map (evalLinear w) := by
    intro v hv
    have hm : Polynomial.monomial 0 v ∈ filteredPolynomial V 1 :=
      monomial_mem_filteredPolynomial (Nat.zero_le _) (by simpa only [Nat.sub_zero, pow_one] using hv)
    exact Submodule.mem_map.mpr ⟨_, hm, by simp [evalLinear, Polynomial.monomial_zero_left]⟩
  have hw : w ∈ (filteredPolynomial V 1).map (evalLinear w) := by
    have hm : Polynomial.monomial 1 (1 : K) ∈ filteredPolynomial V 1 :=
      monomial_mem_filteredPolynomial le_rfl (by
        rw [Nat.sub_self, pow_zero]
        exact Submodule.one_le.mp le_rfl)
    exact Submodule.mem_map.mpr ⟨_, hm, by simp [evalLinear, Polynomial.monomial_one_one_eq_X]⟩
  induction t with
  | zero =>
    rw [pow_zero, Submodule.one_le]
    have hm : Polynomial.monomial 0 (1 : K) ∈ filteredPolynomial V 0 :=
      monomial_mem_filteredPolynomial le_rfl (by
        rw [Nat.sub_self, pow_zero]
        exact Submodule.one_le.mp le_rfl)
    exact Submodule.mem_map.mpr ⟨_, hm, by simp [evalLinear, Polynomial.monomial_zero_left]⟩
  | succ t ih =>
    rw [pow_succ]
    refine Submodule.mul_le.mpr fun p hp q hq => ?_
    obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.mp (ih hp)
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.mp ((sup_le hV (Submodule.span_singleton_le_iff_mem _ _ |>.mpr hw)) hq)
    exact Submodule.mem_map.mpr ⟨a * b, filteredPolynomial_mul ha hb, by
      simp only [evalLinear, LinearMap.restrictScalars_apply, AlgHom.toLinearMap_apply, map_mul]⟩

variable [IsDomain K]

private theorem eval_finrank_add_le_of_relation (V : Submodule F K)
    [∀ a : ℕ, Module.Finite F (V ^ a : Submodule F K)] (w : K) {q : K[X]} {e : ℕ}
    (hq : q ∈ filteredPolynomial V e) (hqn : q ≠ 0) (hw : Polynomial.eval w q = 0) (t : ℕ) :
    Module.finrank F ((filteredPolynomial V (e + t)).map (evalLinear w)) +
      Module.finrank F (filteredPolynomial V t) ≤ Module.finrank F (filteredPolynomial V (e + t)) := by
  let E := (evalLinear w).domRestrict (filteredPolynomial V (e + t))
  let M : filteredPolynomial V t →ₗ[F] LinearMap.ker E :=
    ((((LinearMap.mulLeft F q).domRestrict _).codRestrict _ fun p =>
      filteredPolynomial_mul hq p.property).codRestrict _ fun p => by
        change Polynomial.eval w (q * p.val) = 0
        rw [Polynomial.eval_mul, hw, zero_mul])
  have hinj : Function.Injective M := by
    intro x y hxy
    have ha : q * x.val = q * y.val := congrArg (fun p : LinearMap.ker E => p.val.val) hxy
    exact Subtype.ext (mul_left_cancel₀ hqn ha)
  have h := Nat.add_le_add_left (LinearMap.finrank_le_finrank_of_injective hinj)
    (Module.finrank F (LinearMap.range E))
  rw [E.finrank_range_add_finrank_ker, LinearMap.range_domRestrict] at h
  exact h

/-- Adjoining an element satisfying a nonzero filtered quadratic relation increases the dimension
of every filtered piece by at most a factor of two. -/
theorem finrank_pow_sup_span_le_of_quadratic (V : Submodule F K)
    [∀ a : ℕ, Module.Finite F (V ^ a : Submodule F K)] (h1 : (1 : K) ∈ V)
    (w : K) {q : K[X]} (hq : q ∈ filteredPolynomial V 2) (hqn : q ≠ 0)
    (hw : Polynomial.eval w q = 0) (t : ℕ) :
    Module.finrank F ((V ⊔ Submodule.span F {w}) ^ t : Submodule F K) ≤
      2 * Module.finrank F (V ^ t : Submodule F K) := by
  have hbound := Submodule.finrank_mono (pow_sup_span_le_eval V w t)
  have hpow (n : ℕ) : Module.finrank F (V ^ n : Submodule F K) ≤
      Module.finrank F (V ^ (n + 1) : Submodule F K) := by
    apply Submodule.finrank_mono
    rw [pow_succ]
    intro x hx
    simpa only [mul_one] using Submodule.mul_mem_mul hx h1
  obtain _ | _ | t := t
  · have heq := congrArg (fun W : Submodule F K => Module.finrank F W)
      (show (V ⊔ Submodule.span F {w}) ^ 0 = V ^ 0 by simp only [Submodule.pow_zero])
    exact heq.le.trans (by omega)
  · have hr := ((evalLinear w).domRestrict (filteredPolynomial V 1)).finrank_range_add_finrank_ker
    rw [LinearMap.range_domRestrict, filteredPolynomial_finrank_succ, filteredPolynomial_finrank,
      Fin.sum_univ_one, Fin.val_zero, Nat.sub_zero] at hr
    have h : Module.finrank F (V ^ 0 : Submodule F K) ≤
        Module.finrank F (V ^ 1 : Submodule F K) := hpow 0
    have hb : Module.finrank F ((V ⊔ Submodule.span F {w}) ^ 1 : Submodule F K) ≤
        Module.finrank F ((filteredPolynomial V 1).map (evalLinear w)) := hbound
    have hr' : Module.finrank F ((filteredPolynomial V 1).map (evalLinear w)) +
        Module.finrank F (LinearMap.ker ((evalLinear w).domRestrict (filteredPolynomial V 1))) =
        Module.finrank F (V ^ 1 : Submodule F K) + Module.finrank F (V ^ 0 : Submodule F K) := hr
    change Module.finrank F (((V ⊔ Submodule.span F {w}) ^ 1 : Submodule F K)) ≤
      2 * Module.finrank F (V ^ 1 : Submodule F K)
    omega
  · have hr := eval_finrank_add_le_of_relation V w hq hqn hw t
    rw [Nat.add_comm 2 t, show t + 2 = (t + 1) + 1 by rfl,
      filteredPolynomial_finrank_succ, filteredPolynomial_finrank_succ] at hr
    have h := hpow (t + 1)
    omega

/-- A relation `a * w = b` with `a` nonzero of degree at most one and `b` of degree at
most two gives the quadratic bound for adjoining `w`. -/
theorem finrank_pow_sup_span_le_of_mul_eq (V : Submodule F K)
    [∀ t : ℕ, Module.Finite F (V ^ t : Submodule F K)] (h1 : (1 : K) ∈ V)
    {a b w : K} (ha : a ∈ V) (hb : b ∈ (V ^ 2 : Submodule F K)) (hne : a ≠ 0)
    (h : a * w = b) (t : ℕ) :
    Module.finrank F ((V ⊔ Submodule.span F {w}) ^ t : Submodule F K) ≤
      2 * Module.finrank F (V ^ t : Submodule F K) := by
  let q := Polynomial.monomial 1 a - Polynomial.monomial 0 b
  have hq : q ∈ filteredPolynomial V 2 := (filteredPolynomial V 2).sub_mem
    (monomial_mem_filteredPolynomial (by decide : 1 ≤ 2) (by
      simpa only [Nat.reduceSub, pow_one] using ha))
    (monomial_mem_filteredPolynomial (Nat.zero_le _) hb)
  have hqn : q ≠ 0 := by
    intro hz
    have hc := congrArg (fun p : K[X] => p.coeff 1) hz
    exact hne (by simpa [q, Polynomial.coeff_monomial] using hc)
  have heval : Polynomial.eval w q = 0 := by
    simp only [q, Polynomial.eval_sub, Polynomial.eval_monomial, pow_one, pow_zero, mul_one, h, sub_self]
  exact finrank_pow_sup_span_le_of_quadratic V h1 w hq hqn heval t

end OpenTanuki
