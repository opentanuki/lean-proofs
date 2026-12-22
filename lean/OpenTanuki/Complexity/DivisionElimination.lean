import OpenTanuki.Complexity.RationalTaylor
import OpenTanuki.Complexity.Taylor
import OpenTanuki.Complexity.TruncatedSeries
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! A program with divisions can be evaluated by truncated Taylor expansions at a common
regular point. A multiplication, division, or reciprocal uses at most `d.choose 2`
products to compute coefficients through degree `d`. If the outputs are polynomials
of degree at most `d`, summing these coefficients gives the original outputs. At degree
two this preserves the multiplicative budget. -/

namespace OpenTanuki.StraightLine.Division

open Finset MvPolynomial

variable {F : Type*} [Field F] {n m k : ℕ}

local notation "Pol" => MvPolynomial (Fin n) F

private theorem regularAtToRatFun_C (a : Fin n → F) (c : F) :
    regularAtToRatFun a (algebraMap Pol (RegularAt a) (C c)) = algebraMap F (RatFun n F) c := by
  rw [regularAtToRatFun_algebraMap, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

private theorem regularAtTaylor_coeff_zero (a : Fin n → F) (y : RegularAt a) :
    PowerSeries.coeff 0 (regularAtTaylor a y) = C (regularAtEval a y) := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, regularAtTaylor_constantCoeff]

/-- All Taylor coefficients through degree `d` of the wire values at a common regular point
can be added to a division-free program at the corresponding degree-dependent cost. -/
theorem Program.exists_taylor_program (P : Program F n m) (a : Fin n → F) (v : Fin m → RegularAt a)
    (hv : ∀ i, regularAtToRatFun a (v i) = P.run (vars n F) i)
    (hu : ∀ i, P.run (vars n F) i ≠ 0 → IsUnit (v i)) (hd : P.Defined (vars n F))
    (d : ℕ) :
    ∃ (l : ℕ) (Q : StraightLine.Program F n l),
      Q.cost StraightLine.Costs.multiplicative ≤ d.choose 2 * P.cost Costs.multiplicative ∧
      1 ∈ Q.valueSpan ∧ ∀ i j, j ≤ d → PowerSeries.coeff j (regularAtTaylor a (v i)) ∈ Q.valueSpan := by
  induction P with
  | input =>
    let I : StraightLine.Program F n n := .input
    let Q := I.step (.const 1)
    have h1 : (1 : Pol) ∈ Q.valueSpan :=
      Submodule.subset_span ⟨Fin.last n, by simp [Q, StraightLine.Program.run, StraightLine.Instr.eval]⟩
    have hX (i : Fin n) : X i ∈ Q.valueSpan :=
      Submodule.subset_span ⟨Fin.castSucc i, by simp [Q, I, StraightLine.Program.run]⟩
    refine ⟨n + 1, Q, by simp [Q, I, StraightLine.Program.cost, StraightLine.Instr.cost,
      StraightLine.Costs.multiplicative, Program.cost], h1, fun i j _ => ?_⟩
    have he : v i = algebraMap Pol (RegularAt a) (X i) := by
      apply regularAtToRatFun_injective a
      rw [hv i, regularAtToRatFun_algebraMap]
      rfl
    rw [he, regularAtTaylor_algebraMap, polynomialTaylor_X, map_add,
      PowerSeries.coeff_C, PowerSeries.coeff_mul_C, PowerSeries.coeff_X]
    apply Q.valueSpan.add_mem
    · split_ifs
      · exact Q.C_mem_valueSpan h1 _
      · exact Q.valueSpan.zero_mem
    · split_ifs
      · rw [one_mul]
        exact Q.valueSpan.sub_mem (hX i) (Q.C_mem_valueSpan h1 _)
      · rw [zero_mul]
        exact Q.valueSpan.zero_mem
  | @step m P ins ih =>
    let prev (i : Fin m) := v i.castSucc
    let w := v (Fin.last m)
    let x := P.run (vars n F)
    have hv' (i : Fin m) : regularAtToRatFun a (prev i) = x i := by
      simpa only [prev, x, Program.run, Fin.snoc_castSucc] using hv i.castSucc
    have hu' (i : Fin m) (hne : x i ≠ 0) : IsUnit (prev i) := by
      apply hu i.castSucc
      simpa only [Program.run, Fin.snoc_castSucc, x] using hne
    have hw : regularAtToRatFun a w = ins.eval x := by
      simpa only [w, x, Program.run, Fin.snoc_last] using hv (Fin.last m)
    obtain ⟨l, Q, hc, h1, hprev⟩ := ih prev hv' hu' hd.1
    have divide (j : Fin m) (num : RegularAt a) (hne : x j ≠ 0) (he : prev j * w = num)
        (hnum : ∀ t ≤ d, PowerSeries.coeff t (regularAtTaylor a num) ∈ Q.valueSpan) :
        ∃ (s : ℕ) (S : StraightLine.Program F n s),
          S.cost StraightLine.Costs.multiplicative ≤ Q.cost StraightLine.Costs.multiplicative + d.choose 2 ∧
          Q.valueSpan ≤ S.valueSpan ∧
          ∀ t ≤ d, PowerSeries.coeff t (regularAtTaylor a w) ∈ S.valueSpan :=
      Q.exists_series_div (regularAtTaylor a num) (regularAtTaylor a (prev j)) (regularAtTaylor a w) d
        (by rw [← map_mul, he]) h1 (regularAtTaylor_coeff_zero a (prev j))
        (isUnit_iff_ne_zero.mp ((hu' j hne).map (regularAtEval a)))
        (regularAtTaylor_coeff_zero a w) hnum (hprev j)
    suffices H : ∃ (s : ℕ) (S : StraightLine.Program F n s),
        S.cost StraightLine.Costs.multiplicative ≤ Q.cost StraightLine.Costs.multiplicative +
          d.choose 2 * ins.cost Costs.multiplicative ∧ Q.valueSpan ≤ S.valueSpan ∧
        ∀ t ≤ d, PowerSeries.coeff t (regularAtTaylor a w) ∈ S.valueSpan by
      obtain ⟨s, S, hS, hle, hnew⟩ := H
      refine ⟨s, S, ?_, hle h1, fun i t ht => ?_⟩
      · rw [Program.cost, Nat.mul_add]
        exact hS.trans (Nat.add_le_add_right hc _)
      · refine Fin.lastCases ?_ (fun i' => ?_) i
        · exact hnew t ht
        · exact hle (hprev i' t ht)
    cases ins with
    | base op =>
      cases op with
      | const c =>
        have he : w = algebraMap Pol (RegularAt a) (C c) :=
          regularAtToRatFun_injective a (hw.trans (regularAtToRatFun_C a c).symm)
        refine ⟨l, Q, by simp [Instr.cost, Costs.multiplicative, StraightLine.Instr.cost,
          StraightLine.Costs.multiplicative], le_rfl, fun t _ => ?_⟩
        rw [he, regularAtTaylor_algebraMap, polynomialTaylor_C, PowerSeries.coeff_C]
        split_ifs
        · exact Q.C_mem_valueSpan h1 c
        · exact Q.valueSpan.zero_mem
      | add i j =>
        have he : w = prev i + prev j := by
          apply regularAtToRatFun_injective a
          rw [map_add, hv', hv']
          exact hw
        refine ⟨l, Q, by simp [Instr.cost, Costs.multiplicative, StraightLine.Instr.cost,
          StraightLine.Costs.multiplicative], le_rfl, fun t ht => ?_⟩
        rw [he, map_add, map_add]
        exact Q.valueSpan.add_mem (hprev i t ht) (hprev j t ht)
      | sub i j =>
        have he : w = prev i - prev j := by
          apply regularAtToRatFun_injective a
          rw [map_sub, hv', hv']
          exact hw
        refine ⟨l, Q, by simp [Instr.cost, Costs.multiplicative, StraightLine.Instr.cost,
          StraightLine.Costs.multiplicative], le_rfl, fun t ht => ?_⟩
        rw [he, map_sub, map_sub]
        exact Q.valueSpan.sub_mem (hprev i t ht) (hprev j t ht)
      | smul c i =>
        have he : w = algebraMap Pol (RegularAt a) (C c) * prev i := by
          apply regularAtToRatFun_injective a
          rw [map_mul, regularAtToRatFun_C, hv']
          exact hw.trans (Algebra.smul_def c (x i))
        refine ⟨l, Q, by simp [Instr.cost, Costs.multiplicative, StraightLine.Instr.cost,
          StraightLine.Costs.multiplicative], le_rfl, fun t ht => ?_⟩
        rw [he, map_mul, regularAtTaylor_algebraMap, polynomialTaylor_C, PowerSeries.coeff_C_mul]
        exact Q.C_mul_mem_valueSpan c (hprev i t ht)
      | mul i j =>
        have he : w = prev i * prev j := by
          apply regularAtToRatFun_injective a
          rw [map_mul, hv', hv']
          exact hw
        obtain ⟨s, S, hS, hle, hnew⟩ := Q.exists_series_mul
          (regularAtTaylor a (prev i)) (regularAtTaylor a (prev j)) d
          (regularAtTaylor_coeff_zero a (prev i)) (regularAtTaylor_coeff_zero a (prev j))
          (hprev i) (hprev j)
        refine ⟨s, S, ?_, hle, fun t ht => ?_⟩
        · simpa only [Instr.cost, Costs.multiplicative, StraightLine.Instr.cost,
            StraightLine.Costs.multiplicative, Nat.mul_one] using hS
        · rw [he, map_mul]
          exact hnew t ht
    | div i j =>
      have hne : x j ≠ 0 := hd.2
      have he : prev j * w = prev i := by
        apply regularAtToRatFun_injective a
        rw [map_mul, hv', hv', hw]
        change x j * (x i / x j) = x i
        field_simp
      simpa only [Instr.cost, Costs.multiplicative, Nat.mul_one] using divide j (prev i) hne he (hprev i)
    | inv j =>
      have hne : x j ≠ 0 := hd.2
      have he : prev j * w = 1 := by
        apply regularAtToRatFun_injective a
        rw [map_mul, hv', hw, map_one]
        exact mul_inv_cancel₀ hne
      have hnum : ∀ t ≤ d, PowerSeries.coeff t (regularAtTaylor a 1) ∈ Q.valueSpan := by
        intro t _
        rw [map_one, PowerSeries.coeff_one]
        split_ifs
        · exact h1
        · exact Q.valueSpan.zero_mem
      simpa only [Instr.cost, Costs.multiplicative, Nat.mul_one] using divide j 1 hne he hnum

/-- At a common regular point, the quadratic parts of the second Taylor coefficients of all
wires lie in the span of at most one product of linear forms per nonscalar instruction. -/
theorem Program.exists_quadraticTaylorProducts [Infinite F] (P : Program F n m)
    (hd : P.Defined (vars n F)) :
    ∃ (a : Fin n → F) (v : Fin m → RegularAt a) (s : ℕ) (f g : Fin s → Pol),
      (∀ i, regularAtToRatFun a (v i) = P.run (vars n F) i) ∧
      (∀ i, P.run (vars n F) i ≠ 0 → IsUnit (v i)) ∧
      s ≤ P.cost Costs.multiplicative ∧ (∀ t, (f t).IsHomogeneous 1) ∧
      (∀ t, (g t).IsHomogeneous 1) ∧ ∀ i,
        homogeneousComponent 2 (PowerSeries.coeff 2 (regularAtTaylor a (v i))) ∈
          Submodule.span F (Set.range (fun t => f t * g t)) := by
  obtain ⟨a, v, hv, hu⟩ := P.exists_regularAt
  obtain ⟨l, Q, hc, -, hcoeff⟩ := P.exists_taylor_program a v hv hu hd 2
  obtain ⟨f, g, hf, hg, hspan⟩ := Q.exists_quadraticProducts
  rw [Nat.choose_self, one_mul] at hc
  refine ⟨a, v, Q.cost StraightLine.Costs.multiplicative, f, g, hv, hu, hc, hf, hg, fun i => ?_⟩
  let V := Submodule.span F (Set.range (fun t => f t * g t))
  have hle : Q.valueSpan ≤ V.comap (homogeneousComponent 2) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨o, ho⟩
    rw [← ho]
    exact hspan o
  exact hle (hcoeff i 2 le_rfl)

/-- Over an infinite field, a program computing polynomials of degree at most `d` can be
replaced by a division-free program with at most `d.choose 2` times the multiplicative cost. -/
theorem Program.eliminate_divisions [Infinite F] {P : Program F n m} {outs : Fin k → Fin m}
    {f : Fin k → Pol} (hp : P.Computes outs (fun i => algebraMap Pol (RatFun n F) (f i)))
    (d : ℕ) (hf : ∀ i, (f i).totalDegree ≤ d) :
    StraightLine.ComputableWithin StraightLine.Costs.multiplicative f
      (d.choose 2 * P.cost Costs.multiplicative) := by
  obtain ⟨a, v, hv, hu⟩ := P.exists_regularAt
  obtain ⟨l, Q, hc, -, hcoeff⟩ := P.exists_taylor_program a v hv hu hp.1 d
  have hspan (i : Fin k) : f i ∈ Q.valueSpan := by
    have he : v (outs i) = algebraMap Pol (RegularAt a) (f i) := by
      apply regularAtToRatFun_injective a
      rw [hv, hp.2, regularAtToRatFun_algebraMap]
    have h (j : ℕ) (hj : j ≤ d) : (polynomialTaylorPolynomial a (f i)).coeff j ∈ Q.valueSpan := by
      have ht := hcoeff (outs i) j hj
      rwa [he, regularAtTaylor_algebraMap, polynomialTaylor_eq_coe, Polynomial.coeff_coe] at ht
    have hdeg := (polynomialTaylorPolynomial_natDegree_le a (f i)).trans (hf i)
    have hsum := Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg) (1 : Pol)
    rw [polynomialTaylorPolynomial_eval_one] at hsum
    simp only [one_pow, mul_one] at hsum
    rw [hsum]
    exact Q.valueSpan.sum_mem (fun j hj => h j (Nat.le_of_lt_succ (mem_range.mp hj)))
  obtain ⟨s, S, out, hS, hcomp⟩ := Q.exists_append_outputs f hspan
  refine ⟨s, Q.append S, out, hcomp, ?_⟩
  rwa [StraightLine.Program.cost_append, hS, Nat.add_zero]

/-- Divisions do not improve the multiplicative budget for outputs of degree at most two
over an infinite field. -/
theorem computableWithin_quadratic_iff [Infinite F] (f : Fin k → Pol) (d : ℕ)
    (hf : ∀ i, (f i).totalDegree ≤ 2) :
    ComputableWithin Costs.multiplicative (fun i => algebraMap Pol (RatFun n F) (f i)) d ↔
      StraightLine.ComputableWithin StraightLine.Costs.multiplicative f d := by
  constructor
  · rintro ⟨m, P, outs, hp, hc⟩
    have he := P.eliminate_divisions hp 2 hf
    rw [Nat.choose_self, one_mul] at he
    exact he.mono hc
  · rintro ⟨m, P, outs, hp, hc⟩
    exact ⟨m, Program.ofStraightLine P, outs, Program.Computes.ofStraightLine hp,
      (Program.cost_ofStraightLine Costs.multiplicative P).trans_le hc⟩

/-- Polynomial outputs of degree at most two have the same multiplicative complexity in the
two program models over an infinite field. -/
theorem complexity_eq_quadratic [Infinite F] (f : Fin k → Pol) (hf : ∀ i, (f i).totalDegree ≤ 2) :
    complexity Costs.multiplicative (fun i => algebraMap Pol (RatFun n F) (f i)) =
      StraightLine.multiplicativeComplexity f := by
  have h : {d | ComputableWithin Costs.multiplicative (fun i => algebraMap Pol (RatFun n F) (f i)) d} =
      {d | StraightLine.ComputableWithin StraightLine.Costs.multiplicative f d} :=
    Set.ext fun d => computableWithin_quadratic_iff f d hf
  exact congrArg sInf h

end OpenTanuki.StraightLine.Division
