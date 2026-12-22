import OpenTanuki.Complexity.DivisionConstruction
import OpenTanuki.Tensor.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! Reverse differentiation of straight-line programs with divisions. Pulling a linear
combination back through one instruction uses at most twice its nonscalar cost. The
output and all of its formal partial derivatives therefore have a program of at most
three times the original multiplicative cost. -/

namespace OpenTanuki.StraightLine.Division

open MvPolynomial

variable {F : Type*} [Field F] {n m l : ℕ}

local notation "K" => RatFun n F

/-- The formal partial derivation on rational functions in input variable `i`. -/
noncomputable def partialDeriv (i : Fin n) : Derivation F K K where
  toFun w := euler (Pi.single i 1) w / vars n F i
  map_add' a b := by rw [euler_add, add_div]
  map_smul' c a := by
    change euler (Pi.single i 1) (c • a) / vars n F i = c • (euler (Pi.single i 1) a / vars n F i)
    rw [euler_smul, Algebra.smul_def, Algebra.smul_def, mul_div_assoc]
  map_one_eq_zero' := by simp [euler_one]
  leibniz' a b := by
    change euler (Pi.single i 1) (a * b) / vars n F i =
      a * (euler (Pi.single i 1) b / vars n F i) + b * (euler (Pi.single i 1) a / vars n F i)
    rw [euler_mul, add_div, mul_div_assoc, mul_div_assoc, mul_comm b]

@[simp] theorem partialDeriv_vars (i j : Fin n) : partialDeriv (F := F) i (vars n F j) = if j = i then 1 else 0 := by
  change euler (Pi.single i 1) (vars n F j) / vars n F i = _
  rw [euler_vars, Pi.single_apply]
  split_ifs with h
  · subst j
    rw [one_smul, div_self (vars_ne_zero _)]
  · simp

/-- On polynomials, the rational partial derivation agrees with the polynomial partial derivation. -/
theorem partialDeriv_algebraMap (i : Fin n) (p : MvPolynomial (Fin n) F) :
    partialDeriv i (algebraMap _ K p) = algebraMap _ K (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
    simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, hp, pderiv_X]
    change _ + vars n F j * _ = _
    rw [show algebraMap (MvPolynomial (Fin n) F) K (X j) = vars n F j from rfl, partialDeriv_vars]
    split_ifs <;> simp_all

namespace Instr

private theorem single_coeff_dot {R : Type*} [CommRing R] (i : Fin m) (c : R) (v : Vec m R) :
    dot (Pi.single i c) v = c * v i := by
  simp [dot, Pi.single_apply, ite_mul]

section Pullback

variable {E : Type*} [Field E] [Algebra F E]

/-- Pull a single coefficient on a new wire back to coefficients on its operands. -/
def pullback (ins : Instr F m) (v : Fin m → E) (z : E) : Fin m → E :=
  match ins with
  | .base (.const _) => 0
  | .base (.add i j) => Pi.single i z + Pi.single j z
  | .base (.sub i j) => Pi.single i z + Pi.single j (-z)
  | .base (.smul c i) => Pi.single i (c • z)
  | .base (.mul i j) => Pi.single i (z * v j) + Pi.single j (z * v i)
  | .div i j =>
    let q := z / v j
    Pi.single i q + Pi.single j (-(q * (v i / v j)))
  | .inv j => Pi.single j (-(z * (v j)⁻¹ * (v j)⁻¹))

/-- The coefficients in the pullback give the derivative of the new wire by the chain rule. -/
theorem dot_pullback (ins : Instr F m) (v : Fin m → E) (hi : ins.Defined v) (z : E)
    (D : Derivation F E E) : dot (ins.pullback v z) (fun i => D (v i)) = z * D (ins.eval v) := by
  cases ins with
  | base op =>
    cases op with
    | const c => simp [pullback, eval, StraightLine.Instr.eval, dot]
    | add i j => simp [pullback, eval, StraightLine.Instr.eval, dot_add_left, single_coeff_dot, mul_add]
    | sub i j =>
      simp [pullback, eval, StraightLine.Instr.eval, dot_add_left, single_coeff_dot, sub_eq_add_neg, mul_add]
    | smul c i =>
      simp [pullback, eval, StraightLine.Instr.eval, single_coeff_dot, Algebra.smul_def]
      ring
    | mul i j =>
      simp only [pullback, eval, StraightLine.Instr.eval, dot_add_left, single_coeff_dot, Derivation.leibniz, smul_eq_mul]
      ring
  | div i j =>
    have hj : v j ≠ 0 := hi
    simp only [pullback, eval, dot_add_left, single_coeff_dot, Derivation.leibniz_div, smul_eq_mul]
    field_simp
    ring
  | inv j =>
    simp only [pullback, eval, single_coeff_dot, Derivation.leibniz_inv, smul_eq_mul]
    ring

end Pullback

private theorem single_mem (V : Submodule F K) {x : K} (h : x ∈ V) (i j : Fin m) :
    (Pi.single i x : Fin m → K) j ∈ V := by
  rw [Pi.single_apply]
  split_ifs
  · exact h
  · exact V.zero_mem

/-- A pullback through one instruction can be added to the available span for at most twice
the instruction's nonscalar cost. -/
theorem exists_pullback (ins : Instr F m) (v : Fin m → K) (hd : ins.Defined v) (z : K)
    (Q : Program F n l) (hQ : Q.Defined (vars n F)) (hv : ∀ i, v i ∈ Q.valueSpan)
    (hy : ins.eval v ∈ Q.valueSpan) (hz : z ∈ Q.valueSpan) :
    ∃ (s : ℕ) (S : Program F n s), S.Defined (vars n F) ∧
      S.cost Costs.multiplicative ≤ Q.cost Costs.multiplicative + 2 * ins.cost Costs.multiplicative ∧
      Q.valueSpan ≤ S.valueSpan ∧ ∀ i, ins.pullback v z i ∈ S.valueSpan := by
  cases ins with
  | base op =>
    cases op with
    | const c =>
      exact ⟨l, Q, hQ, Nat.le_add_right _ _, le_rfl, fun i => Q.valueSpan.zero_mem⟩
    | add i j =>
      exact ⟨l, Q, hQ, Nat.le_add_right _ _, le_rfl,
        fun t => Q.valueSpan.add_mem (single_mem _ hz i t) (single_mem _ hz j t)⟩
    | sub i j =>
      exact ⟨l, Q, hQ, Nat.le_add_right _ _, le_rfl, fun t =>
        Q.valueSpan.add_mem (single_mem _ hz i t) (single_mem _ (Q.valueSpan.neg_mem hz) j t)⟩
    | smul c i =>
      exact ⟨l, Q, hQ, Nat.le_add_right _ _, le_rfl,
        fun t => single_mem _ (Q.valueSpan.smul_mem c hz) i t⟩
    | mul i j =>
      obtain ⟨s, S, hS, hcost, hm, h₁⟩ := Q.exists_product hQ hz (hv j)
      obtain ⟨t, T, hT, hcost', hm', h₂⟩ := S.exists_product hS (hm hz) (hm (hv i))
      refine ⟨t, T, hT, ?_, hm.trans hm', fun u =>
        T.valueSpan.add_mem (single_mem _ (hm' h₁) i u) (single_mem _ h₂ j u)⟩
      change T.cost Costs.multiplicative ≤ Q.cost Costs.multiplicative + 2
      omega
  | div i j =>
    obtain ⟨s, S, hS, hcost, hm, h₁⟩ := Q.exists_quotient hQ hz (hv j) hd
    have hdiv : v i / v j ∈ Q.valueSpan := hy
    obtain ⟨t, T, hT, hcost', hm', h₂⟩ := S.exists_product hS h₁ (hm hdiv)
    refine ⟨t, T, hT, ?_, hm.trans hm', fun u =>
      T.valueSpan.add_mem (single_mem _ (hm' h₁) i u) (single_mem _ (T.valueSpan.neg_mem h₂) j u)⟩
    change T.cost Costs.multiplicative ≤ Q.cost Costs.multiplicative + 2
    omega
  | inv j =>
    have hinv : (v j)⁻¹ ∈ Q.valueSpan := hy
    obtain ⟨s, S, hS, hcost, hm, h₁⟩ := Q.exists_product hQ hz hinv
    obtain ⟨t, T, hT, hcost', hm', h₂⟩ := S.exists_product hS h₁ (hm hinv)
    refine ⟨t, T, hT, ?_, hm.trans hm', fun u => single_mem _ (T.valueSpan.neg_mem h₂) j u⟩
    change T.cost Costs.multiplicative ≤ Q.cost Costs.multiplicative + 2
    omega

end Instr

namespace Program

/-- Pull coefficients from the final wires back to the inputs, preserving their pairing with
every derivation. The program extension costs at most twice the nonscalar cost of `P`. -/
theorem exists_pullback (P : Program F n m) (hd : P.Defined (vars n F)) (Q : Program F n l)
    (hQ : Q.Defined (vars n F)) (hv : ∀ i, P.run (vars n F) i ∈ Q.valueSpan)
    (z : Fin m → K) (hz : ∀ i, z i ∈ Q.valueSpan) :
    ∃ (s : ℕ) (S : Program F n s) (w : Fin n → K), S.Defined (vars n F) ∧
      S.cost Costs.multiplicative ≤ Q.cost Costs.multiplicative + 2 * P.cost Costs.multiplicative ∧
      Q.valueSpan ≤ S.valueSpan ∧ (∀ i, w i ∈ S.valueSpan) ∧
      ∀ D : Derivation F K K, dot w (fun i => D (vars n F i)) = dot z (fun i => D (P.run (vars n F) i)) := by
  induction P generalizing l with
  | input => exact ⟨l, Q, z, hQ, Nat.le_add_right _ _, le_rfl, hz, fun _ => rfl⟩
  | @step m P ins ih =>
    let v := P.run (vars n F)
    have hv' (i : Fin m) : v i ∈ Q.valueSpan := by simpa only [run, Fin.snoc_castSucc] using hv i.castSucc
    have hy : ins.eval v ∈ Q.valueSpan := by simpa only [run, Fin.snoc_last] using hv (Fin.last m)
    obtain ⟨t, T, hT, hc, hm, hback⟩ := ins.exists_pullback v hd.2 (z (Fin.last m)) Q hQ hv' hy (hz _)
    let z' : Fin m → K := (fun i => z i.castSucc) + ins.pullback v (z (Fin.last m))
    have hz' (i : Fin m) : z' i ∈ T.valueSpan := T.valueSpan.add_mem (hm (hz i.castSucc)) (hback i)
    obtain ⟨s, S, w, hS, hc', hm', hw, he⟩ := ih hd.1 T hT (fun i => hm (hv' i)) z' hz'
    refine ⟨s, S, w, hS, ?_, hm.trans hm', hw, fun D => ?_⟩
    · rw [cost, Nat.mul_add]
      omega
    · rw [he D, show z' = (fun i => z i.castSucc) + ins.pullback v (z (Fin.last m)) from rfl, dot_add_left,
        ins.dot_pullback v hd.2 (z (Fin.last m)) D]
      simp only [dot, run, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, v]

/-- Baur–Strassen's bound for a chosen wire of a program with divisions. The output and its
partial derivatives can be computed together with at most three times the multiplicative cost. -/
theorem baurStrassen (P : Program F n m) (hd : P.Defined (vars n F)) (o : Fin m) :
    ComputableWithin Costs.multiplicative (Fin.cons (P.run (vars n F) o)
      (fun i => partialDeriv i (P.run (vars n F) o))) (3 * P.cost Costs.multiplicative) := by
  let Q := P.step (.base (.const 1))
  have hQ : Q.Defined (vars n F) := ⟨hd, trivial⟩
  have hc : Q.cost Costs.multiplicative = P.cost Costs.multiplicative := Nat.add_zero _
  have h1 : (1 : K) ∈ Q.valueSpan := Submodule.subset_span ⟨Fin.last m, by
    simp [Q, run, Instr.eval, StraightLine.Instr.eval]⟩
  have hv (i : Fin m) : P.run (vars n F) i ∈ Q.valueSpan :=
    P.valueSpan_mono_step _ (Submodule.subset_span (Set.mem_range_self i))
  let z : Fin m → K := Pi.single o 1
  have hz (i : Fin m) : z i ∈ Q.valueSpan := Instr.single_mem _ h1 o i
  obtain ⟨s, S, w, hS, hc', hm, hw, hderiv⟩ := P.exists_pullback hd Q hQ hv z hz
  have he (i : Fin n) : partialDeriv i (P.run (vars n F) o) = w i := by
    have hvars : (fun j => partialDeriv i (vars n F j)) = Pi.single i 1 := by
      funext j
      simp only [partialDeriv_vars, Pi.single_apply]
    have h := hderiv (partialDeriv i)
    change dot w (fun j => partialDeriv i (vars n F j)) =
      dot (Pi.single o 1) (fun j => partialDeriv i (P.run (vars n F) j)) at h
    simpa only [hvars, dot_single, single_dot] using h.symm
  let f : Fin (n + 1) → K := Fin.cons (P.run (vars n F) o) (fun i => partialDeriv i (P.run (vars n F) o))
  have hf (i : Fin (n + 1)) : f i ∈ S.valueSpan := by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact hm (hv o)
    · change partialDeriv j (P.run (vars n F) o) ∈ S.valueSpan
      rw [he]
      exact hw j
  obtain ⟨t, T, outs, hT, hcost, hout⟩ := S.exists_append_outputs f hf
  refine ⟨t, S.append T, outs, ⟨(S.defined_append T _).mpr ⟨hS, hT⟩, hout⟩, ?_⟩
  rw [cost_append, hcost, Nat.add_zero]
  omega

end Program

/-- The Baur–Strassen bound in terms of a given budget for the scalar output. -/
theorem ComputableWithin.baurStrassen {f : K} {c : ℕ}
    (h : ComputableWithin Costs.multiplicative (fun _ : Fin 1 => f) c) :
    ComputableWithin Costs.multiplicative (Fin.cons f (fun i => partialDeriv i f)) (3 * c) := by
  obtain ⟨m, P, outs, hP, hc⟩ := h
  have hd := P.baurStrassen hP.1 (outs 0)
  rw [hP.2 0] at hd
  obtain ⟨l, Q, out, hQ, hcost⟩ := hd
  exact ⟨l, Q, out, hQ, hcost.trans (Nat.mul_le_mul_left _ hc)⟩

end OpenTanuki.StraightLine.Division
