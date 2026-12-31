import Catalogue.Maps.TwoCrossProductsWithACommonVector
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.SignedPattern
import OpenTanuki.Catalogue.ProgramBuilder
import OpenTanuki.Catalogue.Rosowski
import OpenTanuki.Complexity.Taylor

namespace TwoCrossProductsWithACommonVector.R002562
open OpenTanuki Catalogue

/-- A homogeneous linear form is a combination of the variables. -/
theorem exists_linear_combination {F : Type*} [Field F] {N : ℕ} {p : MvPolynomial (Fin N) F}
    (hp : p.IsHomogeneous 1) : ∃ g : Fin N → F, ∑ i, g i • MvPolynomial.X i = p := by
  apply (Submodule.mem_span_range_iff_exists_fun F).mp
  rw [← MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact hp

/-- The coefficient of `X_v` in a combination of the variables. -/
theorem coeff_linear_combination {F : Type*} [Field F] {N : ℕ} (g : Fin N → F) (v : Fin N) :
    (∑ i, g i • MvPolynomial.X i : MvPolynomial (Fin N) F).coeff (Finsupp.single v 1) = g v := by
  classical
  simp [MvPolynomial.coeff_X, Finsupp.single_left_inj one_ne_zero]

/-- A linear form whose coefficient at `X_v` is zero does not change when `X_v` is set to zero. -/
theorem aeval_update_zero {F : Type*} [Field F] {N : ℕ} {p : MvPolynomial (Fin N) F}
    (hp : p.IsHomogeneous 1) (v : Fin N) (hv : p.coeff (Finsupp.single v 1) = 0) :
    MvPolynomial.aeval (Function.update MvPolynomial.X v 0) p = p := by
  classical
  obtain ⟨g, rfl⟩ := exists_linear_combination hp
  rw [coeff_linear_combination] at hv
  simp only [map_sum, map_smul, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = v
  · subst hi
    simp [hv]
  · rw [Function.update_of_ne hi]

/-- A smaller set of polynomials needs no more products. -/
theorem quadraticSpan_mono {F : Type*} [Field F] {N s : ℕ} {S T : Set (MvPolynomial (Fin N) F)}
    (h : StraightLine.QuadraticSpan T s) (hST : S ⊆ T) : StraightLine.QuadraticSpan S s := by
  obtain ⟨a, b, ha, hb, hT⟩ := h
  exact ⟨a, b, ha, hb, hST.trans hT⟩

/-- Elimination of one variable for a set of polynomials: if some member depends on `X_v`, a factor
of one product involves `X_v`, and substituting for `X_v` the solution of that factor vanishing
removes one product. The substitution fixes every other variable. -/
theorem quadraticSpan_drop {F : Type*} [Field F] {N s : ℕ} {S : Set (MvPolynomial (Fin N) F)}
    (hq : StraightLine.QuadraticSpan S (s + 1)) (v : Fin N)
    (hdep : ∃ g ∈ S, MvPolynomial.aeval (Function.update MvPolynomial.X v 0) g ≠ g) :
    ∃ L : Fin N → MvPolynomial (Fin N) F, (∀ i, (L i).IsHomogeneous 1) ∧
      (∀ i, i ≠ v → L i = MvPolynomial.X i) ∧
      StraightLine.QuadraticSpan (MvPolynomial.aeval L '' S) s := by
  classical
  obtain ⟨a, b, ha, hb, hspan⟩ := hq
  have hex : ∃ t, (a t).coeff (Finsupp.single v 1) ≠ 0 ∨ (b t).coeff (Finsupp.single v 1) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_or, not_not] at hcon
    obtain ⟨g, hg, ho⟩ := hdep
    apply ho
    have hfix : ∀ p ∈ Submodule.span F (Set.range fun t => a t * b t),
        MvPolynomial.aeval (Function.update MvPolynomial.X v 0) p = p := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨t, rfl⟩ := hx
        rw [map_mul, aeval_update_zero (ha t) v (hcon t).1, aeval_update_zero (hb t) v (hcon t).2]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | smul c x _ hx => rw [map_smul, hx]
    exact hfix _ (hspan hg)
  obtain ⟨t0, ht0⟩ := hex
  obtain ⟨c0, hc0, hκ, hkill⟩ : ∃ c0 : MvPolynomial (Fin N) F, c0.IsHomogeneous 1 ∧
      c0.coeff (Finsupp.single v 1) ≠ 0 ∧
      ∀ L : Fin N → MvPolynomial (Fin N) F, MvPolynomial.aeval L c0 = 0 →
        MvPolynomial.aeval L (a t0 * b t0) = 0 := by
    rcases ht0 with h | h
    · exact ⟨a t0, ha t0, h, fun L hL => by rw [map_mul, hL, zero_mul]⟩
    · exact ⟨b t0, hb t0, h, fun L hL => by rw [map_mul, hL, mul_zero]⟩
  set κ := c0.coeff (Finsupp.single v 1)
  let L : Fin N → MvPolynomial (Fin N) F :=
    Function.update MvPolynomial.X v (MvPolynomial.X v - MvPolynomial.C κ⁻¹ * c0)
  have hLi : ∀ i, i ≠ v → L i = MvPolynomial.X i := fun i hi => Function.update_of_ne hi _ _
  have hLhom : ∀ i, (L i).IsHomogeneous 1 := by
    intro i
    by_cases hi : i = v
    · subst hi
      simp only [L, Function.update_self]
      exact (MvPolynomial.isHomogeneous_X F _).sub (hc0.C_mul _)
    · rw [hLi i hi]
      exact MvPolynomial.isHomogeneous_X F _
  have hc0L : MvPolynomial.aeval L c0 = 0 := by
    obtain ⟨g0, hg0⟩ := exists_linear_combination hc0
    have hgv : g0 v = κ := by rw [← coeff_linear_combination g0 v, hg0]
    have hsum : MvPolynomial.aeval L c0 = c0 + g0 v • (L v - MvPolynomial.X v) := by
      conv_lhs => rw [← hg0]
      simp only [map_sum, map_smul, MvPolynomial.aeval_X]
      have : ∀ i, g0 i • L i = g0 i • MvPolynomial.X i +
          (if i = v then g0 v • (L v - MvPolynomial.X v) else 0) := by
        intro i
        by_cases hi : i = v
        · subst hi; simp [smul_sub]
        · simp [hi, hLi i hi]
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, hg0,
        Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
    rw [hsum, hgv]
    simp only [L, Function.update_self, sub_sub_cancel_left, smul_neg]
    rw [MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hκ,
      MvPolynomial.C_1, one_mul, add_neg_cancel]
  have h0 := hkill L hc0L
  refine ⟨L, hLhom, hLi, fun j => MvPolynomial.aeval L (a (t0.succAbove j)),
    fun j => MvPolynomial.aeval L (b (t0.succAbove j)), fun j => ?_, fun j => ?_, ?_⟩
  · simpa only [mul_one] using (ha _).aeval L hLhom
  · simpa only [mul_one] using (hb _).aeval L hLhom
  · rintro _ ⟨g, hg, rfl⟩
    have hm := Submodule.mem_map_of_mem (f := (MvPolynomial.aeval L).toLinearMap) (hspan hg)
    rw [Submodule.map_span, ← Set.range_comp] at hm
    refine Submodule.span_le.mpr ?_ hm
    rintro _ ⟨t, rfl⟩
    simp only [Function.comp_apply, AlgHom.toLinearMap_apply]
    by_cases ht : t = t0
    · subst ht
      rw [h0]
      exact Submodule.zero_mem _
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ht
      rw [map_mul]
      exact Submodule.subset_span ⟨j, rfl⟩

/-- A set containing a nonzero polynomial needs a product. -/
theorem quadraticSpan_pos {F : Type*} [Field F] {N s : ℕ} {S : Set (MvPolynomial (Fin N) F)}
    (hq : StraightLine.QuadraticSpan S s) {g : MvPolynomial (Fin N) F} (hg : g ∈ S) (h0 : g ≠ 0) :
    ∃ s', s = s' + 1 := by
  rcases s with _ | s
  · obtain ⟨a, b, -, -, hs⟩ := hq
    have h := hs hg
    simp only [Set.range_eq_empty, Submodule.span_empty] at h
    exact absurd ((Submodule.mem_bot F).mp h) h0
  · exact ⟨s, rfl⟩

/-- Removing a member that depends on `X_w`, when no other member involves `X_w`, removes a
product. -/
theorem quadraticSpan_drop_one {F : Type*} [Field F] {N s : ℕ} {S : Set (MvPolynomial (Fin N) F)}
    {g0 : MvPolynomial (Fin N) F} (hq : StraightLine.QuadraticSpan (insert g0 S) s) (w : Fin N)
    (hdep : MvPolynomial.aeval (Function.update MvPolynomial.X w 0) g0 ≠ g0)
    (hfix : ∀ L : Fin N → MvPolynomial (Fin N) F, (∀ i, i ≠ w → L i = MvPolynomial.X i) →
      ∀ g ∈ S, MvPolynomial.aeval L g = g) :
    ∃ s', s = s' + 1 ∧ StraightLine.QuadraticSpan S s' := by
  obtain ⟨s', rfl⟩ := quadraticSpan_pos hq (Set.mem_insert g0 S) (fun h => hdep (by rw [h, map_zero]))
  obtain ⟨L, -, hLi, hq'⟩ := quadraticSpan_drop hq w ⟨g0, Set.mem_insert g0 S, hdep⟩
  refine ⟨s', rfl, quadraticSpan_mono hq' fun g hg => ⟨g, Set.mem_insert_of_mem _ hg, ?_⟩⟩
  exact hfix L hLi g hg

/-- Elimination of two variables `X_v` and `X_w` that occur in no other member, from a member
with the terms `X_p X_w` and `c X_v X_q`: two products fewer suffice for the other members. -/
theorem quadraticSpan_drop_two {F : Type*} [Field F] {N s : ℕ} {S : Set (MvPolynomial (Fin N) F)}
    {g0 : MvPolynomial (Fin N) F} (hq : StraightLine.QuadraticSpan (insert g0 S) s)
    (v w p q : Fin N) (hvw : v ≠ w) (hpv : p ≠ v) (hpw : p ≠ w) (hqv : q ≠ v) (hqw : q ≠ w)
    (hpq : p ≠ q) (c : F) (hc : c ≠ 0) (R : MvPolynomial (Fin N) F)
    (hg0 : g0 = MvPolynomial.X p * MvPolynomial.X w + c • (MvPolynomial.X v * MvPolynomial.X q) + R)
    (hfix : ∀ L : Fin N → MvPolynomial (Fin N) F, (∀ i, i ≠ v → i ≠ w → L i = MvPolynomial.X i) →
      MvPolynomial.aeval L R = R ∧ ∀ g ∈ S, MvPolynomial.aeval L g = g) :
    ∃ s', s = s' + 2 ∧ StraightLine.QuadraticSpan S s' := by
  classical
  have hXX (a b : Fin N) : (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin N) F) ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero a) (MvPolynomial.X_ne_zero b)
  have hv0 : MvPolynomial.aeval (Function.update MvPolynomial.X v 0) g0 =
      MvPolynomial.X p * MvPolynomial.X w + R := by
    have hR := (hfix (Function.update MvPolynomial.X v 0) fun i hi _ => Function.update_of_ne hi _ _).1
    rw [hg0, map_add, map_add, hR, map_smul, map_mul, map_mul]
    simp [Function.update_of_ne hpv, Function.update_of_ne hvw.symm, Function.update_of_ne hqv]
  have hdep1 : MvPolynomial.aeval (Function.update MvPolynomial.X v 0) g0 ≠ g0 := by
    rw [hv0, hg0]
    intro h
    have h' : c • (MvPolynomial.X v * MvPolynomial.X q : MvPolynomial (Fin N) F) = 0 := by
      linear_combination h.symm
    exact (smul_ne_zero hc (hXX v q)) h'
  obtain ⟨s1, rfl⟩ := quadraticSpan_pos hq (Set.mem_insert g0 S)
    (fun h => hdep1 (by rw [h, map_zero]))
  obtain ⟨L1, hL1, hL1i, hq1⟩ := quadraticSpan_drop hq v ⟨g0, Set.mem_insert g0 S, hdep1⟩
  have hS1 : MvPolynomial.aeval L1 '' insert g0 S = insert (MvPolynomial.aeval L1 g0) S := by
    rw [Set.image_insert_eq]
    congr 1
    ext g
    constructor
    · rintro ⟨g', hg', rfl⟩
      rwa [(hfix L1 fun i hi _ => hL1i i hi).2 g' hg']
    · intro hg
      exact ⟨g, hg, (hfix L1 fun i hi _ => hL1i i hi).2 g hg⟩
  rw [hS1] at hq1
  have hg1 : MvPolynomial.aeval L1 g0 =
      MvPolynomial.X p * MvPolynomial.X w + c • (L1 v * MvPolynomial.X q) + R := by
    have hR := (hfix L1 fun i hi _ => hL1i i hi).1
    rw [hg0, map_add, map_add, hR, map_smul, map_mul, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hL1i p hpv, hL1i w hvw.symm,
      hL1i q hqv]
  have hdep2 : MvPolynomial.aeval (Function.update MvPolynomial.X w 0)
      (MvPolynomial.aeval L1 g0) ≠ MvPolynomial.aeval L1 g0 := by
    intro h
    rw [hg1] at h
    have hR := (hfix (Function.update MvPolynomial.X w 0) fun i _ hi => Function.update_of_ne hi _ _).1
    rw [map_add, map_add, hR, map_smul, map_mul, map_mul] at h
    simp only [MvPolynomial.aeval_X, Function.update_self, Function.update_of_ne hpw,
      Function.update_of_ne hqw, mul_zero, zero_add] at h
    have h2 := congrArg (MvPolynomial.aeval (R := F)
      (Function.update (MvPolynomial.X : Fin N → MvPolynomial (Fin N) F) q 0)) h
    simp only [map_add, map_smul, map_mul, MvPolynomial.aeval_X, Function.update_self, mul_zero,
      smul_zero, zero_add, add_zero, Function.update_of_ne hpq, Function.update_of_ne hqw.symm] at h2
    have h4 : (MvPolynomial.X p * MvPolynomial.X w : MvPolynomial (Fin N) F) = 0 := by
      linear_combination -h2
    exact hXX p w h4
  obtain ⟨s2, hs2, hq2⟩ := quadraticSpan_drop_one hq1 w hdep2
    (fun L hL g hg => (hfix L fun i _ hi => hL i hi).2 g hg)
  exact ⟨s2, by omega, hq2⟩


theorem instr_cost_split {F : Type} [Field F] {m : ℕ} (ins : StraightLine.Instr F m) :
    ins.cost StraightLine.Costs.multiplicative + ins.cost StraightLine.Costs.additive ≤
      ins.cost StraightLine.Costs.total := by
  cases ins <;> simp [StraightLine.Instr.cost, StraightLine.Costs.multiplicative,
    StraightLine.Costs.additive, StraightLine.Costs.total]

/-- Additions and subtractions together with products bound the total cost. -/
theorem cost_split {F : Type} [Field F] {n : ℕ} : ∀ {m : ℕ} (P : StraightLine.Program F n m),
    P.cost StraightLine.Costs.multiplicative + P.cost StraightLine.Costs.additive ≤
      P.cost StraightLine.Costs.total
  | _, .input => by simp [StraightLine.Program.cost]
  | _, .step prev ins => by
    have ih := cost_split prev
    have hi := instr_cost_split ins
    simp only [StraightLine.Program.cost]
    omega

/-- A program without additions computes only scalar multiples of monomials. -/
theorem mono_of_noadd {F : Type} [Field F] {n : ℕ} : ∀ {m : ℕ} (P : StraightLine.Program F n m),
    P.cost StraightLine.Costs.additive = 0 →
      ∀ i, ∃ (e : Fin n →₀ ℕ) (c : F), P.run (MvPolynomial.X) i = MvPolynomial.monomial e c
  | _, .input => fun _ i => ⟨Finsupp.single i 1, 1, rfl⟩
  | _, .step prev ins => by
    intro h i
    simp only [StraightLine.Program.cost] at h
    have hp : prev.cost StraightLine.Costs.additive = 0 := by omega
    have hi : ins.cost StraightLine.Costs.additive = 0 := by omega
    have ih := mono_of_noadd prev hp
    induction i using Fin.lastCases with
    | last =>
      simp only [StraightLine.Program.run, Fin.snoc_last]
      cases ins with
      | const c =>
        refine ⟨0, c, ?_⟩
        simp only [StraightLine.Instr.eval, MvPolynomial.algebraMap_eq]
        exact MvPolynomial.C_apply
      | add a b => simp [StraightLine.Instr.cost, StraightLine.Costs.additive] at hi
      | sub a b => simp [StraightLine.Instr.cost, StraightLine.Costs.additive] at hi
      | smul a j =>
        obtain ⟨e, c, hc⟩ := ih j
        exact ⟨e, a * c, by simp [StraightLine.Instr.eval, hc, MvPolynomial.smul_monomial]⟩
      | mul a b =>
        obtain ⟨e, c, hc⟩ := ih a
        obtain ⟨e', c', hc'⟩ := ih b
        exact ⟨e + e', c * c', by simp [StraightLine.Instr.eval, hc, hc']⟩
    | cast j =>
      simp only [StraightLine.Program.run, Fin.snoc_castSucc]
      exact ih j

/-- When some output is not a monomial, a program also needs an addition besides its products. -/
theorem quad_succ_le_tc {F : Type} [Field F] {d n : ℕ} (f : Fin d → MvPolynomial (Fin n) F)
    (hhom : ∀ k, (f k).IsHomogeneous 2)
    (hne : ∃ c, StraightLine.ComputableWithin StraightLine.Costs.total f c) (o : Fin d)
    (hno : ∀ (e : Fin n →₀ ℕ) (c : F), f o ≠ MvPolynomial.monomial e c) :
    StraightLine.quadraticComplexity f + 1 ≤ StraightLine.totalComplexity f := by
  obtain ⟨m, P, outs, hP, hcost⟩ := (Nat.sInf_mem hne :
    StraightLine.ComputableWithin StraightLine.Costs.total f (StraightLine.totalComplexity f))
  obtain ⟨a, b, ha, hb, hspan⟩ := P.exists_quadraticProducts
  have hq : StraightLine.QuadraticWithin f (P.cost StraightLine.Costs.multiplicative) :=
    ⟨a, b, ha, hb, fun k => by
      have h := hspan (outs k)
      rwa [hP k, MvPolynomial.homogeneousComponent_eq_self (hhom k)] at h⟩
  have hadd : 1 ≤ P.cost StraightLine.Costs.additive := by
    by_contra h0
    obtain ⟨e, c, hc⟩ := mono_of_noadd P (by omega) (outs o)
    exact hno e c (by rw [← hP o, hc])
  have := cost_split P
  have := StraightLine.quadraticComplexity_le hq
  change P.cost StraightLine.Costs.total ≤ StraightLine.totalComplexity f at hcost
  omega



/-- A set reachable with `s` products of linear forms contains at most `s` linearly independent
polynomials. -/
theorem le_of_span_indep {F : Type*} [Field F] {N s k : ℕ} {S : Set (MvPolynomial (Fin N) F)}
    (hq : StraightLine.QuadraticSpan S s) (g : Fin k → MvPolynomial (Fin N) F)
    (hg : ∀ i, g i ∈ S) (hli : LinearIndependent F g) : k ≤ s := by
  classical
  obtain ⟨a, b, -, -, hS⟩ := hq
  have h := linearIndependent_le_span_aux' g hli (Set.range fun t => a t * b t) (by
      rintro _ ⟨i, rfl⟩
      exact hS (hg i))
  rw [Fintype.card_fin] at h
  exact h.trans ((Fintype.card_range_le _).trans (by rw [Fintype.card_fin]))

open MvPolynomial in
theorem XX_monomial {R : Type} [Field R] {N : ℕ} (a b : Fin N) :
    (X a * X b : MvPolynomial (Fin N) R) = monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
  rw [X, X, monomial_mul_monomial, one_mul]

set_option linter.deprecated false in
open MvPolynomial in
/-- The coefficient of the second monomial of a sum of two distinct monomials. -/
theorem coeff_XX_add {R : Type} [Field R] {N : ℕ} (u v w x : Fin N)
    (huv : Finsupp.single u 1 + Finsupp.single v 1 ≠ Finsupp.single w 1 + Finsupp.single x 1) :
    (X u * X v + X w * X x : MvPolynomial (Fin N) R).coeff
      (Finsupp.single w 1 + Finsupp.single x 1) = 1 := by
  rw [MvPolynomial.coeff_add, XX_monomial, XX_monomial, coeff_monomial, coeff_monomial,
    ite_eq_right huv, ite_eq_left rfl, zero_add]

open MvPolynomial in
/-- A product `X_i ℓ` has no monomial without `X_i`. -/
theorem coeff_X_mul_zero {R : Type} [Field R] {N : ℕ} (i : Fin N) (p : MvPolynomial (Fin N) R)
    (m : Fin N →₀ ℕ) (hm : m i = 0) : (X i * p).coeff m = 0 := by
  rw [coeff_X_mul']
  rw [ite_eq_right]
  intro h
  exact absurd hm (Finsupp.mem_support_iff.mp h)

/-- The sign pattern of two cross products with a common vector `u`: output `k` of `u ⨯₃ v` and
output `k + 3` of `u ⨯₃ w`. -/
def tcpSigns (i : Fin 3) (j : Fin 6) (o : Fin 6) : Option Bool :=
  if (i, j, o) ∈ ([(1, 2, 0), (2, 0, 1), (0, 1, 2), (1, 5, 3), (2, 3, 4), (0, 4, 5)] :
      List (Fin 3 × Fin 6 × Fin 6)) then some false
  else if (i, j, o) ∈ ([(2, 1, 0), (0, 2, 1), (1, 0, 2), (2, 4, 3), (0, 5, 4), (1, 3, 5)] :
      List (Fin 3 × Fin 6 × Fin 6)) then some true
  else none

theorem tcp_eval (R : Type) [CommRing R] (x : Fin 3 → R) (y : Fin 6 → R) :
    Catalogue.twoCrossProductsWithACommonVector R x y =
      (Tensor.ofSigns tcpSigns : Tensor 3 6 6 R).eval x y := by
  funext o
  fin_cases o <;>
    simp [Catalogue.twoCrossProductsWithACommonVector, Tensor.eval, Fin.sum_univ_succ,
      Tensor.ofSigns, tcpSigns, cross_apply] <;> ring


set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
open MvPolynomial in
/-- The outputs of two cross products with a common vector. -/
theorem tcp_bp (R : Type) [Field R] (o : Fin 6) :
    (Tensor.ofSigns tcpSigns : Tensor 3 6 6 R).bilinearPolynomial o =
      (![X 1 * X 5 - X 2 * X 4, X 2 * X 3 - X 0 * X 5, X 0 * X 4 - X 1 * X 3,
        X 1 * X 8 - X 2 * X 7, X 2 * X 6 - X 0 * X 8, X 0 * X 7 - X 1 * X 6] :
        Fin 6 → MvPolynomial (Fin (3 + 6)) R) o := by
  rw [Tensor.bilinearPolynomial_eq_sum]
  fin_cases o <;> simp [Fin.sum_univ_succ, Tensor.ofSigns, tcpSigns] <;> ring

/-- The coefficient of a product of two variables at a monomial with a variable outside it. -/
theorem cXX0 {R : Type} [Field R] {N : ℕ} (a b c d : Fin N)
    (h : (a ≠ c ∧ a ≠ d) ∨ (b ≠ c ∧ b ≠ d)) :
    (MvPolynomial.X c * MvPolynomial.X d : MvPolynomial (Fin N) R).coeff
      (Finsupp.single a 1 + Finsupp.single b 1) = 0 := by
  rw [XX_monomial, MvPolynomial.coeff_monomial, ite_eq_right]
  intro he
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have := DFunLike.congr_fun he a
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Ne.symm h1,
      Ne.symm h2, ↓reduceIte] at this
    omega
  · have := DFunLike.congr_fun he b
    simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, Ne.symm h1,
      Ne.symm h2, ↓reduceIte] at this
    omega

/-- The coefficient of a product of two variables at its own monomial. -/
theorem cXX1 {R : Type} [Field R] {N : ℕ} (a b : Fin N) :
    (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin N) R).coeff
      (Finsupp.single a 1 + Finsupp.single b 1) = 1 := by
  rw [XX_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl]

set_option linter.unusedSimpArgs false in
set_option linter.deprecated false in
open MvPolynomial in
/-- The quadratic algorithms for two cross products with a common vector have at least eight
products: eliminating `v_3` and `w_3` removes two products, and the six outputs stay linearly
independent, with the monomials `u_3 v_2`, `u_3 v_1`, `u_3 w_2`, `u_3 w_1` private to four of them
and then `u_2 v_1`, `u_2 w_1` to the other two. -/
theorem tcp_quad (R : Type) [Field R] (s : ℕ)
    (hq : StraightLine.QuadraticWithin (Tensor.ofSigns tcpSigns : Tensor 3 6 6 R).bilinearPolynomial s) :
    8 ≤ s := by
  classical
  let c : Fin 6 → MvPolynomial (Fin (3 + 6)) R :=
    ![X 1 * X 5 - X 2 * X 4, X 2 * X 3 - X 0 * X 5, X 0 * X 4 - X 1 * X 3,
      X 1 * X 8 - X 2 * X 7, X 2 * X 6 - X 0 * X 8, X 0 * X 7 - X 1 * X 6]
  have hS : StraightLine.QuadraticSpan (Set.range c) s := by
    obtain ⟨a, b, ha, hb, h⟩ := hq
    refine ⟨a, b, ha, hb, ?_⟩
    rintro _ ⟨k, rfl⟩
    have := h k
    rw [tcp_bp] at this
    exact this
  have hnz : ∀ (u v w x : Fin (3 + 6)), Finsupp.single u 1 + Finsupp.single v 1 ≠
      Finsupp.single w 1 + Finsupp.single x 1 →
      (X u * X v - X w * X x : MvPolynomial (Fin (3 + 6)) R) ≠ 0 := by
    intro u v w x huv h
    have := congrArg (fun q : MvPolynomial (Fin (3 + 6)) R =>
      q.coeff (Finsupp.single u 1 + Finsupp.single v 1)) h
    simp only [MvPolynomial.coeff_sub, cXX1, XX_monomial, coeff_monomial, ite_eq_right huv.symm,
      sub_zero, MvPolynomial.coeff_zero] at this
    exact one_ne_zero this
  have hdep : ∀ (u v w x : Fin (3 + 6)), u ≠ v → v ≠ u → w ≠ v → x ≠ v →
      aeval (Function.update (X : Fin (3 + 6) → MvPolynomial (Fin (3 + 6)) R) v 0)
        (X u * X v - X w * X x : MvPolynomial (Fin (3 + 6)) R) ≠ X u * X v - X w * X x := by
    intro u v w x h1 _ h3 h4 h
    simp only [map_sub, map_mul, aeval_X, Function.update_self, Function.update_of_ne h1,
      Function.update_of_ne h3, Function.update_of_ne h4, mul_zero, zero_sub] at h
    have h2 : (X u * X v : MvPolynomial (Fin (3 + 6)) R) = 0 := by
      have := congrArg (fun q => q + X w * X x) h
      simp only [neg_add_cancel, sub_add_cancel] at this
      exact this.symm
    exact mul_ne_zero (X_ne_zero u) (X_ne_zero v) h2
  have h0 : c 0 ≠ 0 := hnz 1 5 2 4 (fun h => by
    have := DFunLike.congr_fun h 1
    simp at this)
  obtain ⟨s1, rfl⟩ := quadraticSpan_pos hS (Set.mem_range_self 0) h0
  obtain ⟨L1, -, hL1, hS1⟩ := quadraticSpan_drop hS 5 ⟨c 0, Set.mem_range_self 0,
    hdep 1 5 2 4 (by decide) (by decide) (by decide) (by decide)⟩
  have hc3 : aeval L1 (c 3) = c 3 := by
    simp only [c, Matrix.cons_val, map_sub, map_mul, aeval_X, hL1 1 (by decide),
      hL1 8 (by decide), hL1 2 (by decide), hL1 7 (by decide)]
  have hm3 : aeval L1 (c 3) ∈ aeval L1 '' Set.range c := ⟨c 3, Set.mem_range_self 3, rfl⟩
  have h3 : aeval L1 (c 3) ≠ 0 := by
    rw [hc3]
    exact hnz 1 8 2 7 (fun h => by
      have := DFunLike.congr_fun h 1
      simp at this)
  obtain ⟨s2, rfl⟩ := quadraticSpan_pos hS1 hm3 h3
  obtain ⟨L2, -, hL2, hS2⟩ := quadraticSpan_drop hS1 8 ⟨aeval L1 (c 3), hm3, by
    rw [hc3]
    exact hdep 1 8 2 7 (by decide) (by decide) (by decide) (by decide)⟩
  let g : Fin 6 → MvPolynomial (Fin (3 + 6)) R := fun k => aeval L2 (aeval L1 (c k))
  have hf : ∀ i : Fin (3 + 6), i ≠ 5 → i ≠ 8 →
      aeval L2 (aeval L1 (X i : MvPolynomial (Fin (3 + 6)) R)) = X i := by
    intro i h5 h8
    rw [aeval_X, hL1 i h5, aeval_X, hL2 i h8]
  set l5 := aeval L2 (aeval L1 (X 5 : MvPolynomial (Fin (3 + 6)) R)) with hl5
  set l8 := aeval L2 (aeval L1 (X 8 : MvPolynomial (Fin (3 + 6)) R)) with hl8
  have g0 : g 0 = X 1 * l5 - X 2 * X 4 := by
    simp only [g, c, Matrix.cons_val_zero, map_sub, map_mul, hf 1 (by decide) (by decide),
      hf 2 (by decide) (by decide), hf 4 (by decide) (by decide), ← hl5]
  have g1 : g 1 = X 2 * X 3 - X 0 * l5 := by
    simp only [g, c, Matrix.cons_val_one, Matrix.cons_val_zero, map_sub, map_mul,
      hf 0 (by decide) (by decide), hf 2 (by decide) (by decide), hf 3 (by decide) (by decide),
      ← hl5]
  have g2 : g 2 = X 0 * X 4 - X 1 * X 3 := by
    simp only [g, c, Matrix.cons_val, map_sub, map_mul, hf 0 (by decide) (by decide),
      hf 1 (by decide) (by decide), hf 3 (by decide) (by decide), hf 4 (by decide) (by decide)]
  have g3 : g 3 = X 1 * l8 - X 2 * X 7 := by
    simp only [g, c, Matrix.cons_val, map_sub, map_mul, hf 1 (by decide) (by decide),
      hf 2 (by decide) (by decide), hf 7 (by decide) (by decide), ← hl8]
  have g4 : g 4 = X 2 * X 6 - X 0 * l8 := by
    simp only [g, c, Matrix.cons_val, map_sub, map_mul, hf 0 (by decide) (by decide),
      hf 2 (by decide) (by decide), hf 6 (by decide) (by decide), ← hl8]
  have g5 : g 5 = X 0 * X 7 - X 1 * X 6 := by
    simp only [g, c, Matrix.cons_val, map_sub, map_mul, hf 0 (by decide) (by decide),
      hf 1 (by decide) (by decide), hf 6 (by decide) (by decide), hf 7 (by decide) (by decide)]
  have hli : LinearIndependent R g := by
    rw [Fintype.linearIndependent_iff]
    intro r hr
    have hc : ∀ m : Fin (3 + 6) →₀ ℕ, ∑ k, r k * (g k).coeff m = 0 := by
      intro m
      have := congrArg (fun q : MvPolynomial (Fin (3 + 6)) R => q.coeff m) hr
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul,
        MvPolynomial.coeff_zero] at this
      exact this
    have e := fun a b => hc (Finsupp.single a 1 + Finsupp.single b 1)
    simp only [Fin.sum_univ_six, g0, g1, g2, g3, g4, g5, MvPolynomial.coeff_sub] at e
    have r0 : r 0 = 0 := by
      have := e 2 4
      simp (config := { decide := true }) only [coeff_X_mul_zero, cXX0, cXX1, Finsupp.coe_add,
        Pi.add_apply, Finsupp.single_apply, ↓reduceIte, mul_zero, sub_zero, zero_sub, add_zero,
        zero_add, mul_neg, mul_one, neg_eq_zero, ne_eq, not_false_eq_true, true_or, or_true,
        and_self, true_and, and_true] at this
      exact this
    have r1 : r 1 = 0 := by
      have := e 2 3
      simp (config := { decide := true }) only [coeff_X_mul_zero, cXX0, cXX1, Finsupp.coe_add,
        Pi.add_apply, Finsupp.single_apply, ↓reduceIte, mul_zero, sub_zero, zero_sub, add_zero,
        zero_add, mul_neg, mul_one, neg_eq_zero, ne_eq, not_false_eq_true, true_or, or_true,
        and_self, true_and, and_true] at this
      exact this
    have r3 : r 3 = 0 := by
      have := e 2 7
      simp (config := { decide := true }) only [coeff_X_mul_zero, cXX0, cXX1, Finsupp.coe_add,
        Pi.add_apply, Finsupp.single_apply, ↓reduceIte, mul_zero, sub_zero, zero_sub, add_zero,
        zero_add, mul_neg, mul_one, neg_eq_zero, ne_eq, not_false_eq_true, true_or, or_true,
        and_self, true_and, and_true] at this
      exact this
    have r4 : r 4 = 0 := by
      have := e 2 6
      simp (config := { decide := true }) only [coeff_X_mul_zero, cXX0, cXX1, Finsupp.coe_add,
        Pi.add_apply, Finsupp.single_apply, ↓reduceIte, mul_zero, sub_zero, zero_sub, add_zero,
        zero_add, mul_neg, mul_one, neg_eq_zero, ne_eq, not_false_eq_true, true_or, or_true,
        and_self, true_and, and_true] at this
      exact this
    have r2 : r 2 = 0 := by
      have := e 1 3
      simp (config := { decide := true }) only [r0, r1, r3, r4, zero_mul, coeff_X_mul_zero, cXX0, cXX1, Finsupp.coe_add,
        Pi.add_apply, Finsupp.single_apply, ↓reduceIte, mul_zero, sub_zero,
        zero_sub, add_zero, zero_add, mul_neg, mul_one, neg_eq_zero, ne_eq, not_false_eq_true,
        true_or, or_true, and_self, true_and, and_true] at this
      exact this
    have r5 : r 5 = 0 := by
      have := e 1 6
      simp (config := { decide := true }) only [r0, r1, r2, r3, r4, zero_mul, coeff_X_mul_zero, cXX0, cXX1, Finsupp.coe_add,
        Pi.add_apply, Finsupp.single_apply, ↓reduceIte, mul_zero, sub_zero,
        zero_sub, add_zero, zero_add, mul_neg, mul_one, neg_eq_zero, ne_eq, not_false_eq_true,
        true_or, or_true, and_self, true_and, and_true] at this
      exact this
    intro k
    fin_cases k
    · exact r0
    · exact r1
    · exact r2
    · exact r3
    · exact r4
    · exact r5
  have := le_of_span_indep hS2 g (fun k => ⟨aeval L1 (c k), ⟨c k, Set.mem_range_self k, rfl⟩, rfl⟩)
    hli
  omega

theorem tcp_lower (R : Type) [Field R] :
    9 ≤ StraightLine.totalComplexity
      (coordinatePolynomials (Catalogue.twoCrossProductsWithACommonVector R)) := by
  rw [coordinatePolynomials_of_eval _ _ (tcp_eval R)]
  have h := quad_succ_le_tc (Tensor.ofSigns tcpSigns : Tensor 3 6 6 R).bilinearPolynomial
    (fun k => Tensor.bilinearPolynomial_isHomogeneous _ k)
    (Tensor.exists_computableWithin_bilinearPolynomial _ _) 0 (fun e c h => by
      rw [tcp_bp] at h
      simp only [Matrix.cons_val_zero] at h
      rw [XX_monomial, XX_monomial] at h
      have hne : (Finsupp.single (1 : Fin (3 + 6)) 1 + Finsupp.single 5 1) ≠
          Finsupp.single 2 1 + Finsupp.single 4 1 := by
        intro h3
        have := DFunLike.congr_fun h3 1
        simp at this
      have h1 := congrArg (fun q : MvPolynomial (Fin (3 + 6)) R =>
        q.coeff (Finsupp.single 1 1 + Finsupp.single 5 1)) h
      have h2 := congrArg (fun q : MvPolynomial (Fin (3 + 6)) R =>
        q.coeff (Finsupp.single 2 1 + Finsupp.single 4 1)) h
      by_cases he : e = Finsupp.single 1 1 + Finsupp.single 5 1
      · subst he
        simp [MvPolynomial.coeff_monomial, hne] at h2
      · simp [MvPolynomial.coeff_monomial, he, Ne.symm hne] at h1)
  have hq := tcp_quad R _ (Nat.sInf_mem (Tensor.exists_quadraticWithin_bilinearPolynomial _))
  have hq' : 8 ≤ StraightLine.quadraticComplexity
    (Tensor.ofSigns tcpSigns : Tensor 3 6 6 R).bilinearPolynomial := hq
  omega

theorem main (R : Type) [Field R] (hchar2 : (2 : R) ≠ 0) :
    9 ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials (Catalogue.twoCrossProductsWithACommonVector R)) := by
  have _h := hchar2
  exact tcp_lower R

end TwoCrossProductsWithACommonVector.R002562