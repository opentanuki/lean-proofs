import Mathlib.Basic.Complex.Basic
import Catalogue.ExteriorAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.SignedPattern
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Complexity.Taylor

namespace ExteriorAlgebras.R003391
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

/-- Elimination of one variable: if some output of a quadratic algorithm with `s + 1` products
depends on `X_v`, a factor of one product involves `X_v`, and substituting for `X_v` the solution
of that factor vanishing gives a quadratic algorithm with `s` products for the substituted
outputs. The substitution fixes every other variable. -/
theorem quadraticWithin_drop {F : Type*} [Field F] {N d s : ℕ}
    {g : Fin d → MvPolynomial (Fin N) F} (hq : StraightLine.QuadraticWithin g (s + 1))
    (v : Fin N) (hdep : ∃ o, MvPolynomial.aeval (Function.update MvPolynomial.X v 0) (g o) ≠ g o) :
    ∃ L : Fin N → MvPolynomial (Fin N) F, (∀ i, (L i).IsHomogeneous 1) ∧
      (∀ i, i ≠ v → L i = MvPolynomial.X i) ∧
      StraightLine.QuadraticWithin (fun o => MvPolynomial.aeval L (g o)) s := by
  classical
  obtain ⟨a, b, ha, hb, hspan⟩ := hq
  have hex : ∃ t, (a t).coeff (Finsupp.single v 1) ≠ 0 ∨ (b t).coeff (Finsupp.single v 1) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_or, not_not] at hcon
    obtain ⟨o, ho⟩ := hdep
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
    exact hfix _ (hspan o)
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
    fun j => MvPolynomial.aeval L (b (t0.succAbove j)), fun j => ?_, fun j => ?_, fun o => ?_⟩
  · simpa only [mul_one] using (ha _).aeval L hLhom
  · simpa only [mul_one] using (hb _).aeval L hLhom
  · have hm := Submodule.mem_map_of_mem (f := (MvPolynomial.aeval L).toLinearMap) (hspan o)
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

/-- Elimination of two variables `X_v` and `X_w` that occur only in the last output, which
contains the terms `X_p X_w` and `c X_v X_q` with `c ≠ 0`: every quadratic algorithm for the outputs
uses two more products than one for the other outputs. -/
theorem quadraticWithin_drop_two {F : Type*} [Field F] {N d s : ℕ}
    {g : Fin (d + 1) → MvPolynomial (Fin N) F} (hq : StraightLine.QuadraticWithin g s)
    (v w p q : Fin N) (hvw : v ≠ w) (hpv : p ≠ v) (hpw : p ≠ w) (hqv : q ≠ v) (hqw : q ≠ w)
    (hpq : p ≠ q) (c : F) (hc : c ≠ 0) (R : MvPolynomial (Fin N) F)
    (hlast : g (Fin.last d) = MvPolynomial.X p * MvPolynomial.X w +
      c • (MvPolynomial.X v * MvPolynomial.X q) + R)
    (hfix : ∀ L : Fin N → MvPolynomial (Fin N) F, (∀ i, i ≠ v → i ≠ w → L i = MvPolynomial.X i) →
      MvPolynomial.aeval L R = R ∧ ∀ o : Fin d, MvPolynomial.aeval L (g o.castSucc) = g o.castSucc) :
    ∃ s', s = s' + 2 ∧ StraightLine.QuadraticWithin (fun o : Fin d => g o.castSucc) s' := by
  classical
  have hXX (a b : Fin N) : (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin N) F) ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero a) (MvPolynomial.X_ne_zero b)
  have hzero : ∀ {d' : ℕ} {g' : Fin d' → MvPolynomial (Fin N) F},
      StraightLine.QuadraticWithin g' 0 → ∀ o, g' o = 0 := by
    intro d' g' h o
    obtain ⟨a, b, -, -, hs⟩ := h
    have := hs o
    simpa using this
  -- the first elimination
  have hv0 : MvPolynomial.aeval (Function.update MvPolynomial.X v 0) (g (Fin.last d)) =
      MvPolynomial.X p * MvPolynomial.X w + R := by
    have hR := (hfix (Function.update MvPolynomial.X v 0) fun i hi _ => Function.update_of_ne hi _ _).1
    rw [hlast, map_add, map_add, hR, map_smul, map_mul, map_mul]
    simp [Function.update_of_ne hpv, Function.update_of_ne hvw.symm, Function.update_of_ne hqv]
  have hdep1 : ∃ o, MvPolynomial.aeval (Function.update MvPolynomial.X v 0) (g o) ≠ g o := by
    refine ⟨Fin.last d, ?_⟩
    rw [hv0, hlast]
    intro h
    have h' : c • (MvPolynomial.X v * MvPolynomial.X q : MvPolynomial (Fin N) F) = 0 := by
      linear_combination h.symm
    exact (smul_ne_zero hc (hXX v q)) h'
  obtain ⟨s1, rfl⟩ : ∃ s1, s = s1 + 1 := by
    rcases s with _ | s1
    · exfalso
      obtain ⟨o, ho⟩ := hdep1
      exact ho (by rw [hzero hq o, map_zero])
    · exact ⟨s1, rfl⟩
  obtain ⟨L1, hL1, hL1i, hq1⟩ := quadraticWithin_drop hq v hdep1
  have hg1 : MvPolynomial.aeval L1 (g (Fin.last d)) =
      MvPolynomial.X p * MvPolynomial.X w + c • (L1 v * MvPolynomial.X q) + R := by
    have hR := (hfix L1 fun i hi _ => hL1i i hi).1
    rw [hlast, map_add, map_add, hR, map_smul, map_mul, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hL1i p hpv, hL1i w hvw.symm,
      hL1i q hqv]
  -- the second elimination
  have hdep2 : ∃ o, MvPolynomial.aeval (Function.update MvPolynomial.X w 0)
      (MvPolynomial.aeval L1 (g o)) ≠ MvPolynomial.aeval L1 (g o) := by
    refine ⟨Fin.last d, ?_⟩
    intro h
    rw [hg1] at h
    have hR := (hfix (Function.update MvPolynomial.X w 0) fun i _ hi => Function.update_of_ne hi _ _).1
    rw [map_add, map_add, hR, map_smul, map_mul, map_mul] at h
    simp only [MvPolynomial.aeval_X, Function.update_self, Function.update_of_ne hpw,
      Function.update_of_ne hqw, mul_zero, zero_add] at h
    -- set `X_q` to zero in both sides
    have h2 := congrArg (MvPolynomial.aeval (R := F)
      (Function.update (MvPolynomial.X : Fin N → MvPolynomial (Fin N) F) q 0)) h
    simp only [map_add, map_smul, map_mul, MvPolynomial.aeval_X, Function.update_self, mul_zero,
      smul_zero, zero_add, add_zero, Function.update_of_ne hpq, Function.update_of_ne hqw.symm] at h2
    have h4 : (MvPolynomial.X p * MvPolynomial.X w : MvPolynomial (Fin N) F) = 0 := by
      linear_combination -h2
    exact hXX p w h4
  obtain ⟨s2, rfl⟩ : ∃ s2, s1 = s2 + 1 := by
    rcases s1 with _ | s2
    · exfalso
      obtain ⟨o, ho⟩ := hdep2
      exact ho (by rw [hzero hq1 o, map_zero])
    · exact ⟨s2, rfl⟩
  obtain ⟨L2, hL2, hL2i, hq2⟩ := quadraticWithin_drop hq1 w hdep2
  refine ⟨s2, by ring, ?_⟩
  obtain ⟨a, b, ha, hb, hs⟩ := hq2
  refine ⟨a, b, ha, hb, fun o => ?_⟩
  have h1 := (hfix L1 fun i hi _ => hL1i i hi).2 o
  have h2 := (hfix L2 fun i _ hi => hL2i i hi).2 o
  have := hs o.castSucc
  simp only at this
  rwa [h1, h2] at this

/-- The variables of the two inputs are distinct. -/
theorem injective_castAdd_natAdd (n : ℕ) :
    Function.Injective (Sum.elim (Fin.castAdd n : Fin n → Fin (n + n)) (Fin.natAdd n)) := by
  rintro (a | a) (b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff,
    Fin.val_castAdd, Fin.val_natAdd] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

/-- The outputs of multiplication in `F 1 ⊕ V` with `V² = 0` on the variables `x i` and `y i`:
`x_0 y_0`, and `x_0 y_i + x_i y_0` for `i ≥ 1`. -/
noncomputable def unitFam {F : Type*} [Field F] {N k : ℕ} (x y : Fin (k + 1) → Fin N)
    (o : Fin (k + 1)) : MvPolynomial (Fin N) F :=
  if (o : ℕ) = 0 then MvPolynomial.X (x 0) * MvPolynomial.X (y 0)
  else MvPolynomial.X (x 0) * MvPolynomial.X (y o) + MvPolynomial.X (x o) * MvPolynomial.X (y 0)

/-- Multiplication in `F 1 ⊕ V` with `V² = 0` and `dim V = k` needs `2 k + 1` products in every
quadratic algorithm: the two variables `x_k` and `y_k` occur only in the last output, and
eliminating them removes two products. -/
theorem le_unitFam {F : Type*} [Field F] : ∀ (k : ℕ) {N : ℕ} (x y : Fin (k + 1) → Fin N),
    Function.Injective (Sum.elim x y) → ∀ s : ℕ,
    StraightLine.QuadraticWithin (unitFam (F := F) x y) s → 2 * k + 1 ≤ s := by
  intro k
  induction k with
  | zero =>
    intro N x y _ s hq
    rcases s with _ | s
    · exfalso
      obtain ⟨a, b, -, -, hs⟩ := hq
      have h := hs 0
      simp only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot, unitFam,
        Fin.val_zero, ite_true] at h
      exact mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _) h
    · omega
  | succ k ih =>
    intro N x y hinj s hq
    have hne : ∀ {a b}, a ≠ b → Sum.elim x y a ≠ Sum.elim x y b := fun h h' => h (hinj h')
    have hl0 : (Fin.last (k + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this
    have hvw : x (Fin.last (k + 1)) ≠ y (Fin.last (k + 1)) := hne (a := .inl _) (b := .inr _) (by simp)
    have hpv : x 0 ≠ x (Fin.last (k + 1)) :=
      hne (a := .inl _) (b := .inl _) (by simp)
    have hpw : x 0 ≠ y (Fin.last (k + 1)) := hne (a := .inl _) (b := .inr _) (by simp)
    have hqv : y 0 ≠ x (Fin.last (k + 1)) := hne (a := .inr _) (b := .inl _) (by simp)
    have hqw : y 0 ≠ y (Fin.last (k + 1)) :=
      hne (a := .inr _) (b := .inr _) (by simp)
    have hpq : x 0 ≠ y 0 := hne (a := .inl _) (b := .inr _) (by simp)
    obtain ⟨s', rfl, hq'⟩ := quadraticWithin_drop_two hq (x (Fin.last (k + 1)))
      (y (Fin.last (k + 1))) (x 0) (y 0) hvw hpv hpw hqv hqw hpq 1 one_ne_zero 0
      (by simp [unitFam, Fin.val_last])
      (by
        intro L hL
        refine ⟨map_zero _, fun o => ?_⟩
        have ho : o.castSucc ≠ Fin.last (k + 1) := Fin.castSucc_ne_last o
        have hx0 : L (x 0) = MvPolynomial.X (x 0) := hL _ hpv hpw
        have hy0 : L (y 0) = MvPolynomial.X (y 0) := hL _ hqv hqw
        have hxo : L (x o.castSucc) = MvPolynomial.X (x o.castSucc) :=
          hL _ (hne (a := .inl _) (b := .inl _) (by simp))
            (hne (a := .inl _) (b := .inr _) (by simp))
        have hyo : L (y o.castSucc) = MvPolynomial.X (y o.castSucc) :=
          hL _ (hne (a := .inr _) (b := .inl _) (by simp))
            (hne (a := .inr _) (b := .inr _) (by simp))
        unfold unitFam
        split_ifs <;> simp [hx0, hy0, hxo, hyo])
    have hfam : (fun o : Fin (k + 1) => unitFam (F := F) x y o.castSucc) =
        unitFam (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) := by
      funext o
      simp [unitFam]
    rw [hfam] at hq'
    have hinj' : Function.Injective (Sum.elim (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)) := by
      rintro (a | a) (b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at h
      · have := hinj (a₁ := .inl a.castSucc) (a₂ := .inl b.castSucc) h
        simpa using this
      · exact absurd (hinj (a₁ := .inl a.castSucc) (a₂ := .inr b.castSucc) h) (by simp)
      · exact absurd (hinj (a₁ := .inr a.castSucc) (a₂ := .inl b.castSucc) h) (by simp)
      · have := hinj (a₁ := .inr a.castSucc) (a₂ := .inr b.castSucc) h
        simpa using this
    have := ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) hinj' s' hq'
    omega

/-- The sign pattern of the exterior product: `e_S e_T = (-1)^N(S, T) e_{S ∪ T}` for disjoint
`S` and `T`. -/
def extSigns (n : ℕ) (a b c : Fin (2 ^ n)) : Option Bool :=
  if (a : ℕ) &&& (b : ℕ) = 0 ∧ (a : ℕ) ||| (b : ℕ) = c then
    some (decide (Odd (Finset.univ.filter fun st : Fin n × Fin n =>
      st.2 < st.1 ∧ (a : ℕ).testBit st.1 ∧ (b : ℕ).testBit st.2).card))
  else none

theorem ext_eq (n : ℕ) : ExteriorAlgebras.tensor n ℂ = Tensor.ofSigns (extSigns n) := by
  funext a b c
  simp only [ExteriorAlgebras.tensor, Tensor.ofSigns, extSigns]
  split_ifs with h
  · generalize (Finset.univ.filter fun st : Fin n × Fin n =>
      st.2 < st.1 ∧ (a : ℕ).testBit st.1 ∧ (b : ℕ).testBit st.2).card = k
    by_cases ho : Odd k
    · simp [ho, ho.neg_one_pow]
    · have he : Even k := Nat.not_odd_iff_even.mp ho
      simp [ho, he.neg_one_pow]
  · rfl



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

/-- The integer structure constants of `Λ(ℂ²)`. -/
def extTbl : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]],
    ![![0, 0, 1, 0], ![0, 0, 0, -1], ![0, 0, 0, 0], ![0, 0, 0, 0]],
    ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]]

theorem ext2_cast (i j o : Fin 4) :
    ExteriorAlgebras.tensor 2 ℂ i j o = ((ExteriorAlgebras.tensor 2 ℤ i j o : ℤ) : ℂ) := by
  simp only [ExteriorAlgebras.tensor]
  split_ifs <;> simp

theorem ext2_tbl : ∀ i j o : Fin 4, ExteriorAlgebras.tensor 2 ℤ i j o = extTbl i j o := by
  decide

-- one list of simp arguments serves every output
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- The outputs of `Λ(ℂ²)`. -/
theorem ext2_bp (o : Fin 4) : (ExteriorAlgebras.tensor 2 ℂ).bilinearPolynomial o =
    ![MvPolynomial.X 0 * MvPolynomial.X 4,
      MvPolynomial.X 0 * MvPolynomial.X 5 + MvPolynomial.X 1 * MvPolynomial.X 4,
      MvPolynomial.X 0 * MvPolynomial.X 6 + MvPolynomial.X 2 * MvPolynomial.X 4,
      MvPolynomial.X 0 * MvPolynomial.X 7 + MvPolynomial.X 3 * MvPolynomial.X 4 +
        (MvPolynomial.X 1 * MvPolynomial.X 6 - MvPolynomial.X 2 * MvPolynomial.X 5)] o := by
  rw [Tensor.bilinearPolynomial_eq_sum]
  fin_cases o <;> simp [Fin.sum_univ_succ, ext2_cast, ext2_tbl, extTbl] <;> ring

theorem ext2_quad (s : ℕ)
    (hq : StraightLine.QuadraticWithin (ExteriorAlgebras.tensor 2 ℂ).bilinearPolynomial s) :
    7 ≤ s := by
  have hfam := funext ext2_bp
  rw [hfam] at hq
  obtain ⟨s', rfl, hq'⟩ := quadraticWithin_drop_two hq (3 : Fin 8) (7 : Fin 8) (0 : Fin 8)
    (4 : Fin 8) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) 1 one_ne_zero
    (MvPolynomial.X 1 * MvPolynomial.X 6 - MvPolynomial.X 2 * MvPolynomial.X 5)
    (by simp)
    (by
      intro L hL
      have h0 := hL 0 (by decide) (by decide)
      have h1 := hL 1 (by decide) (by decide)
      have h2 := hL 2 (by decide) (by decide)
      have h4 := hL 4 (by decide) (by decide)
      have h5 := hL 5 (by decide) (by decide)
      have h6 := hL 6 (by decide) (by decide)
      refine ⟨by simp [h1, h2, h5, h6], fun o => ?_⟩
      fin_cases o <;> simp [h0, h1, h2, h4, h5, h6])
  have hfam2 : (fun o : Fin 3 => (![MvPolynomial.X 0 * MvPolynomial.X 4,
      MvPolynomial.X 0 * MvPolynomial.X 5 + MvPolynomial.X 1 * MvPolynomial.X 4,
      MvPolynomial.X 0 * MvPolynomial.X 6 + MvPolynomial.X 2 * MvPolynomial.X 4,
      MvPolynomial.X 0 * MvPolynomial.X 7 + MvPolynomial.X 3 * MvPolynomial.X 4 +
        (MvPolynomial.X 1 * MvPolynomial.X 6 - MvPolynomial.X 2 * MvPolynomial.X 5)] :
        Fin 4 → MvPolynomial (Fin 8) ℂ) o.castSucc) =
      unitFam (![0, 1, 2] : Fin 3 → Fin 8) ![4, 5, 6] := by
    funext o
    fin_cases o <;> simp [unitFam]
  rw [hfam2] at hq'
  have := le_unitFam 2 (F := ℂ) (![0, 1, 2] : Fin 3 → Fin 8) ![4, 5, 6] (by decide) s' hq'
  omega

theorem main  :
    8 ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.ExteriorAlgebras.basis 2 ℂ) (Catalogue.ExteriorAlgebras.basis 2 ℂ) (Catalogue.ExteriorAlgebras.basis 2 ℂ) (Catalogue.exteriorProduct 2 ℂ)) := by
  rw [Catalogue.exteriorProduct, coordinatePolynomialsIn_mul, ExteriorAlgebras.structureTensor_basis]
  have h := quad_succ_le_tc (ExteriorAlgebras.tensor 2 ℂ).bilinearPolynomial
    (fun k => Tensor.bilinearPolynomial_isHomogeneous _ k)
    (Tensor.exists_computableWithin_bilinearPolynomial _ _) 1 (fun e c h => by
      rw [ext2_bp] at h
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at h
      have hx : ∀ a b : Fin (2 ^ 2 + 2 ^ 2), (MvPolynomial.X a * MvPolynomial.X b :
          MvPolynomial (Fin (2 ^ 2 + 2 ^ 2)) ℂ) =
          MvPolynomial.monomial (Finsupp.single a 1 + Finsupp.single b 1) 1 := by
        intro a b
        rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
      rw [hx, hx] at h
      have hne : (Finsupp.single (0 : Fin (2 ^ 2 + 2 ^ 2)) 1 + Finsupp.single 5 1) ≠
          Finsupp.single 1 1 + Finsupp.single 4 1 := by
        intro h3
        have := DFunLike.congr_fun h3 0
        simp at this
      have h1 := congrArg (fun q : MvPolynomial (Fin (2 ^ 2 + 2 ^ 2)) ℂ =>
        q.coeff (Finsupp.single 0 1 + Finsupp.single 5 1)) h
      have h2 := congrArg (fun q : MvPolynomial (Fin (2 ^ 2 + 2 ^ 2)) ℂ =>
        q.coeff (Finsupp.single 1 1 + Finsupp.single 4 1)) h
      by_cases he : e = Finsupp.single 0 1 + Finsupp.single 5 1
      · subst he
        simp [MvPolynomial.coeff_monomial, hne] at h2
      · simp [MvPolynomial.coeff_monomial, he, Ne.symm hne] at h1)
  have hq := ext2_quad _ (Nat.sInf_mem (Tensor.exists_quadraticWithin_bilinearPolynomial _))
  have hq' : 7 ≤ StraightLine.quadraticComplexity (ExteriorAlgebras.tensor 2 ℂ).bilinearPolynomial := hq
  omega

end ExteriorAlgebras.R003391