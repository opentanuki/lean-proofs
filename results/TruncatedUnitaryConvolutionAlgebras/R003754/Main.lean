import Mathlib.Basic.Complex.Basic
import Catalogue.TruncatedUnitaryConvolutionAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Complexity.Taylor

namespace TruncatedUnitaryConvolutionAlgebras.R003754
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

/-- The family `∑_{rel a b o} x_a y_b` of bilinear forms indexed by `o`. -/
noncomputable def chainFam {F : Type} [Field F] (rel : ℕ → ℕ → ℕ → Prop)
    [∀ a b o, Decidable (rel a b o)] {N K : ℕ} (x y : Fin (K + 1) → Fin N) (o : Fin (K + 1)) :
    MvPolynomial (Fin N) F :=
  ∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
    if rel a b o then MvPolynomial.X (x a) * MvPolynomial.X (y b) else 0

/-- If a polynomial family only involves variables `x a`, `y b` with `a, b < K`, a substitution
fixing those variables fixes it. -/
theorem aeval_sum_fix {F : Type} [Field F] {N K : ℕ} (x y : Fin (K + 1) → Fin N)
    (P : Fin (K + 1) → Fin (K + 1) → Prop) [∀ a b, Decidable (P a b)]
    (L : Fin N → MvPolynomial (Fin N) F)
    (hL : ∀ a b, P a b → L (x a) = MvPolynomial.X (x a) ∧ L (y b) = MvPolynomial.X (y b)) :
    MvPolynomial.aeval (R := F) L (∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
      if P a b then MvPolynomial.X (x a) * MvPolynomial.X (y b) else 0) =
    ∑ a : Fin (K + 1), ∑ b : Fin (K + 1),
      if P a b then MvPolynomial.X (x a) * MvPolynomial.X (y b) else 0 := by
  simp only [map_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs with h
  · rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, (hL a b h).1, (hL a b h).2]
  · exact map_zero _

/-- A chain of outputs in which output `o` contains `x_0 y_o + x_o y_0` and otherwise only
variables of index below `o` needs `2 K + 1` products in every quadratic algorithm. -/
theorem le_chainFam {F : Type} [Field F] (rel : ℕ → ℕ → ℕ → Prop) [∀ a b o, Decidable (rel a b o)]
    (u1 : ∀ b o, rel 0 b o ↔ b = o) (u2 : ∀ a o, rel a 0 o ↔ a = o)
    (hle : ∀ a b o, rel a b o → a ≤ o ∧ b ≤ o)
    (htop1 : ∀ a b o, rel a b o → a = o → b = 0) (htop2 : ∀ a b o, rel a b o → b = o → a = 0) :
    ∀ (K : ℕ) {N : ℕ} (x y : Fin (K + 1) → Fin N), Function.Injective (Sum.elim x y) →
      ∀ s : ℕ, StraightLine.QuadraticWithin (chainFam (F := F) rel x y) s → 2 * K + 1 ≤ s := by
  intro K
  induction K with
  | zero =>
    intro N x y _ s hq
    rcases s with _ | s
    · exfalso
      obtain ⟨a, b, -, -, hs⟩ := hq
      have h := hs 0
      have h0 : rel 0 0 0 := (u1 0 0).mpr rfl
      simp only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h
      unfold chainFam at h
      simp [h0, MvPolynomial.X_ne_zero] at h
    · omega
  | succ k ih =>
    intro N x y hinj s hq
    classical
    have hne : ∀ {a b}, a ≠ b → Sum.elim x y a ≠ Sum.elim x y b := fun h h' => h (hinj h')
    have hxx : ∀ {a b : Fin (k + 2)}, x a = x b → a = b := fun h =>
      Sum.inl.inj (hinj (a₁ := .inl _) (a₂ := .inl _) h)
    have hyy : ∀ {a b : Fin (k + 2)}, y a = y b → a = b := fun h =>
      Sum.inr.inj (hinj (a₁ := .inr _) (a₂ := .inr _) h)
    have hxy : ∀ {a b : Fin (k + 2)}, x a ≠ y b := fun h =>
      Sum.inl_ne_inr (hinj (a₁ := .inl _) (a₂ := .inr _) h)
    have hl0 : (Fin.last (k + 1)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this
    have hvw : x (Fin.last (k + 1)) ≠ y (Fin.last (k + 1)) := hxy
    have hpv : x 0 ≠ x (Fin.last (k + 1)) := fun h => hl0 (hxx h).symm
    have hpw : x 0 ≠ y (Fin.last (k + 1)) := hxy
    have hqv : y 0 ≠ x (Fin.last (k + 1)) := fun h => hxy h.symm
    have hqw : y 0 ≠ y (Fin.last (k + 1)) := fun h => hl0 (hyy h).symm
    have hpq : x 0 ≠ y 0 := hxy
    let Q : Fin (k + 2) → Fin (k + 2) → Prop := fun a b =>
      rel a b (k + 1) ∧ ¬ (a = 0 ∧ b = Fin.last (k + 1)) ∧ ¬ (a = Fin.last (k + 1) ∧ b = 0)
    let R : MvPolynomial (Fin N) F := ∑ a : Fin (k + 2), ∑ b : Fin (k + 2),
      if Q a b then MvPolynomial.X (x a) * MvPolynomial.X (y b) else 0
    have hlast : chainFam (F := F) rel x y (Fin.last (k + 1)) =
        MvPolynomial.X (x 0) * MvPolynomial.X (y (Fin.last (k + 1))) +
          (1 : F) • (MvPolynomial.X (x (Fin.last (k + 1))) * MvPolynomial.X (y 0)) + R := by
      have hsplit : ∀ a b : Fin (k + 2),
          (if rel a b (Fin.last (k + 1) : ℕ) then
            (MvPolynomial.X (x a) * MvPolynomial.X (y b) : MvPolynomial (Fin N) F) else 0) =
          (if a = 0 ∧ b = Fin.last (k + 1) then MvPolynomial.X (x a) * MvPolynomial.X (y b) else 0) +
          (if a = Fin.last (k + 1) ∧ b = 0 then MvPolynomial.X (x a) * MvPolynomial.X (y b) else 0) +
          (if Q a b then MvPolynomial.X (x a) * MvPolynomial.X (y b) else 0) := by
        intro a b
        simp only [Q, Fin.val_last]
        by_cases h1 : a = 0 ∧ b = Fin.last (k + 1)
        · obtain ⟨rfl, rfl⟩ := h1
          have hr : rel 0 (k + 1) (k + 1) := (u1 _ _).mpr rfl
          simp [hr]
        · by_cases h2 : a = Fin.last (k + 1) ∧ b = 0
          · obtain ⟨rfl, rfl⟩ := h2
            have hr : rel (k + 1) 0 (k + 1) := (u2 _ _).mpr rfl
            simp [hr]
          · simp [h1, h2]
      simp only [chainFam, Fin.val_last] at hsplit ⊢
      rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hsplit a b]
      simp only [Finset.sum_add_distrib, R, one_smul]
      congr 1
      congr 1
      · rw [Finset.sum_eq_single 0 (fun a _ ha => by simp [ha]) (by simp)]
        rw [Finset.sum_eq_single (Fin.last (k + 1)) (fun b _ hb => by simp [hb]) (by simp)]
        simp
      · rw [Finset.sum_eq_single (Fin.last (k + 1)) (fun a _ ha => by simp [ha]) (by simp)]
        rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (by simp)]
        simp
    have hsmall : ∀ (a b : Fin (k + 2)) (o : ℕ), o ≤ k + 1 → rel a b o →
        ¬ (a = Fin.last (k + 1) ∧ b = 0) → ¬ (a = 0 ∧ b = Fin.last (k + 1)) →
        a ≠ Fin.last (k + 1) ∧ b ≠ Fin.last (k + 1) := by
      intro a b o ho hr h1 h2
      constructor
      · intro ha
        subst ha
        have hb := hle _ _ _ hr
        simp only [Fin.val_last] at hb
        have hob : o = k + 1 := by omega
        have := htop1 _ _ _ hr (by simp [hob])
        exact h1 ⟨rfl, Fin.ext (by simpa using this)⟩
      · intro hb
        subst hb
        have ha := hle _ _ _ hr
        simp only [Fin.val_last] at ha
        have hob : o = k + 1 := by omega
        have := htop2 _ _ _ hr (by simp [hob])
        exact h2 ⟨Fin.ext (by simpa using this), rfl⟩
    have hfixv : ∀ (L : Fin N → MvPolynomial (Fin N) F),
        (∀ i, i ≠ x (Fin.last (k + 1)) → i ≠ y (Fin.last (k + 1)) → L i = MvPolynomial.X i) →
        ∀ a b : Fin (k + 2), a ≠ Fin.last (k + 1) → b ≠ Fin.last (k + 1) →
          L (x a) = MvPolynomial.X (x a) ∧ L (y b) = MvPolynomial.X (y b) := by
      intro L hL a b ha hb
      exact ⟨hL _ (fun h => ha (hxx h)) hxy, hL _ (fun h => hxy h.symm) (fun h => hb (hyy h))⟩
    obtain ⟨s', rfl, hq'⟩ := quadraticWithin_drop_two hq (x (Fin.last (k + 1)))
      (y (Fin.last (k + 1))) (x 0) (y 0) hvw hpv hpw hqv hqw hpq 1 one_ne_zero R hlast
      (by
        intro L hL
        refine ⟨aeval_sum_fix x y Q L fun a b hQ => ?_, fun o => ?_⟩
        · obtain ⟨hr, h2, h1⟩ := hQ
          obtain ⟨ha, hb⟩ := hsmall a b (k + 1) le_rfl hr h1 h2
          exact hfixv L hL a b ha hb
        · unfold chainFam
          refine aeval_sum_fix x y (fun a b => rel a b (o.castSucc : ℕ)) L fun a b hr => ?_
          have ho := o.isLt
          have hab := hle _ _ _ hr
          simp only [Fin.val_castSucc] at hab
          refine hfixv L hL a b ?_ ?_
          · intro h; subst h; simp at hab; omega
          · intro h; subst h; simp at hab; omega)
    have hfam : (fun o : Fin (k + 1) => chainFam (F := F) rel x y o.castSucc) =
        chainFam rel (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) := by
      funext o
      simp only [chainFam, Fin.val_castSucc, Function.comp_apply]
      rw [Fin.sum_univ_castSucc]
      have hlastA : (∑ b : Fin (k + 2), if rel (Fin.last (k + 1) : ℕ) b o then
          (MvPolynomial.X (x (Fin.last (k + 1))) * MvPolynomial.X (y b) : MvPolynomial (Fin N) F)
          else 0) = 0 := by
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [ite_eq_right]
        intro hr
        have := (hle _ _ _ hr).1
        have := o.isLt
        simp at *
        omega
      rw [hlastA, add_zero]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Fin.sum_univ_castSucc]
      have hlastB : (if rel (a.castSucc : ℕ) (Fin.last (k + 1) : ℕ) o then
          (MvPolynomial.X (x a.castSucc) * MvPolynomial.X (y (Fin.last (k + 1))) :
            MvPolynomial (Fin N) F) else 0) = 0 := by
        rw [ite_eq_right]
        intro hr
        have := (hle _ _ _ hr).2
        have := o.isLt
        simp at *
        omega
      rw [hlastB, add_zero]
      simp only [Fin.val_castSucc]
    rw [hfam] at hq'
    have hinj' : Function.Injective (Sum.elim (x ∘ Fin.castSucc) (y ∘ Fin.castSucc)) := by
      rintro (a | a) (b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply] at h
      · exact congrArg Sum.inl (Fin.castSucc_injective _ (hxx h))
      · exact absurd h hxy
      · exact absurd h.symm hxy
      · exact congrArg Sum.inr (Fin.castSucc_injective _ (hyy h))
    have := ih (x ∘ Fin.castSucc) (y ∘ Fin.castSucc) hinj' s' hq'
    omega

/-- Every straight-line program for homogeneous quadratic polynomials yields a quadratic
algorithm with no more products than its operations (the quadratic parts of its wires lie in
the span of its products of linear forms). -/
theorem quad_le_tc {F : Type} [Field F] {d n : ℕ} (f : Fin d → MvPolynomial (Fin n) F)
    (hhom : ∀ k, (f k).IsHomogeneous 2)
    (hne : ∃ c, StraightLine.ComputableWithin StraightLine.Costs.total f c) :
    StraightLine.quadraticComplexity f ≤ StraightLine.totalComplexity f := by
  obtain ⟨m, P, outs, hP, hcost⟩ := (Nat.sInf_mem hne :
    StraightLine.ComputableWithin StraightLine.Costs.total f (StraightLine.totalComplexity f))
  obtain ⟨a, b, ha, hb, hspan⟩ := P.exists_quadraticProducts
  have hq : StraightLine.QuadraticWithin f (P.cost StraightLine.Costs.multiplicative) :=
    ⟨a, b, ha, hb, fun k => by
      have h := hspan (outs k)
      rwa [hP k, MvPolynomial.homogeneousComponent_eq_self (hhom k)] at h⟩
  have hm : P.cost StraightLine.Costs.multiplicative ≤ P.cost StraightLine.Costs.total :=
    StraightLine.Program.cost_mono (w := StraightLine.Costs.multiplicative)
      (w' := StraightLine.Costs.total) (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) le_rfl P
  exact (StraightLine.quadraticComplexity_le hq).trans (hm.trans hcost)


theorem main (n : ℕ) :
    (2 * n - 1) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.TruncatedUnitaryConvolutionAlgebras.basis n ℂ) (Catalogue.TruncatedUnitaryConvolutionAlgebras.basis n ℂ) (Catalogue.TruncatedUnitaryConvolutionAlgebras.basis n ℂ) (Catalogue.truncatedUnitaryConvolution n ℂ)) := by
  rcases n with _ | k
  · exact Nat.zero_le _
  rw [Catalogue.truncatedUnitaryConvolution, TruncatedUnitaryConvolutionAlgebras.basis, coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis]
  have h := quad_le_tc (TruncatedUnitaryConvolutionAlgebras.tensor (k + 1) ℂ).bilinearPolynomial
    (fun o => Tensor.bilinearPolynomial_isHomogeneous _ o)
    (Tensor.exists_computableWithin_bilinearPolynomial _ _)
  have hfam : (TruncatedUnitaryConvolutionAlgebras.tensor (k + 1) ℂ).bilinearPolynomial =
      chainFam (F := ℂ) (fun a b o => Nat.Coprime (a + 1) (b + 1) ∧ (a + 1) * (b + 1) = o + 1) (Fin.castAdd (k + 1)) (Fin.natAdd (k + 1)) := by
    funext o
    rw [Tensor.bilinearPolynomial_eq_sum]
    unfold chainFam
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    simp only [TruncatedUnitaryConvolutionAlgebras.tensor]
    split_ifs <;> simp
  have hne : ∃ r, StraightLine.QuadraticWithin
      (chainFam (F := ℂ) (fun a b o => Nat.Coprime (a + 1) (b + 1) ∧ (a + 1) * (b + 1) = o + 1) (Fin.castAdd (k + 1)) (Fin.natAdd (k + 1))) r := by
    rw [← hfam]
    exact Tensor.exists_quadraticWithin_bilinearPolynomial _
  have hq := le_chainFam (F := ℂ) (fun a b o => Nat.Coprime (a + 1) (b + 1) ∧ (a + 1) * (b + 1) = o + 1)
    (fun b o => ⟨fun h => by omega, fun h => ⟨by simp, by omega⟩⟩) (fun a o => ⟨fun h => by omega, fun h => ⟨by simp, by omega⟩⟩) (fun a b o h => ⟨by nlinarith [h.2], by nlinarith [h.2]⟩) (fun a b o h ha => by subst ha; nlinarith [h.2]) (fun a b o h hb => by subst hb; nlinarith [h.2]) k _ _ (injective_castAdd_natAdd _) _ (Nat.sInf_mem hne)
  rw [← hfam] at hq
  have hq' : 2 * k + 1 ≤ StraightLine.quadraticComplexity
      (TruncatedUnitaryConvolutionAlgebras.tensor (k + 1) ℂ).bilinearPolynomial := hq
  omega

end TruncatedUnitaryConvolutionAlgebras.R003754