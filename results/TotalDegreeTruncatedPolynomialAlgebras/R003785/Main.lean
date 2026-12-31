import Mathlib.Basic.Complex.Basic
import Catalogue.TotalDegreeTruncatedPolynomialAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import Catalogue.RankHelpers.TotalDegreeTruncatedPolynomialAlgebras
import OpenTanuki.Bilinear.NaiveBounds

namespace TotalDegreeTruncatedPolynomialAlgebras.R003785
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

/-- The integer structure constants of `R 1 ⊕ V` with `V² = 0` in a basis starting with `1`:
`1 · 1 = 1` and `1 · v_i = v_i · 1 = v_i`. -/
def unitTable (n : ℕ) : Tensor n n n ℤ :=
  fun i j o => if (i : ℕ) = 0 ∧ j = o then 1 else if (j : ℕ) = 0 ∧ i = o then 1 else 0

/-- The formal outputs of the table are `x_0 y_0` and `x_0 y_i + x_i y_0`. -/
theorem bilinearPolynomial_unitTable {F : Type*} [Field F] (k : ℕ) :
    Tensor.bilinearPolynomial (fun i j o => ((unitTable (k + 1) i j o : ℤ) : F)) =
      unitFam (Fin.castAdd (k + 1)) (Fin.natAdd (k + 1)) := by
  classical
  funext o
  rw [Tensor.bilinearPolynomial_eq_sum]
  unfold unitFam
  split_ifs with ho
  · have ho' : o = 0 := Fin.ext ho
    subst ho'
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp [unitTable]
      · intro j _ hj
        have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
        simp [unitTable, hj, hj']
      · simp
    · intro i _ hi
      have hi' : (i : ℕ) ≠ 0 := fun h => hi (Fin.ext h)
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [unitTable, hi, hi']
    · simp
  · have ho0 : o ≠ 0 := fun h => ho (by rw [h]; rfl)
    rw [Fintype.sum_eq_add (0 : Fin (k + 1)) o (Ne.symm ho0)]
    · congr 1
      · rw [Finset.sum_eq_single o]
        · simp [unitTable]
        · intro j _ hj
          simp [unitTable, hj, Ne.symm ho0]
        · simp
      · rw [Finset.sum_eq_single (0 : Fin (k + 1))]
        · simp [unitTable, ho]
        · intro j _ hj
          have hj' : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
          simp [unitTable, hj', ho]
        · simp
    · rintro i ⟨hi0, hio⟩
      have hi' : (i : ℕ) ≠ 0 := fun h => hi0 (Fin.ext h)
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [unitTable, hi', hio]

/-- The variables of the two inputs are distinct. -/
theorem injective_castAdd_natAdd (n : ℕ) :
    Function.Injective (Sum.elim (Fin.castAdd n : Fin n → Fin (n + n)) (Fin.natAdd n)) := by
  rintro (a | a) (b | b) h <;> simp only [Sum.elim_inl, Sum.elim_inr, Fin.ext_iff,
    Fin.val_castAdd, Fin.val_natAdd] at h
  · exact congrArg Sum.inl (Fin.ext h)
  · omega
  · omega
  · exact congrArg Sum.inr (Fin.ext (by omega))

/-- The table has rank at most `2 k + 1`: the products `x_0 y_j` and `x_i y_0`. -/
theorem tensorRank_unitTable_le {F : Type*} [Field F] (k : ℕ) :
    tensorRank (fun i j o => ((unitTable (k + 1) i j o : ℤ) : F) : Tensor (k + 1) (k + 1) (k + 1) F)
      ≤ 2 * k + 1 := by
  classical
  let S : Finset (Fin (k + 1) × Fin (k + 1)) := Finset.univ.image
    (Sum.elim (fun j : Fin (k + 1) => ((0 : Fin (k + 1)), j)) (fun i : Fin k => (i.succ, 0)))
  refine (tensorRank_le_card_support_pairs _ S fun i j hij o => ?_).trans ?_
  · simp only [unitTable]
    split_ifs with h1 h2
    · exfalso
      apply hij
      have hi : i = 0 := Fin.ext h1.1
      subst hi
      exact Finset.mem_image.mpr ⟨.inl j, Finset.mem_univ _, rfl⟩
    · exfalso
      apply hij
      have hj : j = 0 := Fin.ext h2.1
      subst hj
      obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr (fun h => h1 ⟨by rw [h]; rfl, h2.2.symm ▸ h ▸ rfl⟩)
      exact Finset.mem_image.mpr ⟨.inr i', Finset.mem_univ _, rfl⟩
    · simp
  · refine Finset.card_image_le.trans ?_
    simp only [Finset.card_univ, Fintype.card_sum, Fintype.card_fin]
    omega

/-- Every quadratic algorithm for the table uses at least `2 k + 1` products. -/
theorem le_quadraticComplexity_unitTable {F : Type*} [Field F] (k : ℕ) :
    2 * k + 1 ≤ StraightLine.quadraticComplexity (Tensor.bilinearPolynomial
      (fun i j o => ((unitTable (k + 1) i j o : ℤ) : F) : Tensor (k + 1) (k + 1) (k + 1) F)) := by
  rw [bilinearPolynomial_unitTable k]
  have hne := Tensor.exists_quadraticWithin_bilinearPolynomial
    (fun i j o => ((unitTable (k + 1) i j o : ℤ) : F) : Tensor (k + 1) (k + 1) (k + 1) F)
  rw [bilinearPolynomial_unitTable k] at hne
  exact le_unitFam k _ _ (injective_castAdd_natAdd _) _ (Nat.sInf_mem hne)

/-- Multiplication in `F 1 ⊕ V` with `V² = 0` and `dim V = k` needs exactly `2 k + 1` products in
a quadratic algorithm. -/
theorem quadraticComplexity_unitTable {F : Type*} [Field F] (n k : ℕ) (hn : n = k + 1)
    (T : Tensor n n n F) (hT : ∀ i j o, T i j o = ((unitTable n i j o : ℤ) : F)) :
    StraightLine.quadraticComplexity T.bilinearPolynomial = 2 * k + 1 := by
  subst hn
  obtain rfl : T = fun i j o => ((unitTable (k + 1) i j o : ℤ) : F) := funext fun i =>
    funext fun j => funext fun o => hT i j o
  exact le_antisymm ((Tensor.quadraticComplexity_le_tensorRank _).trans (tensorRank_unitTable_le k))
    (le_quadraticComplexity_unitTable k)

/-- Every exponent vector in `vecsOfSum r t` has entries summing to `t`. -/
theorem sum_of_mem_vecsOfSum : ∀ (r t : ℕ) (v : Fin r → ℕ), v ∈ vecsOfSum r t → ∑ i, v i = t
  | 0, t, v, h => by
    simp only [vecsOfSum] at h
    split_ifs at h with ht
    · simp [ht]
    · simp at h
  | r + 1, t, v, h => by
    simp only [vecsOfSum, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨a, ha, w, hw, rfl⟩ := h
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [sum_of_mem_vecsOfSum r (t - a) w hw]
    omega

/-- The exponent vectors in `vecsOfSum r t` are distinct. -/
theorem nodup_vecsOfSum : ∀ (r t : ℕ), (vecsOfSum r t).Nodup
  | 0, t => by
    simp only [vecsOfSum]
    split_ifs <;> simp
  | r + 1, t => by
    simp only [vecsOfSum]
    rw [List.nodup_flatMap]
    refine ⟨fun a _ => (nodup_vecsOfSum r _).map (Fin.cons_right_injective (α := fun _ => ℕ) a),
      List.nodup_range.pairwise_of_forall_ne fun a _ b _ hab => ?_⟩
    rw [Function.onFun, List.disjoint_left]
    intro x hxa hxb
    obtain ⟨w, -, rfl⟩ := List.mem_map.mp hxa
    obtain ⟨w', -, hw'⟩ := List.mem_map.mp hxb
    have := congrFun hw' 0
    simp only [Fin.cons_zero] at this
    exact hab this.symm

/-- The only exponent vector of sum zero is zero. -/
theorem vecsOfSum_zero : ∀ r : ℕ, vecsOfSum r 0 = [0]
  | 0 => by
    simp only [vecsOfSum, ite_true, List.cons.injEq, and_true]
    funext i
    exact i.elim0
  | r + 1 => by
    rw [vecsOfSum]
    simp only [zero_add, List.range_one, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Nat.sub_self, vecsOfSum_zero r, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem totalDegreeMonomials_one (r : ℕ) :
    totalDegreeMonomials r 1 = 0 :: vecsOfSum r 1 := by
  simp [totalDegreeMonomials, List.range_succ, vecsOfSum_zero]

/-- The structure constants of `R[x_1, …, x_r]/𝔪^2` in the basis `1, x_r, …, x_1` are those of
`R 1 ⊕ V` with `V² = 0`. -/
theorem tensor_one_eq (r : ℕ) (R : Type*) [CommRing R]
    (a b c : Fin (totalDegreeMonomials r 1).length) :
    TotalDegreeTruncatedPolynomialAlgebras.tensor r 1 R a b c =
      ((unitTable (totalDegreeMonomials r 1).length a b c : ℤ) : R) := by
  classical
  have hnd : (totalDegreeMonomials r 1).Nodup := by
    rw [totalDegreeMonomials_one, List.nodup_cons]
    refine ⟨fun h => ?_, nodup_vecsOfSum r 1⟩
    have := sum_of_mem_vecsOfSum r 1 0 h
    simp at this
  have h0 : ∀ (i : Fin (totalDegreeMonomials r 1).length), (i : ℕ) = 0 → (totalDegreeMonomials r 1)[i] = 0 := by
    intro i hi
    simp only [Fin.getElem_fin, hi, totalDegreeMonomials_one, List.getElem_cons_zero]
  have h1 : ∀ (i : Fin (totalDegreeMonomials r 1).length), (i : ℕ) ≠ 0 → ∑ k, (totalDegreeMonomials r 1)[i] k = 1 := by
    intro i hi
    obtain ⟨j, hj⟩ : ∃ j, (i : ℕ) = j + 1 := ⟨(i : ℕ) - 1, by omega⟩
    apply sum_of_mem_vecsOfSum r 1
    simp only [Fin.getElem_fin, totalDegreeMonomials_one] at *
    simp only [hj, List.getElem_cons_succ]
    exact List.getElem_mem _
  have hinj : ∀ (i j : Fin (totalDegreeMonomials r 1).length), (totalDegreeMonomials r 1)[i] = (totalDegreeMonomials r 1)[j] ↔ i = j := by
    intro i j
    simp only [Fin.getElem_fin]
    rw [hnd.getElem_inj_iff, Fin.ext_iff]
  have key : ((totalDegreeMonomials r 1)[a] + (totalDegreeMonomials r 1)[b] = (totalDegreeMonomials r 1)[c]) ↔ (((a : ℕ) = 0 ∧ b = c) ∨ ((b : ℕ) = 0 ∧ a = c)) := by
    by_cases ha : (a : ℕ) = 0
    · rw [h0 a ha, zero_add, hinj]
      constructor
      · intro h; exact Or.inl ⟨ha, h⟩
      · rintro (⟨-, h⟩ | ⟨hb, h⟩)
        · exact h
        · exact Fin.ext (by rw [hb, ← h, ha])
    · by_cases hb : (b : ℕ) = 0
      · rw [h0 b hb, add_zero, hinj]
        constructor
        · intro h; exact Or.inr ⟨hb, h⟩
        · rintro (⟨h, -⟩ | ⟨-, h⟩)
          · exact absurd h ha
          · exact h
      · simp only [ha, hb, false_and, or_false, iff_false]
        intro h
        have hs := congrArg (fun v : Fin r → ℕ => ∑ k, v k) h
        simp only [Pi.add_apply, Finset.sum_add_distrib, h1 a ha, h1 b hb] at hs
        by_cases hc : (c : ℕ) = 0
        · rw [h0 c hc] at hs; simp at hs
        · rw [h1 c hc] at hs; omega
  simp only [TotalDegreeTruncatedPolynomialAlgebras.tensor, unitTable, key]
  by_cases h3 : (a : ℕ) = 0 ∧ b = c
  · simp [h3]
  · by_cases h4 : (b : ℕ) = 0 ∧ a = c
    · simp [h4]
    · simp [h3, h4]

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


theorem quad_tdt (r : ℕ) : StraightLine.quadraticComplexity
    (TotalDegreeTruncatedPolynomialAlgebras.tensor r 1 ℂ).bilinearPolynomial = 2 * r + 1 := by
  have hlen : (totalDegreeMonomials r 1).length = r + 1 := by
    rw [Phase1.length_totalDegreeMonomials_choose, Nat.choose_succ_self_right]
  exact quadraticComplexity_unitTable _ r hlen _ (tensor_one_eq r ℂ)

theorem main (r : ℕ) :
    (2 * r + 1) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.TotalDegreeTruncatedPolynomialAlgebras.basis r 1 ℂ) (Catalogue.TotalDegreeTruncatedPolynomialAlgebras.basis r 1 ℂ) (Catalogue.TotalDegreeTruncatedPolynomialAlgebras.basis r 1 ℂ) (Catalogue.totalDegreeTruncatedPolynomialMultiplication r 1 ℂ)) := by
  rw [Catalogue.totalDegreeTruncatedPolynomialMultiplication, TotalDegreeTruncatedPolynomialAlgebras.basis,
    coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis]
  have h := quad_le_tc (TotalDegreeTruncatedPolynomialAlgebras.tensor r 1 ℂ).bilinearPolynomial
    (fun k => Tensor.bilinearPolynomial_isHomogeneous _ k)
    (Tensor.exists_computableWithin_bilinearPolynomial _ _)
  rw [quad_tdt] at h
  omega

end TotalDegreeTruncatedPolynomialAlgebras.R003785