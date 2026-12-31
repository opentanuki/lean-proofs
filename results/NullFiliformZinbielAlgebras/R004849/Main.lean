import Catalogue.NullFiliformZinbielAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.IntegerCertificate
import Mathlib.Basic.Complex.Basic

namespace NullFiliformZinbielAlgebras.R004849
open OpenTanuki Catalogue MvPolynomial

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

/-- A nonzero output needs at least one product. -/
theorem one_le_of_quadraticWithin {F : Type*} [Field F] {N d s : ℕ}
    {g : Fin d → MvPolynomial (Fin N) F} (hq : StraightLine.QuadraticWithin g s) (o : Fin d)
    (ho : g o ≠ 0) : 1 ≤ s := by
  rcases s with _ | s
  · obtain ⟨a, b, -, -, hs⟩ := hq
    have h := hs o
    simp only [Set.range_eq_empty, Submodule.span_empty, Submodule.mem_bot] at h
    exact absurd h ho
  · omega

/-- The structure constants over the complex numbers are the cast of the integer ones. -/
theorem tensor_cast (d : ℕ) : NullFiliformZinbielAlgebras.tensor d ℂ =
    fun a b c => ((NullFiliformZinbielAlgebras.tensor d ℤ a b c : ℤ) : ℂ) := by
  funext a b c
  simp only [NullFiliformZinbielAlgebras.tensor]
  split_ifs <;> simp

/-- The outputs of `Z^4_1`: `0`, `x_1 y_1`, `x_1 y_2 + 2 x_2 y_1`, `x_1 y_3 + 3 x_3 y_1 + 3 x_2 y_2`. -/
theorem bp4 : (NullFiliformZinbielAlgebras.tensor 4 ℂ).bilinearPolynomial =
    ![0, X (Fin.castAdd 4 0) * X (Fin.natAdd 4 0),
      X (Fin.castAdd 4 0) * X (Fin.natAdd 4 1) + (2 : ℂ) • (X (Fin.castAdd 4 1) * X (Fin.natAdd 4 0)),
      X (Fin.castAdd 4 0) * X (Fin.natAdd 4 2) + (3 : ℂ) • (X (Fin.castAdd 4 2) * X (Fin.natAdd 4 0)) +
        (3 : ℂ) • (X (Fin.castAdd 4 1) * X (Fin.natAdd 4 1))] := by
  funext o
  rw [Tensor.bilinearPolynomial_eq_sum]
  fin_cases o <;> simp [NullFiliformZinbielAlgebras.tensor, Fin.sum_univ_four, Nat.choose,
    smul_eq_C_mul]
  all_goals norm_num
  all_goals (try simp only [map_ofNat]); ring

/-- First factors of a decomposition with five terms. -/
def facA : Fin 5 → Fin 4 → ℤ := ![![1, 0, 0, 0],
      ![1, 2, 0, 0],
      ![0, 1, 0, 0],
      ![1, 0, 0, 0],
      ![0, 0, 1, 0]]

/-- Second factors. -/
def facB : Fin 5 → Fin 4 → ℤ := ![![1, 0, 0, 0],
      ![1, 1, 0, 0],
      ![0, 1, 0, 0],
      ![0, 0, 1, 0],
      ![1, 0, 0, 0]]

/-- Output coefficients. -/
def facC : Fin 5 → Fin 4 → ℤ := ![![0, 1, -1, 0],
      ![0, 0, 1, 0],
      ![0, 0, -2, 3],
      ![0, 0, 0, 1],
      ![0, 0, 0, 3]]


theorem main  :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.nullFiliformZinbielMultiplication 4 ℂ)) = 5 := by
  have hb : StraightLine.quadraticComplexity
      (bilinearPolynomials (nullFiliformZinbielMultiplication 4 ℂ)) =
      StraightLine.quadraticComplexity (NullFiliformZinbielAlgebras.tensor 4 ℂ).bilinearPolynomial :=
    Phase1.quadraticComplexity_bilinearPolynomials_structAlg _
  rw [hb]
  apply le_antisymm
  · rw [tensor_cast]
    exact (Tensor.quadraticComplexity_le_tensorRank _).trans
      (tensorRank_le_of_int ℂ (NullFiliformZinbielAlgebras.tensor 4 ℤ) facA facB facC
        (by decide +kernel))
  · set c := StraightLine.quadraticComplexity
      (NullFiliformZinbielAlgebras.tensor 4 ℂ).bilinearPolynomial with hc
    have hq : StraightLine.QuadraticWithin
        (NullFiliformZinbielAlgebras.tensor 4 ℂ).bilinearPolynomial c :=
      Nat.sInf_mem (Tensor.exists_quadraticWithin_bilinearPolynomial _)
    rw [bp4] at hq
    obtain ⟨s1, hs1, hq1⟩ := quadraticWithin_drop_two hq (Fin.castAdd 4 2) (Fin.natAdd 4 2)
      (Fin.castAdd 4 0) (Fin.natAdd 4 0) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (3 : ℂ) (by norm_num)
      ((3 : ℂ) • (X (Fin.castAdd 4 1) * X (Fin.natAdd 4 1))) rfl (by
        intro L hL
        have h1 : L 1 = X 1 := hL 1 (by decide) (by decide)
        have h2 : L 5 = X 5 := hL 5 (by decide) (by decide)
        have h3 : L 0 = X 0 := hL 0 (by decide) (by decide)
        have h4 : L 4 = X 4 := hL 4 (by decide) (by decide)
        refine ⟨by simp [h1, h2], fun o => ?_⟩
        fin_cases o <;> simp [h1, h2, h3, h4])
    obtain ⟨s2, hs2, hq2⟩ := quadraticWithin_drop_two hq1 (Fin.castAdd 4 1) (Fin.natAdd 4 1)
      (Fin.castAdd 4 0) (Fin.natAdd 4 0) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (2 : ℂ) (by norm_num) 0 (add_zero _).symm (by
        intro L hL
        have h3 : L 0 = X 0 := hL 0 (by decide) (by decide)
        have h4 : L 4 = X 4 := hL 4 (by decide) (by decide)
        refine ⟨map_zero _, fun o => ?_⟩
        fin_cases o <;> simp [h3, h4])
    have h1 := one_le_of_quadraticWithin hq2 1 (by
      simp [MvPolynomial.X_ne_zero])
    omega

end NullFiliformZinbielAlgebras.R004849