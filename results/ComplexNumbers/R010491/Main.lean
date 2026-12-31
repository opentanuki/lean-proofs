import Catalogue.ComplexNumbers
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Real.Basic
import OpenTanuki.Catalogue.Hessian
import OpenTanuki.Complexity.Taylor
import OpenTanuki.Catalogue.IntegerCertificate

namespace ComplexNumbers.R010491
open OpenTanuki Catalogue

/-- If a program with `c` products computes `f`, then for every combination of the outputs, `r`
rows of selected second derivatives that are linearly independent number at most `2 c`. -/
theorem le_twice_of_linearIndependent {F : Type*} [Field F] {N d r : ℕ}
    (f : Fin d → MvPolynomial (Fin N) F)
    (hne : ∃ c, StraightLine.ComputableWithin StraightLine.Costs.multiplicative f c)
    (μ : Fin d → F) (ρ κ : Fin r → Fin N)
    (hli : LinearIndependent F fun a' b' : Fin r =>
      (if ρ a' = κ b' then 2 else 1) * ∑ o, μ o * (f o).coeff (Hessian.pairMon (ρ a') (κ b'))) :
    r ≤ 2 * StraightLine.multiplicativeComplexity f := by
  classical
  obtain ⟨l, P, outs, hP, hcost⟩ := (Nat.sInf_mem hne : StraightLine.ComputableWithin
    StraightLine.Costs.multiplicative f (StraightLine.multiplicativeComplexity f))
  obtain ⟨a, b, ha, hb, hspan⟩ := P.exists_quadraticProducts
  have hlinear (p : MvPolynomial (Fin N) F) (hp : p.IsHomogeneous 1) :
      ∃ g : Fin N → F, ∑ i, g i • MvPolynomial.X i = p := by
    apply (Submodule.mem_span_range_iff_exists_fun F).mp
    rw [← MvPolynomial.homogeneousSubmodule_one_eq_span_X]
    exact hp
  choose α hα using fun t => hlinear (a t) (ha t)
  choose β hβ using fun t => hlinear (b t) (hb t)
  have hq : ∑ o, μ o • MvPolynomial.homogeneousComponent 2 (f o) ∈
      Submodule.span F (Set.range fun t => a t * b t) :=
    Submodule.sum_mem _ fun o _ => Submodule.smul_mem _ _ (by rw [← hP o]; exact hspan (outs o))
  obtain ⟨lam, hlam⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hq
  have hdeg (u v : Fin N) : (Hessian.pairMon u v).degree = 2 := by
    simp [Hessian.pairMon]
  have hcoef (u v : Fin N) : (if u = v then 2 else 1) * ∑ o, μ o * (f o).coeff (Hessian.pairMon u v) =
      ∑ t, lam t * (α t u * β t v + α t v * β t u) := by
    have h1 : ∑ o, μ o * (f o).coeff (Hessian.pairMon u v) =
        (∑ o, μ o • MvPolynomial.homogeneousComponent 2 (f o)).coeff (Hessian.pairMon u v) := by
      simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul,
        MvPolynomial.coeff_homogeneousComponent, hdeg, ite_true, smul_eq_mul]
    rw [h1, ← hlam]
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul, ← hα, ← hβ,
      Hessian.coeff_pairMon_linearProducts]
    by_cases huv : u = v
    · subst huv
      simp only [ite_true, Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => by ring
    · simp only [huv, ite_false, one_mul]
  let w : Fin (P.cost StraightLine.Costs.multiplicative + P.cost StraightLine.Costs.multiplicative)
      → (Fin r → F) :=
    Fin.append (fun t b' => β t (κ b')) (fun t b' => α t (κ b'))
  let v : Fin r → (Fin r → F) := fun a' b' =>
    (if ρ a' = κ b' then 2 else 1) * ∑ o, μ o * (f o).coeff (Hessian.pairMon (ρ a') (κ b'))
  have hv : Set.range v ≤ Submodule.span F (Set.range w) := by
    rintro _ ⟨a', rfl⟩
    have he : v a' = ∑ t, (lam t * α t (ρ a')) • w (Fin.castAdd _ t) +
        ∑ t, (lam t * β t (ρ a')) • w (Fin.natAdd _ t) := by
      funext b'
      simp only [v, hcoef, w, Fin.append_left, Fin.append_right, Finset.sum_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ => ?_
      ring
    rw [he]
    exact add_mem (Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _
      (Submodule.subset_span ⟨_, rfl⟩)) (Submodule.sum_mem _ fun t _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩))
  have h := linearIndependent_le_span_aux' v hli (Set.range w) hv
  rw [Fintype.card_fin] at h
  have h2 := (Fintype.card_range_le w).trans (Fintype.card_fin _).le
  have hc' : P.cost StraightLine.Costs.multiplicative ≤ StraightLine.multiplicativeComplexity f :=
    hcost
  omega

/-- If `d ≥ 1` linearly independent quadratic forms are such that every nonzero combination of
them has three linearly independent rows of second derivatives, every program for them uses more
than `d` products: with `d` products one product of two linear forms would be a nonzero
combination of them, and such a product has two linearly independent rows at most. -/
theorem succ_le_multiplicativeComplexity' {F : Type*} [Field F] {N d : ℕ} (hd : 0 < d)
    (f : Fin d → MvPolynomial (Fin N) F)
    (hne : ∃ c, StraightLine.ComputableWithin StraightLine.Costs.multiplicative f c)
    (hhom : ∀ o, (f o).IsHomogeneous 2) (hli : LinearIndependent F f)
    (hpat : ∀ μ : Fin d → F, μ ≠ 0 → ∃ ρ κ : Fin 3 → Fin N,
      LinearIndependent F fun a' b' : Fin 3 => (if ρ a' = κ b' then 2 else 1) *
        ∑ o, μ o * (f o).coeff (Hessian.pairMon (ρ a') (κ b'))) :
    d + 1 ≤ StraightLine.multiplicativeComplexity f := by
  classical
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨l, P, outs, hP, hcost⟩ := (Nat.sInf_mem hne : StraightLine.ComputableWithin
    StraightLine.Costs.multiplicative f (StraightLine.multiplicativeComplexity f))
  obtain ⟨a, b, ha, hb, hspan⟩ := P.exists_quadraticProducts
  have hc : P.cost StraightLine.Costs.multiplicative ≤ d := by
    have : P.cost StraightLine.Costs.multiplicative ≤ StraightLine.multiplicativeComplexity f :=
      hcost
    omega
  have hle : Submodule.span F (Set.range f) ≤
      Submodule.span F (Set.range fun t => a t * b t) := by
    rw [Submodule.span_le]
    rintro _ ⟨o, rfl⟩
    have h := hspan (outs o)
    rwa [hP o, MvPolynomial.homogeneousComponent_of_mem (hhom o)] at h
  have hfd : Module.finrank F (Submodule.span F (Set.range f)) = d := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have : FiniteDimensional F (Submodule.span F (Set.range fun t => a t * b t)) :=
    FiniteDimensional.span_of_finite F (Set.finite_range _)
  have hpd : Module.finrank F (Submodule.span F (Set.range fun t => a t * b t)) ≤
      P.cost StraightLine.Costs.multiplicative :=
    (finrank_range_le_card (R := F) (b := fun t => a t * b t)).trans_eq (by simp)
  have hmono := Submodule.finrank_mono hle
  have hpli : LinearIndependent F fun t => a t * b t := by
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
    change _ = Module.finrank F (Submodule.span F (Set.range fun t => a t * b t))
    omega
  have heq := Submodule.eq_of_le_of_finrank_le hle (by omega)
  let t0 : Fin (P.cost StraightLine.Costs.multiplicative) := ⟨0, by omega⟩
  have hmem : a t0 * b t0 ∈ Submodule.span F (Set.range f) := by
    rw [heq]
    exact Submodule.subset_span ⟨t0, rfl⟩
  obtain ⟨μ, hμ⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hmem
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero] at hμ
    exact hpli.ne_zero t0 hμ.symm
  obtain ⟨ρ, κ, hrows⟩ := hpat μ hμ0
  let g : Fin 1 → MvPolynomial (Fin N) F := fun _ => a t0 * b t0
  have hq : StraightLine.QuadraticWithin g 1 :=
    ⟨fun _ => a t0, fun _ => b t0, fun _ => ha t0, fun _ => hb t0,
      fun _ => Submodule.subset_span ⟨0, rfl⟩⟩
  have hg1 : StraightLine.multiplicativeComplexity g ≤ 1 := Nat.sInf_le hq.computableWithin
  have hcoef (u v : Fin N) : ∑ o : Fin 1, (1 : F) * (g o).coeff (Hessian.pairMon u v) =
      ∑ o, μ o * (f o).coeff (Hessian.pairMon u v) := by
    simp only [g, one_mul, Finset.univ_unique, Finset.sum_singleton, ← hμ,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
  have h3 := le_twice_of_linearIndependent g ⟨1, hq.computableWithin⟩ (fun _ => 1) ρ κ
    (by simp only [hcoef]; exact hrows)
  omega

/-- The coefficient of `X_u X_v` in output `o` of the bilinear map of `T`, where the first `m`
variables are the first input and the last `n` the second. -/
def pairCoeffF {F : Type*} [Field F] {m n k : ℕ} (T : Tensor m n k F) (o : Fin k)
    (u v : Fin (m + n)) : F :=
  Fin.addCases (fun i => Fin.addCases (fun _ => 0) (fun j => T i j o) v)
    (fun j => Fin.addCases (fun i => T i j o) (fun _ => 0) v) u

theorem coeff_pairMon_bilinearPolynomial' {F : Type*} [Field F] {m n k : ℕ} (T : Tensor m n k F)
    (o : Fin k) (u v : Fin (m + n)) :
    (T.bilinearPolynomial o).coeff (Hessian.pairMon u v) = pairCoeffF T o u v := by
  have h := Tensor.coeff_pairMon_bilinearPolynomial (fun _ _ _ => (0 : ℤ)) (0 : Tensor m n k F)
    (fun _ _ _ => by simp) o u v
  classical
  rw [Tensor.bilinearPolynomial_eq_sum]
  have hterm (i : Fin m) (j : Fin n) :
      ((T i j o • MvPolynomial.X (Fin.castAdd n i)) * MvPolynomial.X (Fin.natAdd m j) :
        MvPolynomial (Fin (m + n)) F).coeff (Hessian.pairMon u v) =
        if (Fin.castAdd n i = u ∧ Fin.natAdd m j = v) ∨ (Fin.castAdd n i = v ∧ Fin.natAdd m j = u)
        then T i j o else 0 := by
    rw [Algebra.smul_def, MvPolynomial.algebraMap_eq, MvPolynomial.C_mul_X_eq_monomial,
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, MvPolynomial.coeff_monomial, mul_one]
    change (if Hessian.pairMon (Fin.castAdd n i) (Fin.natAdd m j) = Hessian.pairMon u v
      then T i j o else 0) = _
    by_cases hp : Hessian.pairMon (Fin.castAdd n i) (Fin.natAdd m j) = Hessian.pairMon u v
    · have hq := Hessian.pairMon_eq_iff.mp hp
      simp only [hp, hq, ite_true]
    · have hq : ¬((Fin.castAdd n i = u ∧ Fin.natAdd m j = v) ∨
          (Fin.castAdd n i = v ∧ Fin.natAdd m j = u)) := fun h => hp (Hessian.pairMon_eq_iff.mpr h)
      simp only [hp, hq, ite_false]
  simp only [MvPolynomial.coeff_sum, hterm]
  have hne (i : Fin m) (j : Fin n) : Fin.castAdd n i ≠ Fin.natAdd m j := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  clear h
  induction u using Fin.addCases with
  | left i0 =>
    induction v using Fin.addCases with
    | left i1 =>
      simp only [pairCoeffF, Fin.addCases_left]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      simp [(hne _ _).symm]
    | right j1 =>
      simp only [pairCoeffF, Fin.addCases_left, Fin.addCases_right]
      rw [Finset.sum_eq_single i0 (fun i _ hi => Finset.sum_eq_zero fun j _ => by
        simp [hi, (hne _ _).symm]) (by simp)]
      rw [Finset.sum_eq_single j1 (fun j _ hj => by simp [hj, (hne _ _).symm]) (by simp)]
      simp [(hne _ _).symm]
  | right j0 =>
    induction v using Fin.addCases with
    | left i1 =>
      simp only [pairCoeffF, Fin.addCases_left, Fin.addCases_right]
      rw [Finset.sum_eq_single i1 (fun i _ hi => Finset.sum_eq_zero fun j _ => by
        simp [hi, (hne _ _).symm]) (by simp)]
      rw [Finset.sum_eq_single j0 (fun j _ hj => by simp [hj, (hne _ _).symm]) (by simp)]
      simp [(hne _ _).symm]
    | right j1 =>
      simp only [pairCoeffF, Fin.addCases_right]
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      simp [(hne _ _)]

/-- The integer structure constants of the complex numbers in the basis `1, i`. -/
def cplx : Tensor 2 2 2 ℤ := fun a b c =>
  if a = 0 ∧ b = 0 ∧ c = 0 then 1 else if a = 1 ∧ b = 1 ∧ c = 0 then -1
  else if ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0)) ∧ c = 1 then 1 else 0

theorem structureTensor_complex :
    structureTensor (ComplexNumbers.basis ℝ) = fun a b c => ((cplx a b c : ℤ) : ℝ) := by
  have h0 : ComplexNumbers.basis ℝ 0 = 1 := by
    rw [ComplexNumbers.basis, monicQuotientBasis_apply]
    simp
  have h1 : ComplexNumbers.basis ℝ 1 = AdjoinRoot.root _ := by
    rw [ComplexNumbers.basis, monicQuotientBasis_apply]
    simp
  have hsq : AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial ℝ) *
      AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial ℝ) = -1 := by
    have := AdjoinRoot.mk_self (f := (Polynomial.X ^ 2 + 1 : Polynomial ℝ))
    rw [map_add, map_pow, AdjoinRoot.mk_X, map_one] at this
    linear_combination this
  funext a b c
  simp only [structureTensor, bilinearTensor, LinearMap.mul_apply']
  fin_cases a <;> fin_cases b
  · simp only [Fin.zero_eta, h0, one_mul]
    rw [← h0, Module.Basis.repr_self]
    fin_cases c <;> simp [cplx]
  · simp only [Fin.zero_eta, Fin.mk_one, h0, one_mul]
    rw [Module.Basis.repr_self]
    fin_cases c <;> simp [cplx]
  · simp only [Fin.zero_eta, Fin.mk_one, h0, mul_one]
    rw [Module.Basis.repr_self]
    fin_cases c <;> simp [cplx]
  · simp only [Fin.mk_one, h1, hsq]
    rw [← h0, map_neg, Module.Basis.repr_self]
    fin_cases c <;> simp [cplx]

/-- A decomposition with three terms: `x_0 y_0`, `x_1 y_1`, `(x_0 + x_1)(y_0 + y_1)`. -/
def facA : Fin 3 → Fin 2 → ℤ := ![![1, 0], ![0, 1], ![1, 1]]

/-- Second factors. -/
def facB : Fin 3 → Fin 2 → ℤ := ![![1, 0], ![0, 1], ![1, 1]]

/-- Output coefficients. -/
def facC : Fin 3 → Fin 2 → ℤ := ![![1, -1], ![-1, -1], ![0, 1]]

theorem pc_lr (o i j : Fin 2) : pairCoeffF (fun a b c => ((cplx a b c : ℤ) : ℝ) : Tensor 2 2 2 ℝ) o
    (Fin.castAdd 2 i) (Fin.natAdd 2 j) = ((cplx i j o : ℤ) : ℝ) := by
  simp only [pairCoeffF, Fin.addCases_left, Fin.addCases_right]

theorem pc_rl (o i j : Fin 2) : pairCoeffF (fun a b c => ((cplx a b c : ℤ) : ℝ) : Tensor 2 2 2 ℝ) o
    (Fin.natAdd 2 j) (Fin.castAdd 2 i) = ((cplx i j o : ℤ) : ℝ) := by
  simp only [pairCoeffF, Fin.addCases_left, Fin.addCases_right]

theorem pc_ll (o i j : Fin 2) : pairCoeffF (fun a b c => ((cplx a b c : ℤ) : ℝ) : Tensor 2 2 2 ℝ) o
    (Fin.castAdd 2 i) (Fin.castAdd 2 j) = 0 := by
  simp only [pairCoeffF, Fin.addCases_left]

theorem pc_rr (o i j : Fin 2) : pairCoeffF (fun a b c => ((cplx a b c : ℤ) : ℝ) : Tensor 2 2 2 ℝ) o
    (Fin.natAdd 2 i) (Fin.natAdd 2 j) = 0 := by
  simp only [pairCoeffF, Fin.addCases_right]

-- one list of simp arguments serves both cases
set_option linter.unusedSimpArgs false in
/-- Every nonzero combination `μ_0 (x_0 y_0 - x_1 y_1) + μ_1 (x_0 y_1 + x_1 y_0)` has three linearly
independent rows of second derivatives, since `μ_0^2 + μ_1^2 > 0`. -/
theorem complex_pattern (μ : Fin 2 → ℝ) (hμ : μ ≠ 0) : ∃ ρ κ : Fin 3 → Fin (2 + 2),
    LinearIndependent ℝ fun a' b' : Fin 3 => (if ρ a' = κ b' then 2 else 1) *
      ∑ o, μ o * ((Tensor.bilinearPolynomial
        (fun a b c => ((cplx a b c : ℤ) : ℝ) : Tensor 2 2 2 ℝ)) o).coeff
          (Hessian.pairMon (ρ a') (κ b')) := by
  simp only [coeff_pairMon_bilinearPolynomial']
  by_cases h0 : μ 0 = 0
  · have h1 : μ 1 ≠ 0 := by
      intro h1
      exact hμ (funext fun i => by fin_cases i <;> assumption)
    refine ⟨![Fin.castAdd 2 0, Fin.castAdd 2 1, Fin.natAdd 2 0],
      ![Fin.natAdd 2 0, Fin.natAdd 2 1, Fin.castAdd 2 1], ?_⟩
    have hdet : (Matrix.of fun a' b' : Fin 3 =>
        (if (![Fin.castAdd 2 0, Fin.castAdd 2 1, Fin.natAdd 2 0] : Fin 3 → Fin (2 + 2)) a' =
          (![Fin.natAdd 2 0, Fin.natAdd 2 1, Fin.castAdd 2 1] : Fin 3 → Fin (2 + 2)) b'
          then (2 : ℝ) else 1) *
        ∑ o, μ o * pairCoeffF (fun a b c => ((cplx a b c : ℤ) : ℝ) : Tensor 2 2 2 ℝ) o
          ((![Fin.castAdd 2 0, Fin.castAdd 2 1, Fin.natAdd 2 0] : Fin 3 → Fin (2 + 2)) a')
          ((![Fin.natAdd 2 0, Fin.natAdd 2 1, Fin.castAdd 2 1] : Fin 3 → Fin (2 + 2)) b')).det
        ≠ 0 := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, pc_lr, pc_rl, pc_ll, pc_rr, Fin.sum_univ_two]
      norm_num [cplx, h0]
      exact h1
    exact Matrix.linearIndependent_rows_of_det_ne_zero hdet
  · refine ⟨![Fin.castAdd 2 0, Fin.castAdd 2 1, Fin.natAdd 2 0],
      ![Fin.natAdd 2 0, Fin.natAdd 2 1, Fin.castAdd 2 0], ?_⟩
    have hdet : (Matrix.of fun a' b' : Fin 3 =>
        (if (![Fin.castAdd 2 0, Fin.castAdd 2 1, Fin.natAdd 2 0] : Fin 3 → Fin (2 + 2)) a' =
          (![Fin.natAdd 2 0, Fin.natAdd 2 1, Fin.castAdd 2 0] : Fin 3 → Fin (2 + 2)) b'
          then (2 : ℝ) else 1) *
        ∑ o, μ o * pairCoeffF (fun a b c => ((cplx a b c : ℤ) : ℝ) : Tensor 2 2 2 ℝ) o
          ((![Fin.castAdd 2 0, Fin.castAdd 2 1, Fin.natAdd 2 0] : Fin 3 → Fin (2 + 2)) a')
          ((![Fin.natAdd 2 0, Fin.natAdd 2 1, Fin.castAdd 2 0] : Fin 3 → Fin (2 + 2)) b')).det
        ≠ 0 := by
      rw [Matrix.det_fin_three]
      simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, pc_lr, pc_rl, pc_ll, pc_rr, Fin.sum_univ_two]
      norm_num [cplx]
      intro h
      have h' : μ 0 * (μ 0 * μ 0 + μ 1 * μ 1) = 0 := by linear_combination -h
      rcases mul_eq_zero.mp h' with h2 | h2
      · exact h0 h2
      · have : 0 < μ 0 * μ 0 := mul_self_pos.mpr h0
        nlinarith [mul_self_nonneg (μ 1)]
    exact Matrix.linearIndependent_rows_of_det_ne_zero hdet

theorem main  :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.complexMultiplication ℝ)) = 3 := by
  have hb := quadraticComplexity_bilinearPolynomials_mul (ComplexNumbers.basis ℝ)
  rw [structureTensor_complex] at hb
  change StraightLine.quadraticComplexity
    (bilinearPolynomials (LinearMap.mul ℝ (ComplexNumbers ℝ))) = 3
  rw [hb]
  apply le_antisymm
  · exact (Tensor.quadraticComplexity_le_tensorRank _).trans
      (tensorRank_le_of_int ℝ cplx facA facB facC (by decide))
  · refine le_trans ?_ (Tensor.multiplicativeComplexity_le_quadraticComplexity _)
    exact succ_le_multiplicativeComplexity' (d := 2) (by norm_num) _
      (Tensor.exists_computableWithin_bilinearPolynomial _ _)
      (Tensor.bilinearPolynomial_isHomogeneous _)
      (Tensor.linearIndependent_bilinearPolynomial _ id ![0, 0] ![0, 1]
        (fun a b hab => by
          fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | simp [cplx])
        (fun a => by fin_cases a <;> simp [cplx]))
      complex_pattern

end ComplexNumbers.R010491