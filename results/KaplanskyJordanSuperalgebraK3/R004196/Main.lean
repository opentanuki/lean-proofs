import Catalogue.KaplanskyJordanSuperalgebraK3
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.Hessian
import OpenTanuki.Complexity.Taylor
import Mathlib.Basic.Complex.Basic

namespace KaplanskyJordanSuperalgebraK3.R004196
open OpenTanuki Catalogue

/-- If `d ≥ 1` linearly independent quadratic forms are such that no nonzero combination of them
has a Hessian pattern of size at most two, every program for them uses more than `d` products:
with `d` products the products would span the same space as the forms, so one product of two
linear forms would be a nonzero combination of them, and a product has Hessian rank at most two. -/
theorem succ_le_multiplicativeComplexity {F : Type*} [Field F] {N d : ℕ} (hd : 0 < d)
    (f : Fin d → MvPolynomial (Fin N) F)
    (hne : ∃ c, StraightLine.ComputableWithin StraightLine.Costs.multiplicative f c)
    (hhom : ∀ o, (f o).IsHomogeneous 2) (hli : LinearIndependent F f)
    (hpat : ∀ μ : Fin d → F, μ ≠ 0 → ∃ ρ κ : Fin 3 → Fin N, (∀ a, ρ a ≠ κ a) ∧
      (∀ a b, a ≠ b → ∑ o, μ o * (f o).coeff (Hessian.pairMon (ρ a) (κ b)) = 0) ∧
      (∀ a, ∑ o, μ o * (f o).coeff (Hessian.pairMon (ρ a) (κ a)) ≠ 0)) :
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
  have hcd : P.cost StraightLine.Costs.multiplicative = d := by omega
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
  obtain ⟨ρ, κ, hρκ, hz, hnz⟩ := hpat μ hμ0
  let g : Fin 1 → MvPolynomial (Fin N) F := fun _ => a t0 * b t0
  have hq : StraightLine.QuadraticWithin g 1 :=
    ⟨fun _ => a t0, fun _ => b t0, fun _ => ha t0, fun _ => hb t0,
      fun _ => Submodule.subset_span ⟨0, rfl⟩⟩
  have hg1 : StraightLine.multiplicativeComplexity g ≤ 1 := Nat.sInf_le hq.computableWithin
  have hcoef (u v : Fin N) : ∑ o : Fin 1, (1 : F) * (g o).coeff (Hessian.pairMon u v) =
      ∑ o, μ o * (f o).coeff (Hessian.pairMon u v) := by
    simp only [g, one_mul, Finset.univ_unique, Finset.sum_singleton, ← hμ,
      MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul]
  have h3 := Hessian.le_twice_multiplicativeComplexity g ⟨1, hq.computableWithin⟩ (fun _ => 1)
    ρ κ hρκ (fun a' b' hab => by rw [hcoef]; exact hz a' b' hab)
    (fun a' => by rw [hcoef]; exact hnz a')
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


-- one list of simp arguments serves every case, and not every case needs all of them
set_option linter.unusedSimpArgs false in
/-- The Hessian patterns of the combinations of the outputs of `K_3`: for `μ_e ≠ 0` the pairs
`(z, w')`, `(w, z')`, `(w', z)`; for `μ_e = 0` and `μ_z ≠ 0` the pairs `(e, z')`, `(z, e')`,
`(z', e)`; for `μ_e = 0` and `μ_w ≠ 0` the same with `w`. -/
theorem kaplansky_pattern [Invertible (2 : ℂ)] (μ : Fin 3 → ℂ) (hμ : μ ≠ 0) :
    ∃ ρ κ : Fin 3 → Fin (3 + 3), (∀ a, ρ a ≠ κ a) ∧
      (∀ a b, a ≠ b → ∑ o, μ o * ((KaplanskyJordanSuperalgebraK3.tensor ℂ).bilinearPolynomial o).coeff
        (Hessian.pairMon (ρ a) (κ b)) = 0) ∧
      (∀ a, ∑ o, μ o * ((KaplanskyJordanSuperalgebraK3.tensor ℂ).bilinearPolynomial o).coeff
        (Hessian.pairMon (ρ a) (κ a)) ≠ 0) := by
  have h2 : (⅟2 : ℂ) ≠ 0 := by rw [invOf_eq_inv]; norm_num
  simp only [coeff_pairMon_bilinearPolynomial']
  have hl (i j : Fin 3) (o : Fin 3) : pairCoeffF (KaplanskyJordanSuperalgebraK3.tensor ℂ) o
      (Fin.castAdd 3 i) (Fin.natAdd 3 j) = KaplanskyJordanSuperalgebraK3.tensor ℂ i j o := by
    simp only [pairCoeffF, Fin.addCases_left, Fin.addCases_right]
  have hr (i j : Fin 3) (o : Fin 3) : pairCoeffF (KaplanskyJordanSuperalgebraK3.tensor ℂ) o
      (Fin.natAdd 3 j) (Fin.castAdd 3 i) = KaplanskyJordanSuperalgebraK3.tensor ℂ i j o := by
    simp only [pairCoeffF, Fin.addCases_left, Fin.addCases_right]
  have hll (i j : Fin 3) (o : Fin 3) : pairCoeffF (KaplanskyJordanSuperalgebraK3.tensor ℂ) o
      (Fin.castAdd 3 i) (Fin.castAdd 3 j) = 0 := by
    simp only [pairCoeffF, Fin.addCases_left]
  have hrr (i j : Fin 3) (o : Fin 3) : pairCoeffF (KaplanskyJordanSuperalgebraK3.tensor ℂ) o
      (Fin.natAdd 3 i) (Fin.natAdd 3 j) = 0 := by
    simp only [pairCoeffF, Fin.addCases_right]
  by_cases h0 : μ 0 = 0
  · by_cases h1 : μ 1 = 0
    · have h2' : μ 2 ≠ 0 := by
        intro h2'
        exact hμ (funext fun i => by fin_cases i <;> assumption)
      refine ⟨![Fin.castAdd 3 0, Fin.castAdd 3 2, Fin.natAdd 3 2],
        ![Fin.natAdd 3 2, Fin.natAdd 3 0, Fin.castAdd 3 0], ?_, ?_, ?_⟩
      · intro a; fin_cases a <;> decide
      · intro a b hab
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
          (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hl, hr, hll, hrr]; simp [KaplanskyJordanSuperalgebraK3.tensor, Fin.sum_univ_three, h0, h1])
      · intro a
        fin_cases a <;>
          (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hl, hr, hll, hrr]; simp [KaplanskyJordanSuperalgebraK3.tensor, Fin.sum_univ_three, h0, h1, h2', h2])
    · refine ⟨![Fin.castAdd 3 0, Fin.castAdd 3 1, Fin.natAdd 3 1],
        ![Fin.natAdd 3 1, Fin.natAdd 3 0, Fin.castAdd 3 0], ?_, ?_, ?_⟩
      · intro a; fin_cases a <;> decide
      · intro a b hab
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
          (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hl, hr, hll, hrr]; simp [KaplanskyJordanSuperalgebraK3.tensor, Fin.sum_univ_three, h0])
      · intro a
        fin_cases a <;>
          (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hl, hr, hll, hrr]; simp [KaplanskyJordanSuperalgebraK3.tensor, Fin.sum_univ_three, h0, h1, h2])
  · refine ⟨![Fin.castAdd 3 1, Fin.castAdd 3 2, Fin.natAdd 3 2],
      ![Fin.natAdd 3 2, Fin.natAdd 3 1, Fin.castAdd 3 1], ?_, ?_, ?_⟩
    · intro a; fin_cases a <;> decide
    · intro a b hab
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
        (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hl, hr, hll, hrr]; simp [KaplanskyJordanSuperalgebraK3.tensor, Fin.sum_univ_three])
    · intro a
      fin_cases a <;> (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hl, hr, hll, hrr]; simp [KaplanskyJordanSuperalgebraK3.tensor, Fin.sum_univ_three, h0])

/-- The three outputs of `K_3` are linearly independent. -/
theorem kaplansky_linearIndependent [Invertible (2 : ℂ)] :
    LinearIndependent ℂ (KaplanskyJordanSuperalgebraK3.tensor ℂ).bilinearPolynomial :=
  Tensor.linearIndependent_bilinearPolynomial _ id ![1, 0, 0] ![2, 1, 2]
    (fun a b hab => by
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab |
        simp [KaplanskyJordanSuperalgebraK3.tensor])
    (fun a => by fin_cases a <;> simp [KaplanskyJordanSuperalgebraK3.tensor])


theorem main [Invertible (2 : ℂ)] :
    4 ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.kaplanskySuperalgebraMultiplication ℂ)) := by
  have hb : StraightLine.multiplicativeComplexity
      (bilinearPolynomials (kaplanskySuperalgebraMultiplication ℂ)) =
      StraightLine.multiplicativeComplexity
        (KaplanskyJordanSuperalgebraK3.tensor ℂ).bilinearPolynomial :=
    Phase1.multiplicativeComplexity_bilinearPolynomials_structAlg _
  rw [hb]
  exact succ_le_multiplicativeComplexity (d := 3) (by norm_num) _
    ((KaplanskyJordanSuperalgebraK3.tensor ℂ).exists_computableWithin_bilinearPolynomial _)
    (Tensor.bilinearPolynomial_isHomogeneous _) kaplansky_linearIndependent kaplansky_pattern

end KaplanskyJordanSuperalgebraK3.R004196