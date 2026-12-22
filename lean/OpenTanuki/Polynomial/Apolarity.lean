import OpenTanuki.Polynomial.Waring
import OpenTanuki.Polynomial.HilbertFunction
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! Apolarity for homogeneous forms. The apolar pairing pairs equal monomials with their
multifactorial and represents constant-coefficient differentiation followed by evaluation at zero.
The apolarity lemma identifies sums of powers with containment of the homogeneous vanishing ideal
of the coefficients of their linear forms in the apolar ideal. -/

namespace OpenTanuki

open MvPolynomial Finset

variable {F : Type*} [Field F] {n d r : ℕ}

local notation "P" => MvPolynomial (Fin n) F

/-- The operator `g(∂)` obtained by substituting commuting partial derivatives for the variables. -/
noncomputable def differentialOperator : P →ₐ[F] Module.End F P := by
  let derivative (i : Fin n) : Module.End F P := (pderiv i).toLinearMap
  let S := Subalgebra.centralizer F (Set.range derivative)
  have hs (i : Fin n) : derivative i ∈ S := by
    refine (Subalgebra.mem_centralizer_iff F).mpr ?_
    rintro _ ⟨j, rfl⟩
    exact LinearMap.ext (pderiv_comm j i)
  let Z := Subalgebra.center F S
  let generator (i : Fin n) : Z := ⟨⟨derivative i, hs i⟩, Subalgebra.mem_center_iff.mpr fun a =>
    Subtype.ext (((Subalgebra.mem_centralizer_iff F).mp a.property _ ⟨i, rfl⟩).symm)⟩
  exact S.val.comp (Z.val.comp (aeval generator))

@[simp] theorem differentialOperator_X (i : Fin n) :
    (differentialOperator (X i : P)) = (pderiv i).toLinearMap := by
  simp only [differentialOperator, AlgHom.comp_apply, aeval_X, Subalgebra.val_apply]

/-- The apolar pairing `⟨f,g⟩` between a form and a polynomial in the differential variables. -/
noncomputable def apolarPairing (f : P) : P →ₗ[F] F :=
  (Finsupp.linearCombination F (fun a => (expFactorial a : F) * f.coeff a)).comp
    (AddMonoidAlgebra.coeffLinearEquiv F).toLinearMap

theorem apolarPairing_monomial (f : P) (a : Fin n →₀ ℕ) (c : F) :
    apolarPairing f (monomial a c) = c * ((expFactorial a : F) * f.coeff a) := by
  change Finsupp.linearCombination F _ (Finsupp.single a c) = _
  rw [Finsupp.linearCombination_single, smul_eq_mul]

theorem apolarPairing_add (f g : P) : apolarPairing (f + g) = apolarPairing f + apolarPairing g := by
  apply LinearMap.ext
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial a c =>
    simp only [apolarPairing_monomial, LinearMap.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, mul_add]
  | add p q hp hq => simp only [map_add, hp, hq]

theorem apolarPairing_smul (c : F) (f : P) : apolarPairing (c • f) = c • apolarPairing f := by
  apply LinearMap.ext
  intro p
  induction p using MvPolynomial.induction_on' with
  | monomial a s =>
    simp only [apolarPairing_monomial, LinearMap.smul_apply, coeff_smul, smul_eq_mul]
    ring
  | add p q hp hq => simp only [map_add, hp, hq]

private theorem expFactorial_add_single (a : Fin n →₀ ℕ) (i : Fin n) :
    expFactorial (a + Finsupp.single i 1) = expFactorial a * (a i + 1) := by
  classical
  unfold expFactorial
  rw [← Finset.mul_prod_erase univ _ (mem_univ i), ← Finset.mul_prod_erase univ (fun j =>
    (a j).factorial) (mem_univ i)]
  have h : ∏ j ∈ univ.erase i, (((a + Finsupp.single i 1) : Fin n →₀ ℕ) j).factorial =
      ∏ j ∈ univ.erase i, (a j).factorial := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [Finsupp.single_eq_of_ne (Finset.ne_of_mem_erase hj)]
  rw [h, Finsupp.add_apply, Finsupp.single_eq_same, Nat.factorial_succ]
  ring

theorem apolarPairing_pderiv (f g : P) (i : Fin n) :
    apolarPairing (pderiv i f) g = apolarPairing f (g * X i) := by
  induction g using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [show monomial a c * (X i : P) = monomial (a + Finsupp.single i 1) c by
      rw [X, monomial_mul_monomial, mul_one]]
    simp only [apolarPairing_monomial, coeff_pderiv, expFactorial_add_single, Nat.cast_mul,
      Nat.cast_add, Nat.cast_one]
    ring
  | add p q hp hq => simp only [add_mul, map_add, hp, hq]

/-- The apolar pairing is the constant coefficient of the differentiated form. -/
theorem apolarPairing_eq_coeff_differentialOperator (f g : P) :
    apolarPairing f g = (differentialOperator g f).coeff 0 := by
  induction g using MvPolynomial.induction_on generalizing f with
  | C c =>
    change apolarPairing f (monomial 0 c) = _
    rw [apolarPairing_monomial, ← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    simp [expFactorial, smul_eq_mul]
  | add p q hp hq =>
    simp only [map_add, LinearMap.add_apply, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
  | mul_X g i hg =>
    rw [← apolarPairing_pderiv, hg, map_mul, differentialOperator_X, Module.End.mul_apply]
    rfl

/-- The polynomials annihilating `f` under the apolar pairing after multiplication by any test
polynomial. -/
noncomputable def apolarIdeal (f : P) : Ideal P where
  carrier := {g | ∀ q, apolarPairing f (q * g) = 0}
  zero_mem' := by simp
  add_mem' {g h} hg hh q := by simp only [mul_add, map_add, hg q, hh q, add_zero]
  smul_mem' p g hg q := by
    change apolarPairing f (q * (p * g)) = 0
    rw [← mul_assoc]
    exact hg (q * p)

theorem mem_apolarIdeal (f g : P) : g ∈ apolarIdeal f ↔ ∀ q, apolarPairing f (q * g) = 0 :=
  Iff.rfl

theorem apolarPairing_mul (f q g : P) :
    apolarPairing f (q * g) = apolarPairing (differentialOperator g f) q := by
  rw [apolarPairing_eq_coeff_differentialOperator, map_mul, Module.End.mul_apply,
    ← apolarPairing_eq_coeff_differentialOperator]

private theorem expFactorial_cast_ne_zero_of_degree_le (a : Fin n →₀ ℕ) (ha : a.degree ≤ d)
    (hd : (d.factorial : F) ≠ 0) : (expFactorial a : F) ≠ 0 := by
  have h₁ := Nat.prod_factorial_dvd_factorial_sum (univ : Finset (Fin n)) a
  change expFactorial a ∣ (∑ i, a i).factorial at h₁
  rw [← Finsupp.degree_eq_sum] at h₁
  obtain ⟨b, hb⟩ := h₁.trans (Nat.factorial_dvd_factorial ha)
  rw [hb, Nat.cast_mul] at hd
  exact left_ne_zero_of_mul hd

private theorem totalDegree_pderiv_le (p : P) (i : Fin n) :
    (pderiv i p).totalDegree ≤ p.totalDegree := by
  change (pderiv i p).support.sup Finsupp.degree ≤ _
  rw [Finset.sup_le_iff]
  intro a ha
  by_contra! h
  have h' : p.totalDegree < (a + Finsupp.single i 1).degree := by
    rw [map_add, Finsupp.degree_single]
    omega
  exact (mem_support_iff.mp ha) (by
    rw [coeff_pderiv, coeff_eq_zero_of_totalDegree_lt h', zero_mul])

/-- Applying a constant-coefficient differential operator does not raise total degree. -/
theorem differentialOperator_totalDegree_le (g f : P) :
    (differentialOperator g f).totalDegree ≤ f.totalDegree := by
  induction g using MvPolynomial.induction_on generalizing f with
  | C c =>
    rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]
    change (c • f).totalDegree ≤ _
    rw [← MvPolynomial.C_mul']
    exact (totalDegree_mul _ _).trans (by simp only [totalDegree_C, zero_add, le_refl])
  | add p q hp hq =>
    rw [map_add, LinearMap.add_apply]
    exact (totalDegree_add _ _).trans (max_le (hp f) (hq f))
  | mul_X p i hp =>
    rw [map_mul, Module.End.mul_apply, differentialOperator_X]
    exact (hp (pderiv i f)).trans (totalDegree_pderiv_le f i)

/-- The apolar ideal is the differential annihilator when the factorial of a degree bound
for the form is nonzero in the coefficient field. -/
theorem mem_apolarIdeal_iff_differentialOperator_eq_zero_of_totalDegree_le (f g : P)
    (hf : f.totalDegree ≤ d) (hd : (d.factorial : F) ≠ 0) :
    g ∈ apolarIdeal f ↔ differentialOperator g f = 0 := by
  simp only [mem_apolarIdeal, apolarPairing_mul]
  constructor
  · intro h
    apply MvPolynomial.ext
    intro a
    by_cases ha : a.degree ≤ d
    · have ha' := h (monomial a 1)
      rw [apolarPairing_monomial, one_mul, mul_eq_zero] at ha'
      simpa using ha'.resolve_left (expFactorial_cast_ne_zero_of_degree_le a ha hd)
    · have hlt : (differentialOperator g f).totalDegree < a.degree :=
        (differentialOperator_totalDegree_le g f).trans_lt (hf.trans_lt (lt_of_not_ge ha))
      simpa using coeff_eq_zero_of_totalDegree_lt hlt
  · intro h q
    rw [h]
    induction q using MvPolynomial.induction_on' with
    | monomial a c => simp [apolarPairing_monomial]
    | add p q hp hq => simp only [map_add, hp, hq, add_zero]

/-- In characteristic zero the apolar ideal is the annihilator for differentiation. -/
theorem mem_apolarIdeal_iff_differentialOperator_eq_zero [CharZero F] (f g : P) :
    g ∈ apolarIdeal f ↔ differentialOperator g f = 0 :=
  mem_apolarIdeal_iff_differentialOperator_eq_zero_of_totalDegree_le f g le_rfl
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))

theorem apolarPairing_homogeneousComponent {f : P} (hf : f.IsHomogeneous d) (g : P) :
    apolarPairing f (homogeneousComponent d g) = apolarPairing f g := by
  induction g using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    split_ifs with ha
    · rfl
    · rw [map_zero, apolarPairing_monomial, hf.coeff_eq_zero (Ne.symm ha), mul_zero, mul_zero]
  | add p q hp hq => simp only [map_add, hp, hq]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The ideal of a homogeneous form is closed under taking homogeneous components. -/
theorem apolarIdeal_isHomogeneous {f : P} (hf : f.IsHomogeneous d) :
    (apolarIdeal f).IsHomogeneous (homogeneousSubmodule (Fin n) F) := by
  intro k g hg
  simp only [DirectSum.decompose, Equiv.coe_fn_mk, decomposition.decompose'_apply]
  intro q
  induction q using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [add_mul, map_add, hp, hq, add_zero]
  | monomial a c =>
    have ha : (monomial a c : P).IsHomogeneous a.degree := isHomogeneous_monomial _ rfl
    rw [← apolarPairing_homogeneousComponent hf,
      homogeneousComponent_mul_of_isHomogeneous ha]
    split_ifs with hle
    · rw [homogeneousComponent_of_mem (homogeneousComponent_mem k g)]
      split_ifs with hk
      · have h := homogeneousComponent_mul_of_isHomogeneous (d := d) (q := g) ha
        simp only [hle, ↓reduceIte] at h
        rw [← hk, ← h, apolarPairing_homogeneousComponent hf]
        exact hg (monomial a c)
      · rw [mul_zero, map_zero]
    · exact map_zero _

/-- Differential operators of degree greater than that of a form belong to its apolar ideal. -/
theorem mem_apolarIdeal_of_degree_lt {f g : P} {k : ℕ}
    (hf : f.IsHomogeneous d) (hg : g.IsHomogeneous k) (hdk : d < k) :
    g ∈ apolarIdeal f := by
  intro q
  rw [mul_comm, ← apolarPairing_homogeneousComponent hf, homogeneousComponent_mul_of_isHomogeneous hg]
  simp only [not_le.mpr hdk, ↓reduceIte, map_zero]

theorem linearForm_isHomogeneous (ℓ : Fin n → F) : (linearForm ℓ).IsHomogeneous 1 := by
  exact IsHomogeneous.sum _ _ _ fun i _ => isHomogeneous_C_mul_X (ℓ i) i

/-- The pairing of a power of a linear form with an operator is evaluation of its component of
matching degree, scaled by the factorial of that degree. -/
theorem apolarPairing_linearForm_pow (ℓ : Fin n → F) (g : P) :
    apolarPairing (linearForm ℓ ^ d) g =
      (d.factorial : F) * eval ℓ (homogeneousComponent d g) := by
  induction g using MvPolynomial.induction_on' with
  | monomial a c =>
    rw [apolarPairing_monomial, homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    split_ifs with ha
    · rw [expFactorial_mul_coeff_linearForm_pow ℓ d a (by simpa only [Finsupp.degree_eq_sum] using ha.symm),
        eval_monomial, Finsupp.prod_fintype _ _ (fun i => pow_zero (ℓ i))]
      ring
    · have h := (linearForm_isHomogeneous ℓ).pow d
      rw [one_mul] at h
      rw [h.coeff_eq_zero (Ne.symm ha), map_zero, mul_zero, mul_zero, mul_zero]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add]

private theorem apolarPairing_sum_smul {ι : Type*} (s : Finset ι) (c : ι → F) (g : ι → P) :
    apolarPairing (∑ i ∈ s, c i • g i) = ∑ i ∈ s, c i • apolarPairing (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    apply LinearMap.ext
    intro p
    induction p using MvPolynomial.induction_on' with
    | monomial a c => simp [apolarPairing_monomial]
    | add p q hp hq => simp only [map_add, hp, hq]
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi, apolarPairing_add, apolarPairing_smul, ih]

/-- The homogeneous vanishing ideal of the given vectors, which represents their projective
points when the vectors are nonzero. -/
noncomputable def pointVanishingIdeal (ℓ : Fin r → Fin n → F) :
    HomogeneousIdeal (homogeneousSubmodule (Fin n) F) :=
  (⨅ t, RingHom.ker (eval (ℓ t))).homogeneousCore (homogeneousSubmodule (Fin n) F)

theorem mem_pointVanishingIdeal_iff {ℓ : Fin r → Fin n → F} {g : P} :
    g ∈ pointVanishingIdeal ℓ ↔ ∀ k t, eval (ℓ t) (homogeneousComponent k g) = 0 := by
  constructor
  · intro h k t
    have hk := homogeneousComponent_mem_of_mem (pointVanishingIdeal ℓ).isHomogeneous h k
    exact Ideal.mem_iInf.mp (Ideal.toIdeal_homogeneousCore_le _ _ hk) t
  · intro h
    refine (MvPolynomial.mem_iff_homogeneousComponent_mem (pointVanishingIdeal ℓ).isHomogeneous g).mpr ?_
    intro k
    exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨k, homogeneousComponent_mem k g⟩
      (Ideal.mem_iInf.mpr (h k))

theorem mem_pointVanishingIdeal_iff_of_isHomogeneous {ℓ : Fin r → Fin n → F} {g : P}
    (hg : g.IsHomogeneous d) : g ∈ pointVanishingIdeal ℓ ↔ ∀ t, eval (ℓ t) g = 0 := by
  constructor
  · intro h t
    simpa only [homogeneousComponent_eq_self hg] using mem_pointVanishingIdeal_iff.mp h d t
  · intro h
    exact Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d, hg⟩ (Ideal.mem_iInf.mpr h)

private theorem apolarPairing_eq_on_homogeneous {f g : P} (hf : f.IsHomogeneous d)
    (hg : g.IsHomogeneous d) (hd : (d.factorial : F) ≠ 0)
    (h : ∀ q : P, q.IsHomogeneous d → apolarPairing f q = apolarPairing g q) : f = g := by
  apply MvPolynomial.ext
  intro a
  by_cases ha : a.degree = d
  · have h₁ := expFactorial_cast_ne_zero_of_degree_le a ha.le hd
    have h₂ := h (monomial a 1) (isHomogeneous_monomial 1 ha)
    simp only [apolarPairing_monomial, one_mul] at h₂
    exact mul_left_cancel₀ h₁ h₂
  · rw [hf.coeff_eq_zero ha, hg.coeff_eq_zero ha]

/-- A form belongs to the span of the specified powers exactly when their points are apolar to it. -/
theorem apolarity_lemma {f : P} (hf : f.IsHomogeneous d) (hd : (d.factorial : F) ≠ 0)
    (ℓ : Fin r → Fin n → F) :
    (pointVanishingIdeal ℓ).toIdeal ≤ apolarIdeal f ↔
      ∃ c : Fin r → F, f = ∑ t, C (c t) * linearForm (ℓ t) ^ d := by
  classical
  constructor
  · intro h
    let H := homogeneousSubmodule (Fin n) F d
    let e (t : Fin r) : H →ₗ[F] F := (aeval (ℓ t)).toLinearMap.comp H.subtype
    let L : H →ₗ[F] F := (apolarPairing f).comp H.subtype
    have hker : ⨅ t, LinearMap.ker (e t) ≤ LinearMap.ker L := by
      intro q hq
      have hV : (q : P) ∈ pointVanishingIdeal ℓ := by
        refine Ideal.mem_homogeneousCore_of_homogeneous_of_mem ⟨d, q.property⟩ ?_
        apply Ideal.mem_iInf.mpr
        intro t
        change eval (ℓ t) (q : P) = 0
        have ht := (Submodule.mem_iInf _).mp hq t
        change e t q = 0 at ht
        simpa only [e, LinearMap.comp_apply, Submodule.subtype_apply, AlgHom.toLinearMap_apply,
          aeval_eq_eval] using ht
      simpa only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, L, one_mul]
        using (mem_apolarIdeal f q).mp (h hV) 1
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp (mem_span_of_iInf_ker_le_ker hker)
    refine ⟨fun t => c t / (d.factorial : F), ?_⟩
    refine apolarPairing_eq_on_homogeneous hf ?_ hd ?_
    · apply IsHomogeneous.sum
      intro t _
      simpa only [one_mul] using
        ((linearForm_isHomogeneous (ℓ t)).pow d).C_mul (c t / (d.factorial : F))
    · intro q hq
      have hcq := congrArg (fun φ : H →ₗ[F] F => φ (⟨q, hq⟩ : H)) hc
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
        Submodule.subtype_apply, AlgHom.toLinearMap_apply, aeval_eq_eval, L, e,
        MvPolynomial.C_mul', apolarPairing_sum_smul, apolarPairing_linearForm_pow,
        smul_eq_mul, homogeneousComponent_eq_self hq,
        ← mul_assoc, div_mul_cancel₀ _ hd] using hcq.symm
  · rintro ⟨c, rfl⟩ g hg q
    simp only [MvPolynomial.C_mul', apolarPairing_sum_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, apolarPairing_linearForm_pow]
    apply sum_eq_zero
    intro t _
    have hqg := (pointVanishingIdeal ℓ).toIdeal.mul_mem_left q hg
    rw [mem_pointVanishingIdeal_iff.mp (show q * g ∈ pointVanishingIdeal ℓ from hqg) d t]
    simp only [mul_zero, smul_zero]

end OpenTanuki
