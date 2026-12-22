import OpenTanuki.Complexity.Division
import Mathlib.RingTheory.PowerSeries.Inverse

/-! Over an infinite field, a finite family of rational functions is regular at a common
point where each nonzero member has nonzero value. The localization at such a point embeds
into the field of rational functions and admits a formal Taylor expansion along the line
from the point to the vector of indeterminates. -/

namespace OpenTanuki.StraightLine.Division

variable {F : Type*} [Field F] {n m : ℕ}

/-- The polynomials that do not vanish at `a` form the denominator submonoid at `a`. -/
def regularDenominators (a : Fin n → F) : Submonoid (MvPolynomial (Fin n) F) where
  carrier := {p | MvPolynomial.eval a p ≠ 0}
  one_mem' := by simp
  mul_mem' hp hq := by
    exact fun h => mul_ne_zero hp hq ((map_mul (MvPolynomial.eval a) _ _).symm.trans h)

/-- The ring of rational functions regular at `a`. -/
abbrev RegularAt (a : Fin n → F) := Localization (regularDenominators a)

private theorem regularDenominators_le_nonZeroDivisors (a : Fin n → F) :
    regularDenominators a ≤ nonZeroDivisors (MvPolynomial (Fin n) F) := by
  intro p hp
  apply mem_nonZeroDivisors_iff_ne_zero.mpr
  intro h
  exact hp (h.symm ▸ map_zero (MvPolynomial.eval a))

/-- The localization at `a` maps to the field of rational functions. -/
noncomputable def regularAtToRatFun (a : Fin n → F) : RegularAt a →+* RatFun n F :=
  IsLocalization.lift (M := regularDenominators a) (g := algebraMap (MvPolynomial (Fin n) F) _)
    fun q => IsLocalization.map_units (RatFun n F)
      (⟨q, regularDenominators_le_nonZeroDivisors a q.2⟩ : nonZeroDivisors (MvPolynomial (Fin n) F))

@[simp] theorem regularAtToRatFun_algebraMap (a : Fin n → F) (p : MvPolynomial (Fin n) F) :
    regularAtToRatFun a (algebraMap _ _ p) = algebraMap (MvPolynomial (Fin n) F) (RatFun n F) p :=
  IsLocalization.lift_eq _ p

/-- The map from the localization at `a` to the rational function field is injective. -/
theorem regularAtToRatFun_injective (a : Fin n → F) : Function.Injective (regularAtToRatFun a) := by
  refine IsLocalization.injective_of_map_algebraMap_zero (M := regularDenominators a)
    (RegularAt a) (regularAtToRatFun a) fun p hp => ?_
  have hp' : p = 0 := IsFractionRing.injective (MvPolynomial (Fin n) F) (RatFun n F) (by
    rwa [regularAtToRatFun_algebraMap, ← map_zero (algebraMap (MvPolynomial (Fin n) F) (RatFun n F))] at hp)
  rw [hp', map_zero]

@[simp] theorem regularAtToRatFun_mk' (a : Fin n → F) (p : MvPolynomial (Fin n) F)
    (q : regularDenominators a) :
    regularAtToRatFun a (IsLocalization.mk' (RegularAt a) p q) =
      algebraMap _ _ p / algebraMap _ _ (q : MvPolynomial (Fin n) F) := by
  apply (eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors
    (regularDenominators_le_nonZeroDivisors a q.2))).mpr
  simpa only [map_mul, regularAtToRatFun_algebraMap] using
    congrArg (regularAtToRatFun a) (IsLocalization.mk'_spec (RegularAt a) p q)

/-- A finite family of rational functions has a common regular point at which each nonzero
member lifts to a unit. -/
theorem exists_regularAt [Infinite F] {ι : Type*} [Fintype ι] (w : ι → RatFun n F) :
    ∃ (a : Fin n → F) (v : ι → RegularAt a), (∀ i, regularAtToRatFun a (v i) = w i) ∧
      (∀ i, w i ≠ 0 → IsUnit (v i)) := by
  classical
  choose p q hq hfrac using fun i => IsFractionRing.div_surjective (MvPolynomial (Fin n) F) (w i)
  let p' (i : ι) := if p i = 0 then 1 else p i
  have hprod : ∏ i, (q i * p' i) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ =>
      mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp (hq i)) ?_
    dsimp only [p']
    split_ifs <;> simp_all
  obtain ⟨a, ha⟩ : ∃ a : Fin n → F, MvPolynomial.eval a (∏ i, (q i * p' i)) ≠ 0 := by
    by_contra! h
    apply hprod
    exact MvPolynomial.funext fun a => (h a).trans (map_zero _).symm
  have hprod' : ∏ i, (MvPolynomial.eval a (q i) * MvPolynomial.eval a (p' i)) ≠ 0 := by
    simpa only [map_prod, map_mul] using ha
  have hi (i : ι) : MvPolynomial.eval a (q i) ≠ 0 ∧ MvPolynomial.eval a (p' i) ≠ 0 :=
    mul_ne_zero_iff.mp (Finset.prod_ne_zero_iff.mp hprod' i (Finset.mem_univ i))
  let den (i : ι) : regularDenominators a := ⟨q i, (hi i).1⟩
  refine ⟨a, fun i => IsLocalization.mk' (RegularAt a) (p i) (den i), ?_, ?_⟩
  · intro i
    rw [regularAtToRatFun_mk']
    exact hfrac i
  · intro i hw
    have hp : p i ≠ 0 := by
      intro hz
      exact hw (by simpa only [hz, map_zero, zero_div] using (hfrac i).symm)
    have hp' : p i ∈ regularDenominators a := by
      change MvPolynomial.eval a (p i) ≠ 0
      simpa only [p', ite_eq_right hp] using (hi i).2
    have hu : IsUnit (IsLocalization.mk' (RegularAt a) (p i) (den i) *
        algebraMap _ _ (q i)) := by
      rw [IsLocalization.mk'_spec]
      exact IsLocalization.map_units (RegularAt a) (⟨p i, hp'⟩ : regularDenominators a)
    exact isUnit_of_mul_isUnit_left hu

/-- All final values of a program admit simultaneous regular lifts, with units for its
nonzero values. -/
theorem Program.exists_regularAt [Infinite F] (P : Program F n m) :
    ∃ (a : Fin n → F) (v : Fin m → RegularAt a),
      (∀ i, regularAtToRatFun a (v i) = P.run (vars n F) i) ∧
      (∀ i, P.run (vars n F) i ≠ 0 → IsUnit (v i)) :=
  Division.exists_regularAt (P.run (vars n F))

/-- Polynomial substitution sends each variable to `aᵢ + t * (Xᵢ - aᵢ)`. -/
noncomputable def polynomialTaylorPolynomial (a : Fin n → F) :
    MvPolynomial (Fin n) F →+* Polynomial (MvPolynomial (Fin n) F) :=
  MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C) fun i =>
    Polynomial.C (MvPolynomial.C (a i)) +
      Polynomial.X * Polynomial.C (MvPolynomial.X i - MvPolynomial.C (a i))

@[simp] theorem polynomialTaylorPolynomial_C (a : Fin n → F) (c : F) :
    polynomialTaylorPolynomial a (MvPolynomial.C c) = Polynomial.C (MvPolynomial.C c) := by
  simp [polynomialTaylorPolynomial]

@[simp] theorem polynomialTaylorPolynomial_X (a : Fin n → F) (i : Fin n) :
    polynomialTaylorPolynomial a (MvPolynomial.X i) = Polynomial.C (MvPolynomial.C (a i)) +
      Polynomial.X * Polynomial.C (MvPolynomial.X i - MvPolynomial.C (a i)) := by
  simp [polynomialTaylorPolynomial]

/-- Evaluating the line substitution at `t = 1` recovers the original polynomial. -/
theorem polynomialTaylorPolynomial_eval_one (a : Fin n → F) (p : MvPolynomial (Fin n) F) :
    (polynomialTaylorPolynomial a p).eval 1 = p := by
  have h : (Polynomial.evalRingHom 1).comp (polynomialTaylorPolynomial a) =
      RingHom.id (MvPolynomial (Fin n) F) := by
    apply MvPolynomial.ringHom_ext
    · intro c
      simp
    · intro i
      simp
  exact RingHom.congr_fun h p

/-- The degree in the line parameter is at most the original total degree. -/
theorem polynomialTaylorPolynomial_natDegree_le (a : Fin n → F) (p : MvPolynomial (Fin n) F) :
    (polynomialTaylorPolynomial a p).natDegree ≤ p.totalDegree := by
  have hvar (i : Fin n) : (polynomialTaylorPolynomial a (MvPolynomial.X i)).natDegree ≤ 1 := by
    rw [polynomialTaylorPolynomial_X, Polynomial.natDegree_C_add]
    exact Polynomial.natDegree_mul_le_of_le Polynomial.natDegree_X_le
      (le_of_eq (Polynomial.natDegree_C _))
  conv_lhs => rw [MvPolynomial.as_sum p, map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro s hs
  refine le_trans ?_ (MvPolynomial.le_totalDegree hs)
  have hmon : polynomialTaylorPolynomial a (MvPolynomial.monomial s (p.coeff s)) =
      Polynomial.C (MvPolynomial.C (p.coeff s)) *
        ∏ i ∈ s.support, polynomialTaylorPolynomial a (MvPolynomial.X i) ^ s i := by
    simp only [polynomialTaylorPolynomial, MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply,
      Finsupp.prod, MvPolynomial.eval₂Hom_X']
  rw [hmon, Finsupp.sum]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_prod_le _ _).trans ?_
  exact Finset.sum_le_sum fun i _ => by
    simpa only [Nat.mul_one] using Polynomial.natDegree_pow_le_of_le (s i) (hvar i)

/-- The line substitution for polynomials, viewed as formal power series. -/
noncomputable def polynomialTaylor (a : Fin n → F) :
    MvPolynomial (Fin n) F →+* PowerSeries (MvPolynomial (Fin n) F) :=
  Polynomial.coeToPowerSeries.ringHom.comp (polynomialTaylorPolynomial a)

theorem polynomialTaylor_eq_coe (a : Fin n → F) (p : MvPolynomial (Fin n) F) :
    polynomialTaylor a p = (polynomialTaylorPolynomial a p : PowerSeries _) := rfl

@[simp] theorem polynomialTaylor_C (a : Fin n → F) (c : F) :
    polynomialTaylor a (MvPolynomial.C c) = PowerSeries.C (MvPolynomial.C c) := by
  simp [polynomialTaylor_eq_coe]

@[simp] theorem polynomialTaylor_X (a : Fin n → F) (i : Fin n) :
    polynomialTaylor a (MvPolynomial.X i) = PowerSeries.C (MvPolynomial.C (a i)) +
      PowerSeries.X * PowerSeries.C (MvPolynomial.X i - MvPolynomial.C (a i)) := by
  simp [polynomialTaylor_eq_coe]

/-- The constant term of the line substitution is evaluation at the starting point. -/
theorem polynomialTaylor_constantCoeff (a : Fin n → F) (p : MvPolynomial (Fin n) F) :
    PowerSeries.constantCoeff (polynomialTaylor a p) = MvPolynomial.C (MvPolynomial.eval a p) := by
  have h : PowerSeries.constantCoeff.comp (polynomialTaylor a) =
      MvPolynomial.C.comp (MvPolynomial.eval a) := by
    apply MvPolynomial.ringHom_ext <;> simp
  exact RingHom.congr_fun h p

/-- Evaluation at `a` extends to its ring of regular rational functions. -/
noncomputable def regularAtEval (a : Fin n → F) : RegularAt a →+* F :=
  IsLocalization.lift (M := regularDenominators a) (g := MvPolynomial.eval a) fun q =>
    isUnit_iff_ne_zero.mpr q.2

@[simp] theorem regularAtEval_algebraMap (a : Fin n → F) (p : MvPolynomial (Fin n) F) :
    regularAtEval a (algebraMap _ _ p) = MvPolynomial.eval a p := IsLocalization.lift_eq _ p

/-- Taylor expansion extends the line substitution to all rational functions regular at `a`. -/
noncomputable def regularAtTaylor (a : Fin n → F) :
    RegularAt a →+* PowerSeries (MvPolynomial (Fin n) F) :=
  IsLocalization.lift (M := regularDenominators a) (g := polynomialTaylor a) fun q => by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    rw [polynomialTaylor_constantCoeff]
    exact (isUnit_iff_ne_zero.mpr q.2).map MvPolynomial.C

@[simp] theorem regularAtTaylor_algebraMap (a : Fin n → F) (p : MvPolynomial (Fin n) F) :
    regularAtTaylor a (algebraMap _ _ p) = polynomialTaylor a p := IsLocalization.lift_eq _ p

/-- The constant Taylor coefficient of a regular rational function is its value at `a`. -/
theorem regularAtTaylor_constantCoeff (a : Fin n → F) (z : RegularAt a) :
    PowerSeries.constantCoeff (regularAtTaylor a z) = MvPolynomial.C (regularAtEval a z) := by
  have h : PowerSeries.constantCoeff.comp (regularAtTaylor a) = MvPolynomial.C.comp (regularAtEval a) := by
    apply IsLocalization.ringHom_ext (regularDenominators a)
    apply RingHom.ext
    intro p
    simp [polynomialTaylor_constantCoeff]
  exact RingHom.congr_fun h z

end OpenTanuki.StraightLine.Division
