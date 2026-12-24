import Catalogue.QuadraticOrders
import Catalogue.Properties.Support.Rings
import Mathlib.Algebra.QuadraticAlgebra.Int
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Rat.Lemmas
import Mathlib.NumberTheory.NumberField.ClassNumber

/-! The properties of the quadratic orders `𝒪_D = ℤ[ω]` that the record O000958 asserts, for an
integer `D` that is not a square and is congruent to `0` or `1` modulo `4`.

The order `𝒪_D` is Mathlib's `QuadraticAlgebra ℤ m σ` with `σ := D mod 4` and `m := (D - σ)/4`,
so that `ω^2 = σω + m`, and its discriminant `σ^2 + 4m` is `D` when `σ ∈ {0, 1}`
(`discr_eq`). Mathlib proves that `QuadraticAlgebra ℤ m σ` is an integral domain exactly when its
discriminant is not a square.

* `𝒪_D` is unital, associative, and commutative for every integer `D` (`isUnital`,
  `isAssociative`, `isCommutative`).
* For `D ≡ 0, 1 mod 4`, `𝒪_D` is an integral domain exactly when `D` is not a square
  (`isIntegralDomain_iff`), and then it is reduced (`isReducedRing`).
* For every integer `D`, `𝒪_D` is noetherian, being a finitely generated module over `ℤ`
  (`isNoetherianRing`), not a field, since `2` is not a unit (`not_isField`), and infinite
  (`not_isFiniteRing`); when it is an integral domain it is not Artinian
  (`not_isArtinianRing`).
* For a fundamental discriminant `D` that is not a square, `𝒪_D` is integrally closed
  (`isIntegrallyClosed`): an element `x = r + sω` of the fraction field `ℚ(ω)` that is integral
  over `ℤ` has integer trace `t = 2r + σs` and norm `n`, and `4n = t^2 - Ds^2` together with
  the squarefreeness in the definition of a fundamental discriminant forces `r, s ∈ ℤ`
  (`exists_int_of_trace_norm`). Being noetherian and of dimension one, `𝒪_D` is then a Dedekind
  domain (`isDedekindDomain`), isomorphic to the ring of integers of `ℚ(√D)`, so it is a principal
  ideal domain and a unique factorization domain when the class number of `ℚ(√D)` is `1`
  (`isPrincipalIdealDomain`, `isUniqueFactorizationDomain`). -/

namespace Catalogue.QuadraticOrders

open Properties

variable (D : ℤ)

/-- Let `D` be an integer. Then `𝒪_D` is unital, with identity `1`. -/
theorem isUnital : Properties.IsUnital (QuadraticOrders D) :=
  isUnital_of_mulOneClass

/-- Let `D` be an integer. Then `𝒪_D` is associative. -/
theorem isAssociative : IsAssociative (QuadraticOrders D) :=
  isAssociative_of_semigroup

/-- Let `D` be an integer. Then `𝒪_D` is commutative. -/
theorem isCommutative : IsCommutative (QuadraticOrders D) :=
  isCommutative_of_commMagma

/-- Let `D` be an integer congruent to `0` or `1` modulo `4`. Then the discriminant
`σ^2 + 4m` of `ω^2 = σω + m`, with `σ := D mod 4` and `m := (D - σ)/4`, is `D`. -/
theorem discr_eq {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) :
    QuadraticAlgebra.discr ((D - D % 4) / 4) (D % 4) = D := by
  rw [QuadraticAlgebra.discr_def]
  rcases hD with h | h <;> rw [h] <;> omega

/-- Let `D` be an integer congruent to `0` or `1` modulo `4`. Then `𝒪_D` is an integral domain
exactly when `D` is not a square. -/
theorem isIntegralDomain_iff {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) :
    IsIntegralDomain (QuadraticOrders D) ↔ ¬IsSquare D := by
  have h := QuadraticAlgebra.Int.isDomain_iff (a := (D - D % 4) / 4) (b := D % 4)
  rw [discr_eq hD] at h
  exact ⟨fun h' => h.1 h'.2, fun h' => ⟨isCommutative D, h.2 h'⟩⟩

/-- Let `D` be an integer congruent to `0` or `1` modulo `4` that is not a square. Then `𝒪_D` is
reduced, being an integral domain. -/
theorem isReducedRing {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) (hsq : ¬IsSquare D) :
    IsReducedRing (QuadraticOrders D) :=
  have := ((isIntegralDomain_iff hD).2 hsq).2
  inferInstanceAs (IsReduced (QuadraticOrders D))

/-- Let `D` be an integer. Then `𝒪_D` is noetherian, being a finitely generated module over `ℤ`. -/
theorem isNoetherianRing : IsNoetherianRing (QuadraticOrders D) :=
  have : Module.Finite ℤ (QuadraticOrders D) := Module.Finite.of_basis (QuadraticOrders.basis D)
  isNoetherian_of_tower ℤ (isNoetherian_of_isNoetherianRing_of_finite ℤ (QuadraticOrders D))

/-- Let `D` be an integer. Then `𝒪_D` is not a field, since `2` is not a unit. -/
theorem not_isField : ¬Properties.IsField (QuadraticOrders D) :=
  not_isField_of_basis (QuadraticOrders.basis D)

/-- Let `D` be an integer congruent to `0` or `1` modulo `4` that is not a square. Then `𝒪_D` is
not Artinian, being an integral domain that is not a field. -/
theorem not_isArtinianRing {D : ℤ} (hD : D % 4 = 0 ∨ D % 4 = 1) (hsq : ¬IsSquare D) :
    ¬IsArtinianRing (QuadraticOrders D) :=
  have := ((isIntegralDomain_iff hD).2 hsq).2
  not_isArtinianRing_of_not_isField (not_isField D)

/-- Let `D` be an integer. Then `𝒪_D` is infinite. -/
theorem not_isFiniteRing : ¬IsFiniteRing (QuadraticOrders D) :=
  not_finite_of_basis_int (QuadraticOrders.basis D)

/-! ### Fundamental discriminants -/

/-- The integer `D` satisfies the congruence and squarefreeness conditions of a fundamental
discriminant: either `D ≡ 1 mod 4` and `D` is squarefree, or `D = 4m` with `m ≡ 2` or `3` modulo
`4` and `m` squarefree. Together with `D ≠ 1`, which follows when `D` is not a square, these are
the discriminants of the quadratic fields. -/
def IsFundamentalDiscriminant (D : ℤ) : Prop :=
  (D % 4 = 1 ∧ Squarefree D) ∨ (D % 4 = 0 ∧ Squarefree (D / 4) ∧ (D / 4 % 4 = 2 ∨ D / 4 % 4 = 3))

/-- Let `D` be a squarefree integer and `s` a rational number with `Ds^2 ∈ ℤ`. Then `s ∈ ℤ`:
writing `s = u/v` in lowest terms, `v^2` divides `Du^2`, hence `D`, so `v = 1`. -/
theorem exists_int_of_squarefree_mul_sq {D : ℤ} (hD : Squarefree D) {s : ℚ} {z : ℤ}
    (h : (D : ℚ) * s ^ 2 = z) : ∃ m : ℤ, (m : ℚ) = s := by
  have hs := Rat.num_div_den s
  have hd0 : (s.den : ℚ) ≠ 0 := by positivity
  have key : D * s.num ^ 2 = z * (s.den : ℤ) ^ 2 := by
    have h' : (D : ℚ) * (s.num / s.den) ^ 2 = z := by rw [hs]; exact h
    field_simp at h'
    have h'' : D * s.num ^ 2 = (s.den : ℤ) ^ 2 * z := by exact_mod_cast h'
    rw [h'', mul_comm]
  have hcop : IsCoprime ((s.den : ℤ) ^ 2) (s.num ^ 2) := by
    refine IsCoprime.pow ?_
    rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
    simpa [Int.gcd] using s.reduced
  have hdvd : (s.den : ℤ) ^ 2 ∣ D := hcop.dvd_of_dvd_mul_right ⟨z, by rw [key]; ring⟩
  have hunit : IsUnit (s.den : ℤ) := hD _ (by rwa [← sq])
  have hden : s.den = 1 := by
    rcases Int.isUnit_iff.1 hunit with h1 | h1 <;> omega
  exact ⟨s.num, by rw [← hs, hden]; simp⟩

/-- Let `D` satisfy the conditions of `IsFundamentalDiscriminant`, let `σ := D mod 4` and
`m := (D - σ)/4`, and let `r, s ∈ ℚ` be such that the trace `t := 2r + σs` and the norm
`n := r^2 + σrs - ms^2` of `r + sω` are integers. Then `r` and `s` are integers. -/
theorem exists_int_of_trace_norm {D : ℤ} (hF : IsFundamentalDiscriminant D) {r s : ℚ} {t n : ℤ}
    (ht : 2 * r + ((D % 4 : ℤ) : ℚ) * s = t)
    (hn : r * r + ((D % 4 : ℤ) : ℚ) * r * s - (((D - D % 4) / 4 : ℤ) : ℚ) * s * s = n) :
    ∃ r' s' : ℤ, (r' : ℚ) = r ∧ (s' : ℚ) = s := by
  rcases hF with ⟨h4, hsq⟩ | ⟨h4, hsq, hm⟩
  · set a := (D - D % 4) / 4 with ha
    have hDa : D = 4 * a + 1 := by omega
    rw [h4] at ht hn
    push_cast at ht hn
    have hs2 : (D : ℚ) * s ^ 2 = ((t ^ 2 - 4 * n : ℤ) : ℚ) := by
      push_cast; rw [← ht, ← hn, hDa]; push_cast; ring
    obtain ⟨s', hs'⟩ := exists_int_of_squarefree_mul_sq hsq hs2
    have hE : t ^ 2 - D * s' ^ 2 = 4 * n := by
      have : ((t ^ 2 - D * s' ^ 2 : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
        push_cast; rw [hs', ← ht, ← hn, hDa]; push_cast; ring
      exact_mod_cast this
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' t <;> obtain ⟨l, hl | hl⟩ := Int.even_or_odd' s'
    · refine ⟨k - l, s', ?_, hs'⟩
      have : (t : ℚ) = 2 * k := by exact_mod_cast hk
      have : (s' : ℚ) = 2 * l := by exact_mod_cast hl
      push_cast; linarith
    · exfalso
      rw [hk, hl, hDa] at hE
      have : (4 : ℤ) ∣ 1 := ⟨k ^ 2 - n - (4 * a + 1) * (l ^ 2 + l) - a, by linear_combination -hE⟩
      norm_num at this
    · exfalso
      rw [hk, hl, hDa] at hE
      have : (4 : ℤ) ∣ 1 := ⟨n - k ^ 2 - k + (4 * a + 1) * l ^ 2, by linear_combination hE⟩
      norm_num at this
    · refine ⟨k - l, s', ?_, hs'⟩
      have : (t : ℚ) = 2 * k + 1 := by exact_mod_cast hk
      have : (s' : ℚ) = 2 * l + 1 := by exact_mod_cast hl
      push_cast; linarith
  · set m := D / 4 with hm'
    have ha : (D - D % 4) / 4 = m := by omega
    rw [ha, h4] at hn
    rw [h4] at ht
    push_cast at ht hn
    have hu : (m : ℚ) * (2 * s) ^ 2 = ((t ^ 2 - 4 * n : ℤ) : ℚ) := by
      push_cast; rw [← ht, ← hn]; ring
    obtain ⟨u, hu'⟩ := exists_int_of_squarefree_mul_sq hsq hu
    have hE : t ^ 2 - m * u ^ 2 = 4 * n := by
      have : ((t ^ 2 - m * u ^ 2 : ℤ) : ℚ) = ((4 * n : ℤ) : ℚ) := by
        push_cast; rw [hu', ← ht, ← hn]; ring
      exact_mod_cast this
    obtain ⟨q, hq⟩ : ∃ q, m = 4 * q + 2 ∨ m = 4 * q + 3 := ⟨m / 4, by omega⟩
    obtain ⟨k, hk | hk⟩ := Int.even_or_odd' t <;> obtain ⟨l, hl | hl⟩ := Int.even_or_odd' u
    · refine ⟨k, l, ?_, ?_⟩
      · have : (t : ℚ) = 2 * k := by exact_mod_cast hk
        linarith
      · have : (u : ℚ) = 2 * l := by exact_mod_cast hl
        linarith
    · exfalso
      rw [hk, hl] at hE
      rcases hq with hq | hq <;> rw [hq] at hE
      · have : (4 : ℤ) ∣ 2 := ⟨k ^ 2 - n - (4 * q + 2) * (l ^ 2 + l) - q, by linear_combination -hE⟩
        norm_num at this
      · have : (4 : ℤ) ∣ 3 := ⟨k ^ 2 - n - (4 * q + 3) * (l ^ 2 + l) - q, by linear_combination -hE⟩
        norm_num at this
    · exfalso
      rw [hk, hl] at hE
      have : (4 : ℤ) ∣ 1 := ⟨n - k ^ 2 - k + m * l ^ 2, by linear_combination hE⟩
      norm_num at this
    · exfalso
      rw [hk, hl] at hE
      rcases hq with hq | hq <;> rw [hq] at hE
      · have : (4 : ℤ) ∣ 1 :=
          ⟨k ^ 2 + k - (4 * q + 2) * (l ^ 2 + l) - q - n, by linear_combination -hE⟩
        norm_num at this
      · have : (4 : ℤ) ∣ 2 :=
          ⟨k ^ 2 + k - (4 * q + 3) * (l ^ 2 + l) - q - n, by linear_combination -hE⟩
        norm_num at this

open Polynomial in
/-- Let `D` be a fundamental discriminant that is not a square. Then `𝒪_D` is integrally closed:
an element of its fraction field `ℚ(ω)` that is integral over `𝒪_D` is integral over `ℤ`, so its
trace and norm are integers, and then it lies in `𝒪_D` by `exists_int_of_trace_norm`. -/
theorem isIntegrallyClosed {D : ℤ} (hsq : ¬IsSquare D) (hF : IsFundamentalDiscriminant D) :
    IsIntegrallyClosed (QuadraticOrders D) := by
  rw [isIntegrallyClosed_iff (QuadraticAlgebra ℚ ((D - D % 4) / 4 : ℤ) (D % 4 : ℤ))]
  have h4 : D % 4 = 0 ∨ D % 4 = 1 := by unfold IsFundamentalDiscriminant at hF; omega
  have hR : IsDomain (QuadraticOrders D) := ((isIntegralDomain_iff h4).2 hsq).2
  have hK : IsDomain (QuadraticAlgebra ℚ ((D - D % 4) / 4 : ℤ) (D % 4 : ℤ)) := by
    let := ((IsFractionRing.isDomain_iff_isField (R := QuadraticOrders D)
      (K := QuadraticAlgebra ℚ ((D - D % 4) / 4 : ℤ) (D % 4 : ℤ))).1 hR).toField
    infer_instance
  intro x hx
  have hxZ : IsIntegral ℤ x := isIntegral_trans (A := QuadraticOrders D) x hx
  obtain ⟨t, n, ht, hn⟩ : ∃ t n : ℤ, QuadraticAlgebra.trace x = t ∧ QuadraticAlgebra.norm x = n := by
    by_cases him : x.im = 0
    · have hxr : x = algebraMap ℚ _ x.re := QuadraticAlgebra.ext rfl (by rw [him]; rfl)
      have hr : IsIntegral ℤ x.re := by
        rw [hxr] at hxZ
        exact (isIntegral_algebraMap_iff (A := ℚ)).1 hxZ
      obtain ⟨y, hy⟩ := IsIntegrallyClosed.isIntegral_iff.1 hr
      refine ⟨2 * y, y ^ 2, ?_, ?_⟩
      · rw [QuadraticAlgebra.trace_def, him, ← hy]; simp
      · rw [QuadraticAlgebra.norm_def, him, ← hy]; simp; ring
    · set q : ℚ[X] := X ^ 2 - C (QuadraticAlgebra.trace x) * X + C (QuadraticAlgebra.norm x)
      have hqm : q.Monic := by simp only [q]; monicity!
      have hq0 : aeval x q = 0 := by
        have := QuadraticAlgebra.sq_sub_trace_smul_add_norm_eq_zero (z := x)
        simpa [q, Algebra.smul_def] using this
      have hqdeg : q.natDegree = 2 := by simp only [q]; compute_degree!
      have hxQ : IsIntegral ℚ x := hxZ.tower_top
      have hmin : q = minpoly ℚ x := by
        refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hxQ) hqm (minpoly.dvd ℚ x hq0) ?_
        rw [hqdeg]
        have h1 : (minpoly ℚ x).natDegree ≠ 1 := by
          rw [Ne, minpoly.natDegree_eq_one_iff]
          rintro ⟨c, rfl⟩
          exact him rfl
        have h0 := minpoly.natDegree_pos hxQ
        omega
      rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hxZ] at hmin
      refine ⟨-(minpoly ℤ x).coeff 1, (minpoly ℤ x).coeff 0, ?_, ?_⟩
      · have := congrArg (coeff · 1) hmin
        simp [q, coeff_C] at this
        push_cast; linarith
      · have := congrArg (coeff · 0) hmin
        simpa [q, coeff_X, coeff_C] using this
  rw [QuadraticAlgebra.trace_def] at ht
  rw [QuadraticAlgebra.norm_def] at hn
  obtain ⟨r', s', hr', hs'⟩ := exists_int_of_trace_norm hF ht hn
  exact ⟨⟨r', s'⟩, QuadraticAlgebra.ext (by simpa using hr') (by simpa using hs')⟩

/-- Let `D` be a fundamental discriminant that is not a square. Then `𝒪_D` is a Dedekind domain:
it is a noetherian integral domain, integrally closed, and of dimension one, being integral over
`ℤ`. -/
theorem isDedekindDomain {D : ℤ} (hsq : ¬IsSquare D) (hF : IsFundamentalDiscriminant D) :
    IsDedekindDomain (QuadraticOrders D) := by
  have h4 : D % 4 = 0 ∨ D % 4 = 1 := by unfold IsFundamentalDiscriminant at hF; omega
  have : IsDomain (QuadraticOrders D) := ((isIntegralDomain_iff h4).2 hsq).2
  have : IsNoetherianRing (QuadraticOrders D) := isNoetherianRing D
  have : IsIntegrallyClosed (QuadraticOrders D) := isIntegrallyClosed hsq hF
  have : Algebra.IsIntegral ℤ (QuadraticOrders D) := Algebra.IsIntegral.of_finite ℤ _
  have : Ring.DimensionLEOne (QuadraticOrders D) := Ring.DimensionLEOne.of_isIntegral ℤ _
  exact { }

/-- The field `ℚ(ω) = ℚ(√D)` of fractions of `𝒪_D`, Mathlib's `QuadraticAlgebra ℚ m σ` with
`ω^2 = σω + m`. -/
abbrev FractionField (D : ℤ) : Type :=
  QuadraticAlgebra ℚ (((D - D % 4) / 4 : ℤ) : ℚ) ((D % 4 : ℤ) : ℚ)

/-- For a fundamental discriminant `D` that is not a square, `ω^2 = σω + m` has no rational root,
since the discriminant `σ^2 + 4m = D` of the equation is not a square; this makes `ℚ(ω)` a field
by Mathlib's instance. -/
instance (D : ℤ) [h : Fact (¬IsSquare D)] [hF : Fact (IsFundamentalDiscriminant D)] :
    Fact (∀ r : ℚ, r ^ 2 ≠ (((D - D % 4) / 4 : ℤ) : ℚ) + ((D % 4 : ℤ) : ℚ) * r) := by
  have h4 : D % 4 = 0 ∨ D % 4 = 1 := by have := hF.out; unfold IsFundamentalDiscriminant at this; omega
  refine ⟨fun r hr => h.out ?_⟩
  have hd := discr_eq h4
  rw [QuadraticAlgebra.discr_def] at hd
  have hdQ : (((D % 4 : ℤ) : ℚ)) ^ 2 + 4 * (((D - D % 4) / 4 : ℤ) : ℚ) = D := by exact_mod_cast hd
  rw [← Rat.isSquare_intCast_iff]
  exact ⟨2 * r - (D % 4 : ℤ), by linear_combination -hdQ - 4 * hr⟩

/-- For a fundamental discriminant `D` that is not a square, `ℚ(ω)` is a number field. -/
instance (D : ℤ) [Fact (¬IsSquare D)] [Fact (IsFundamentalDiscriminant D)] :
    NumberField (FractionField D) where
  to_charZero := charZero_of_injective_algebraMap (algebraMap ℚ _).injective
  to_finiteDimensional := inferInstance

/-- Let `D` be a fundamental discriminant that is not a square, and suppose that the class number
of `ℚ(√D) = ℚ(ω)` is `1`. Then `𝒪_D` is a principal ideal domain: being integrally closed and
integral over `ℤ`, it is isomorphic to the ring of integers of `ℚ(ω)`, which is a principal ideal
ring when the class number is `1`. -/
theorem isPrincipalIdealDomain (D : ℤ) [hsq : Fact (¬IsSquare D)]
    [hF : Fact (IsFundamentalDiscriminant D)] (hcl : NumberField.classNumber (FractionField D) = 1) :
    IsPrincipalIdealDomain (QuadraticOrders D) := by
  have h4 : D % 4 = 0 ∨ D % 4 = 1 := by have := hF.out; unfold IsFundamentalDiscriminant at this; omega
  have : IsDomain (QuadraticOrders D) := ((isIntegralDomain_iff h4).2 hsq.out).2
  have : IsIntegrallyClosed (QuadraticOrders D) := isIntegrallyClosed hsq.out hF.out
  have : Algebra.IsIntegral ℤ (QuadraticOrders D) := Algebra.IsIntegral.of_finite ℤ _
  have : IsIntegralClosure (QuadraticOrders D) ℤ (FractionField D) :=
    IsIntegralClosure.of_isIntegrallyClosed _ ℤ _
  let e := IsIntegralClosure.equiv ℤ (QuadraticOrders D) (FractionField D)
    (NumberField.RingOfIntegers (FractionField D))
  have : IsPrincipalIdealRing (NumberField.RingOfIntegers (FractionField D)) :=
    NumberField.classNumber_eq_one_iff.1 hcl
  exact ⟨inferInstance, IsPrincipalIdealRing.of_surjective e.symm.toRingHom e.symm.surjective⟩

/-- Let `D` be a fundamental discriminant that is not a square, and suppose that the class number
of `ℚ(√D) = ℚ(ω)` is `1`. Then `𝒪_D` is a unique factorization domain, being a principal ideal
domain. -/
theorem isUniqueFactorizationDomain (D : ℤ) [Fact (¬IsSquare D)]
    [Fact (IsFundamentalDiscriminant D)] (hcl : NumberField.classNumber (FractionField D) = 1) :
    IsUniqueFactorizationDomain (QuadraticOrders D) :=
  have h := isPrincipalIdealDomain D hcl
  have := h.1
  have := h.2
  ⟨h.1, inferInstance⟩

end Catalogue.QuadraticOrders
