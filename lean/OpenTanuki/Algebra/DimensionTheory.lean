import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.RingTheory.AlgebraicIndependent.Transcendental
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.Jacobson.Ring

/-! # Dimension theory of finitely generated domains over a field

Let `F` be a field and let `A` be a domain that is finitely generated as an `F`-algebra. Write
`trdeg_F A` for its transcendence degree, the largest number of elements of `A` that are
algebraically independent over `F`. It is also the transcendence degree of the field of fractions
of `A`. Write `ht 𝔮` for the height of a prime ideal `𝔮`, the largest length of a chain of prime
ideals that ends at `𝔮`. This module relates transcendence degree to heights and to the Krull
dimension `dim A`.

* For every prime ideal `𝔮` of `A`, `trdeg_F A ≤ trdeg_F (A/𝔮) + ht 𝔮`
  (`trdeg_le_trdeg_quotient_add_of_height_le`).
* The dimension theorem. Let `f_1, …, f_r ∈ A`. Every minimal prime ideal `𝔮` over the ideal
  `(f_1, …, f_r)` satisfies `trdeg_F A ≤ trdeg_F (A/𝔮) + r`
  (`trdeg_le_trdeg_quotient_add_of_mem_minimalPrimes`). Geometrically, every irreducible component
  of the zero set of `r` functions on an affine variety of dimension `d` has dimension at least
  `d - r`. Every prime ideal that contains the `f_i` contains such a minimal prime
  (`exists_le_trdeg_quotient_add`), so every point of the zero set lies on such a component.
* The Krull dimension of `A` equals `trdeg_F A` (`ringKrullDim_eq_trdeg`).

The first inequality is proved by induction on `ht 𝔮`. By Noether normalization, `A` is integral
over a polynomial ring `B := F[y_1, …, y_m]`, and then `trdeg_F A = m`. Suppose that `𝔮 ≠ 0`, and
let `𝔮' := 𝔮 ∩ B`. It is a nonzero prime ideal, and since `B` is a unique factorization domain,
it contains a prime element `p`. Some variable `y_j` occurs in `p`, and the other `m - 1`
variables stay algebraically independent modulo `p`, because every nonzero multiple of `p` has
positive degree in `y_j` (`card_le_trdeg_quotient_span_add_one`). The prime ideal `𝔮'/(p)` of
`B/(p)` has height at most `ht 𝔮' - 1` (`height_map_mk_add_one_le`). Since `B` is integrally
closed, going down holds for `B ⊆ A`, and it gives `ht 𝔮' ≤ ht 𝔮`. So the induction hypothesis
applies to `𝔮'/(p)` and gives `m - 1 ≤ trdeg_F (B/𝔮') + ht 𝔮 - 1`. Finally `B/𝔮'` embeds in
`A/𝔮`, so `trdeg_F (B/𝔮') ≤ trdeg_F (A/𝔮)`.

The dimension theorem follows from Krull's height theorem, which bounds the height of a minimal
prime over `r` elements by `r`. For the Krull dimension, incomparability in the integral extension
`B ⊆ A` gives `dim A ≤ dim B = m`. Conversely, let `𝔪` be a maximal ideal. The field `A/𝔪` is
finite over `F` by Zariski's lemma, so `trdeg_F (A/𝔪) = 0`, and the first inequality gives
`trdeg_F A ≤ ht 𝔪 ≤ dim A`.
-/

namespace OpenTanuki

open MvPolynomial

universe u v

section Polynomial

variable {F : Type*} [Field F]

/-- Let `p` be a polynomial over `F` in which the variable `y_j` occurs. Then the images of the
other variables in `F[y]/(p)` are algebraically independent over `F`. Indeed, a polynomial in the
other variables that is divisible by `p` vanishes, because every nonzero multiple of `p` has
positive degree in `y_j`. -/
theorem algebraicIndependent_mk_X_ne {σ : Type*} [DecidableEq σ] {p : MvPolynomial σ F} {j : σ}
    (hj : j ∈ p.vars) :
    AlgebraicIndependent F fun i : {i // i ≠ j} =>
      Ideal.Quotient.mk (Ideal.span {p}) (X (i : σ)) := by
  have hcomp : aeval (fun i : {i // i ≠ j} => Ideal.Quotient.mk (Ideal.span {p}) (X (i : σ))) =
      (Ideal.Quotient.mkₐ F (Ideal.span {p})).comp (rename Subtype.val) := by
    ext i
    simp
  change Function.Injective (aeval _)
  rw [hcomp, injective_iff_map_eq_zero]
  intro G hG
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_span_singleton] at hG
  obtain ⟨h, hh⟩ := hG
  by_contra hG0
  have hR : rename (Subtype.val : {i // i ≠ j} → σ) G ≠ 0 :=
    fun e => hG0 (rename_injective _ Subtype.val_injective (e.trans (map_zero _).symm))
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hj
  have hh0 : h ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hh
    exact hR hh
  have h1 : (rename (Subtype.val : {i // i ≠ j} → σ) G).degreeOf j = 0 := by
    rw [← not_ne_iff, ← mem_vars_iff_degreeOf_ne_zero]
    intro hmem
    obtain ⟨i, -, hi⟩ := Finset.mem_image.mp (vars_rename _ _ hmem)
    exact i.2 hi
  rw [hh, degreeOf_mul_eq hp hh0] at h1
  exact (mem_vars_iff_degreeOf_ne_zero.mp hj) (by omega)

/-- Let `p` be a polynomial over `F` in finitely many variables `y_1, …, y_m`, and suppose that
some variable occurs in `p`. Then `m ≤ trdeg_F (F[y]/(p)) + 1`. -/
theorem card_le_trdeg_quotient_span_add_one {σ : Type*} [Fintype σ] {p : MvPolynomial σ F}
    {j : σ} (hj : j ∈ p.vars) :
    (Fintype.card σ : Cardinal) ≤ Algebra.trdeg F (MvPolynomial σ F ⧸ Ideal.span {p}) + 1 := by
  classical
  have h := (algebraicIndependent_mk_X_ne hj).lift_cardinalMk_le_trdeg
  rw [Cardinal.mk_fintype, Cardinal.lift_natCast] at h
  have hc : Fintype.card {i // i ≠ j} + 1 = Fintype.card σ := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    have : 0 < Fintype.card σ := Fintype.card_pos_iff.mpr ⟨j⟩
    omega
  rw [← hc, Nat.cast_add, Nat.cast_one]
  gcongr
  simpa using h

/-- Some variable occurs in every prime polynomial over a field, since a constant polynomial is
zero or a unit. -/
theorem exists_mem_vars_of_prime {σ : Type*} {p : MvPolynomial σ F} (hp : Prime p) :
    ∃ j, j ∈ p.vars := by
  by_contra hcon
  push Not at hcon
  have hv : p.vars = ∅ := Finset.eq_empty_of_forall_notMem hcon
  rw [vars_eq_empty_iff_eq_C] at hv
  apply hp.not_isUnit
  have : p.coeff 0 ≠ 0 := fun h => hp.ne_zero (by rw [hv, h, C_0])
  rw [hv]
  exact (isUnit_iff_ne_zero.mpr this).map C

end Polynomial

section Heights

/-- Heights drop under a quotient. Let `I ≠ 0` be an ideal of a Noetherian domain `R`, and let
`𝔭 ⊇ I` be a prime ideal whose image `𝔭/I` in `R/I` is prime. Then `ht (𝔭/I) + 1 ≤ ht 𝔭`. Indeed,
a chain of prime ideals of `R/I` that ends at `𝔭/I` lifts to a chain of prime ideals of `R` that
contain `I`, and the zero ideal extends it at the bottom. -/
theorem height_map_mk_add_one_le {R : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R]
    {I 𝔭 : Ideal R} [𝔭.IsPrime] [(𝔭.map (Ideal.Quotient.mk I)).IsPrime] (hI : I ≠ ⊥)
    (hI𝔭 : I ≤ 𝔭) :
    (𝔭.map (Ideal.Quotient.mk I)).height + 1 ≤ 𝔭.height := by
  obtain ⟨l, hlast, hlen⟩ := (𝔭.map (Ideal.Quotient.mk I)).exists_ltSeries_length_eq_height
  let l' : LTSeries (PrimeSpectrum R) := l.map (PrimeSpectrum.comap (Ideal.Quotient.mk I))
    (RingHom.strictMono_comap_of_surjective Ideal.Quotient.mk_surjective)
  have hbot : (⊥ : Ideal R).IsPrime := Ideal.isPrime_bot
  have hIhead : I ≤ l'.head.asIdeal := by
    intro x hx
    simp only [l', LTSeries.head_map, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap,
      Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact zero_mem _
  have hhead : (⟨⊥, hbot⟩ : PrimeSpectrum R) < l'.head := by
    refine lt_of_le_of_ne ((PrimeSpectrum.asIdeal_le_asIdeal _ _).mp bot_le) fun h => hI ?_
    rw [← le_bot_iff]
    refine hIhead.trans ?_
    rw [← h]
  let l'' : LTSeries (PrimeSpectrum R) := l'.cons ⟨⊥, hbot⟩ hhead
  have hlast'' : l''.last = ⟨𝔭, inferInstance⟩ := by
    ext1
    simp only [l'', l', RelSeries.last_cons, LTSeries.last_map, hlast, PrimeSpectrum.comap_asIdeal]
    exact Ideal.comap_map_mk hI𝔭
  have hlen'' : l''.length = l.length + 1 := by simp [l'', l']
  rw [PrimeSpectrum.height_eq_orderHeight ⟨𝔭, inferInstance⟩, ← hlen]
  calc (l.length : ℕ∞) + 1 = (l''.length : ℕ∞) := by rw [hlen'']; push_cast; rfl
    _ ≤ Order.height (⟨𝔭, inferInstance⟩ : PrimeSpectrum R) := Order.length_le_height hlast''.le

end Heights

section Codimension

variable (F : Type u) [Field F]

/-- The codimension inequality for domains in the universe of `F`. If `A` is a domain finitely
generated over `F`, `𝔮` is a prime ideal of `A` and `ht 𝔮 ≤ n`, then
`trdeg_F A ≤ trdeg_F (A/𝔮) + n`. The proof is by induction on `n`, as explained in the module
documentation. -/
theorem trdeg_le_trdeg_quotient_add_aux (n : ℕ) :
    ∀ (A : Type u) [CommRing A] [IsDomain A] [Algebra F A] [Algebra.FiniteType F A]
      (𝔮 : Ideal A) [𝔮.IsPrime], 𝔮.height ≤ n →
      Algebra.trdeg F A ≤ Algebra.trdeg F (A ⧸ 𝔮) + n := by
  induction n with
  | zero =>
    intro A _ _ _ _ 𝔮 _ h
    have h0 : 𝔮 = ⊥ := Ideal.height_eq_zero_iff_eq_bot.mp (le_antisymm (by simpa using h) bot_le)
    subst h0
    rw [(AlgEquiv.quotientBot F A).trdeg_eq]
    simp
  | succ n ih =>
    intro A _ _ _ _ 𝔮 _ h
    by_cases h0 : 𝔮 = ⊥
    · subst h0
      rw [(AlgEquiv.quotientBot F A).trdeg_eq]
      exact le_self_add
    obtain ⟨m, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg F A
    let _ : Algebra (MvPolynomial (Fin m) F) A := g.toRingHom.toAlgebra
    have hmap : algebraMap (MvPolynomial (Fin m) F) A = g.toRingHom := rfl
    have : IsScalarTower F (MvPolynomial (Fin m) F) A := IsScalarTower.of_algebraMap_eq fun c => by
      rw [hmap, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.commutes]
    have : Algebra.IsIntegral (MvPolynomial (Fin m) F) A := ⟨hgint⟩
    have : FaithfulSMul (MvPolynomial (Fin m) F) A :=
      (faithfulSMul_iff_algebraMap_injective _ _).mpr hginj
    have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing F A
    have : Algebra.IsAlgebraic (MvPolynomial (Fin m) F) A := Algebra.IsIntegral.isAlgebraic
    set 𝔮' := 𝔮.under (MvPolynomial (Fin m) F)
    have h𝔮' : 𝔮' ≠ ⊥ := Ideal.IsIntegral.under_ne_bot _ h0
    obtain ⟨p, hp𝔮', hp⟩ := Ideal.IsPrime.exists_mem_prime_of_ne_bot inferInstance h𝔮'
    obtain ⟨j, hj⟩ := exists_mem_vars_of_prime hp
    have : (Ideal.span {p}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
    have hle : Ideal.span {p} ≤ 𝔮' := (Ideal.span_singleton_le_iff_mem _).mpr hp𝔮'
    set 𝔮'' := 𝔮'.map (Ideal.Quotient.mk (Ideal.span {p}))
    have : 𝔮''.IsPrime :=
      Ideal.map_isPrime_of_surjective Ideal.Quotient.mk_surjective (by rwa [Ideal.mk_ker])
    have hB : 𝔮'.height ≤ 𝔮.height := by
      rw [Ideal.height_eq_height_add_of_liesOver_of_hasGoingDown 𝔮' 𝔮]
      exact le_self_add
    have hC : 𝔮''.height + 1 ≤ 𝔮'.height :=
      height_map_mk_add_one_le (by simpa using hp.ne_zero) hle
    have h𝔮'' : 𝔮''.height ≤ n := by
      have := hC.trans (hB.trans h)
      push_cast at this
      exact (ENat.add_le_add_iff_right ENat.one_ne_top).mp this
    have hih := ih (MvPolynomial (Fin m) F ⧸ Ideal.span {p}) 𝔮'' h𝔮''
    have htA : Algebra.trdeg F A ≤ m := by
      have := trdeg_add_eq F (MvPolynomial (Fin m) F) (A := A)
      rw [trdeg_eq_zero (R := MvPolynomial (Fin m) F) (A := A), add_zero,
        MvPolynomial.trdeg_of_isDomain] at this
      rw [← this]
      simp
    have htC : (m : Cardinal) ≤ Algebra.trdeg F (MvPolynomial (Fin m) F ⧸ Ideal.span {p}) + 1 := by
      simpa using card_le_trdeg_quotient_span_add_one hj
    have htq : Algebra.trdeg F ((MvPolynomial (Fin m) F ⧸ Ideal.span {p}) ⧸ 𝔮'') ≤
        Algebra.trdeg F (A ⧸ 𝔮) := by
      rw [(DoubleQuot.quotQuotEquivQuotOfLEₐ F hle).trdeg_eq]
      exact trdeg_le_of_injective (Ideal.quotientMapₐ 𝔮 (IsScalarTower.toAlgHom F _ A) le_rfl)
        Ideal.quotientMap_injective
    calc Algebra.trdeg F A ≤ m := htA
      _ ≤ Algebra.trdeg F (MvPolynomial (Fin m) F ⧸ Ideal.span {p}) + 1 := htC
      _ ≤ Algebra.trdeg F ((MvPolynomial (Fin m) F ⧸ Ideal.span {p}) ⧸ 𝔮'') + n + 1 := by
        gcongr
      _ ≤ Algebra.trdeg F (A ⧸ 𝔮) + n + 1 := by gcongr
      _ = _ := by push_cast; ring

variable {F}

/-- The codimension inequality. Let `A` be a domain finitely generated over a field `F`, and let
`𝔮` be a prime ideal of `A` with `ht 𝔮 ≤ n`. Then `trdeg_F A ≤ trdeg_F (A/𝔮) + n`. In other words,
the subvariety defined by `𝔮` has codimension at most `ht 𝔮`. -/
theorem trdeg_le_trdeg_quotient_add_of_height_le {A : Type v} [CommRing A] [IsDomain A]
    [Algebra F A] [Algebra.FiniteType F A] (𝔮 : Ideal A) [𝔮.IsPrime] {n : ℕ}
    (h : 𝔮.height ≤ n) : Algebra.trdeg F A ≤ Algebra.trdeg F (A ⧸ 𝔮) + n := by
  obtain ⟨k, φ, hφ⟩ := Algebra.FiniteType.iff_quotient_mvPolynomial''.mp ‹_›
  let e : (MvPolynomial (Fin k) F ⧸ RingHom.ker φ) ≃ₐ[F] A :=
    Ideal.quotientKerAlgEquivOfSurjective hφ
  have : (RingHom.ker φ).IsPrime := RingHom.ker_isPrime φ
  let 𝔮' := 𝔮.comap e
  have h𝔮' : 𝔮'.height ≤ n := by
    rwa [show 𝔮' = 𝔮.comap (e : _ ≃+* A) from rfl, RingEquiv.height_comap]
  have hmain := trdeg_le_trdeg_quotient_add_aux F n _ 𝔮' h𝔮'
  let e' : ((MvPolynomial (Fin k) F ⧸ RingHom.ker φ) ⧸ 𝔮') ≃ₐ[F] A ⧸ 𝔮 :=
    Ideal.quotientEquivAlg 𝔮' 𝔮 e (by
      refine le_antisymm (fun x hx => ?_) (Ideal.map_le_iff_le_comap.mpr fun y hy => hy)
      obtain ⟨y, rfl⟩ := e.surjective x
      exact Ideal.mem_map_of_mem _ (show e y ∈ 𝔮 from hx))
  have h1 := AlgEquiv.lift_trdeg_eq e
  have h2 := AlgEquiv.lift_trdeg_eq (R := F)
    (A := (MvPolynomial (Fin k) F ⧸ RingHom.ker φ) ⧸ 𝔮') (A' := A ⧸ 𝔮) e'
  have h3 := Cardinal.lift_le.{v}.mpr hmain
  rw [Cardinal.lift_add, Cardinal.lift_natCast, h1, h2] at h3
  rw [← Cardinal.lift_le.{u}, Cardinal.lift_add, Cardinal.lift_natCast]
  exact h3

/-- The dimension theorem. Let `A` be a domain finitely generated over a field `F`, and let
`f_1, …, f_r ∈ A`. Then every minimal prime ideal `𝔮` over `(f_1, …, f_r)` satisfies
`trdeg_F A ≤ trdeg_F (A/𝔮) + r`. So every irreducible component of the zero set of the `f_i` has
dimension at least `trdeg_F A - r`. -/
theorem trdeg_le_trdeg_quotient_add_of_mem_minimalPrimes {A : Type v} [CommRing A] [IsDomain A]
    [Algebra F A] [Algebra.FiniteType F A] {r : ℕ} (f : Fin r → A) {𝔮 : Ideal A}
    (h𝔮 : 𝔮 ∈ (Ideal.span (Set.range f)).minimalPrimes) :
    Algebra.trdeg F A ≤ Algebra.trdeg F (A ⧸ 𝔮) + r := by
  classical
  have : 𝔮.IsPrime := h𝔮.1.1
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing F A
  have hs : Ideal.span ((Finset.univ.image f : Finset A) : Set A) = Ideal.span (Set.range f) := by
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
  rw [← hs] at h𝔮
  have hht := Ideal.height_le_card_of_mem_minimalPrimes_span_finset h𝔮
  have hcard : (Finset.univ.image f).card ≤ r :=
    Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin])
  exact trdeg_le_trdeg_quotient_add_of_height_le 𝔮 (hht.trans (by exact_mod_cast hcard))

/-- The dimension theorem at a point. Let `A` be a domain finitely generated over a field `F`,
let `f_1, …, f_r ∈ A`, and let `𝔭` be a prime ideal that contains every `f_i`. Then `𝔭` contains a
minimal prime ideal `𝔮` over `(f_1, …, f_r)`, and every such `𝔮` satisfies
`trdeg_F A ≤ trdeg_F (A/𝔮) + r`. -/
theorem exists_le_trdeg_quotient_add {A : Type v} [CommRing A] [IsDomain A]
    [Algebra F A] [Algebra.FiniteType F A] {r : ℕ} (f : Fin r → A) (𝔭 : Ideal A) [𝔭.IsPrime]
    (hf : ∀ i, f i ∈ 𝔭) :
    ∃ 𝔮 ∈ (Ideal.span (Set.range f)).minimalPrimes, 𝔮 ≤ 𝔭 ∧
      Algebra.trdeg F A ≤ Algebra.trdeg F (A ⧸ 𝔮) + r := by
  obtain ⟨𝔮, h𝔮, h𝔮𝔭⟩ := Ideal.exists_minimalPrimes_le (I := Ideal.span (Set.range f))
    (Ideal.span_le.mpr (Set.range_subset_iff.mpr hf))
  exact ⟨𝔮, h𝔮, h𝔮𝔭, trdeg_le_trdeg_quotient_add_of_mem_minimalPrimes f h𝔮⟩

end Codimension

section KrullDimension

variable {F : Type u} [Field F]

/-- A finitely generated algebra over a field has finite transcendence degree. -/
theorem trdeg_eq_toNat (A : Type v) [CommRing A] [Algebra F A] [Algebra.FiniteType F A] :
    Algebra.trdeg F A = ((Algebra.trdeg F A).toNat : Cardinal) :=
  (Cardinal.cast_toNat_of_lt_aleph0 (trdeg_lt_aleph0_of_finiteType (R := F) (S := A))).symm

/-- The Krull dimension of a domain finitely generated over a field `F` is at most its
transcendence degree over `F`. -/
theorem ringKrullDim_le_trdeg {A : Type v} [CommRing A] [IsDomain A] [Algebra F A]
    [Algebra.FiniteType F A] : ringKrullDim A ≤ ((Algebra.trdeg F A).toNat : WithBot ℕ∞) := by
  obtain ⟨m, g, hginj, hgint⟩ := exists_integral_inj_algHom_of_fg F A
  let _ : Algebra (MvPolynomial (Fin m) F) A := g.toRingHom.toAlgebra
  have : Algebra.IsIntegral (MvPolynomial (Fin m) F) A := ⟨hgint⟩
  have hdim : ringKrullDim A ≤ ringKrullDim (MvPolynomial (Fin m) F) := by
    refine Order.krullDim_le_of_strictMono
      (PrimeSpectrum.comap (algebraMap (MvPolynomial (Fin m) F) A)) fun x y hxy => ?_
    rw [← PrimeSpectrum.asIdeal_lt_asIdeal] at hxy ⊢
    exact Ideal.IsIntegral.under_lt_under hxy
  have hB : ringKrullDim (MvPolynomial (Fin m) F) = m := by
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    simp
  have hm : (m : Cardinal) ≤ Algebra.trdeg F A := by
    have := lift_trdeg_le_of_injective g hginj
    rw [MvPolynomial.trdeg_of_isDomain] at this
    simpa using this
  rw [trdeg_eq_toNat A, Nat.cast_le] at hm
  refine (hdim.trans_eq hB).trans ?_
  exact_mod_cast hm

/-- The transcendence degree over `F` of a domain finitely generated over a field `F` is at most
its Krull dimension. -/
theorem trdeg_le_ringKrullDim {A : Type v} [CommRing A] [IsDomain A] [Algebra F A]
    [Algebra.FiniteType F A] : ((Algebra.trdeg F A).toNat : WithBot ℕ∞) ≤ ringKrullDim A := by
  obtain ⟨𝔪, h𝔪⟩ := Ideal.exists_maximal A
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing F A
  let _ := Ideal.Quotient.field 𝔪
  have : Module.Finite F (A ⧸ 𝔪) := finite_of_finite_type_of_isJacobsonRing F (A ⧸ 𝔪)
  have : Algebra.IsAlgebraic F (A ⧸ 𝔪) := Algebra.IsIntegral.isAlgebraic
  have h0 : Algebra.trdeg F (A ⧸ 𝔪) = 0 := trdeg_eq_zero
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp (Ideal.height_ne_top h𝔪.ne_top (I := 𝔪))
  have hkl := trdeg_le_trdeg_quotient_add_of_height_le (F := F) 𝔪 hn.symm.le
  rw [h0, zero_add, trdeg_eq_toNat A, Nat.cast_le] at hkl
  have hht := Ideal.height_le_ringKrullDim_of_isPrime (I := 𝔪)
  rw [← hn] at hht
  exact le_trans (by exact_mod_cast hkl) hht

/-- Krull dimension equals transcendence degree. The Krull dimension of a domain finitely generated
over a field `F` equals its transcendence degree over `F`. -/
theorem ringKrullDim_eq_trdeg {A : Type v} [CommRing A] [IsDomain A] [Algebra F A]
    [Algebra.FiniteType F A] : ringKrullDim A = ((Algebra.trdeg F A).toNat : WithBot ℕ∞) :=
  le_antisymm ringKrullDim_le_trdeg trdeg_le_ringKrullDim

end KrullDimension

end OpenTanuki
