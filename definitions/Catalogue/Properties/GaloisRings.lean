import Catalogue.GaloisRings
import Catalogue.Properties.Support.Rings
import Mathlib.Algebra.Field.ZMod

/-! The properties of the Galois rings `GR(p^k, r) = (ℤ/p^k)[x]/(f)` that the record O000953
asserts, for a prime `p`, `k ≥ 1`, and a polynomial `f` over `ℤ/p^k` whose reduction `f̄` modulo
`p` is irreducible over `𝔽_p`; the record also asks that `f` be monic of degree `r ≥ 1`, and each
statement says which of these conditions it uses.

The reduction modulo `p` of the coefficients gives a surjective homomorphism
`ψ : (ℤ/p^k)[x]/(f) → 𝔽_p[x]/(f̄)` onto a field (`reductionMap`, `reductionMap_surjective`),
whose kernel consists of the multiples `pw`, which are nilpotent since `p^k = 0`
(`eq_mul_of_reductionMap_eq_zero`).

* `GR(p^k, r)` is unital, associative, and commutative for every `f` (`isUnital`,
  `isAssociative`, `isCommutative`), and finite, Artinian, and noetherian for a monic `f`
  (`isFiniteRing`, `isArtinianRing`, `isNoetherianRing`).
* `GR(p^k, r)` is local (`isLocal`), since `ψ` is a surjection onto a field with nilpotent kernel.
* For a monic `f` of degree `r` and `k ≥ 1`, `GR(p^k, r)` is Frobenius over `ℤ/p^k`, with the
  coefficient of `x^(r - 1)` as linear form (`isFrobeniusOver`).
* For `k = 1` the kernel of `ψ` is zero, so `GR(p, r) ≅ 𝔽_p[x]/(f̄)` is a field (`isField_one`),
  hence an integral domain and reduced (`isIntegralDomain_one`, `isReducedRing_one`).
* For `k ≥ 2` and a monic `f`, the element `p` is nonzero and nilpotent, so `GR(p^k, r)` is not
  reduced, not an integral domain, and not a field (`not_isReducedRing`,
  `not_isIntegralDomain`, `not_isField`). -/

namespace Catalogue.GaloisRings

open Polynomial Properties

variable (p : ℕ)

/-- Let `p` be a natural number and `k` a natural number. Then `(ℤ/p^k)[x]/(f)` is unital, with
identity `1`. -/
theorem isUnital (k : ℕ) (f : (ZMod (p ^ k))[X]) : Properties.IsUnital (GaloisRings p k f) :=
  isUnital_of_mulOneClass

/-- Let `p` and `k` be natural numbers. Then `(ℤ/p^k)[x]/(f)` is associative. -/
theorem isAssociative (k : ℕ) (f : (ZMod (p ^ k))[X]) : IsAssociative (GaloisRings p k f) :=
  isAssociative_of_semigroup

/-- Let `p` and `k` be natural numbers. Then `(ℤ/p^k)[x]/(f)` is commutative. -/
theorem isCommutative (k : ℕ) (f : (ZMod (p ^ k))[X]) : IsCommutative (GaloisRings p k f) :=
  isCommutative_of_commMagma

/-- The element `p` of `(ℤ/p^k)[x]/(f)` satisfies `p^k = 0`. -/
theorem natCast_pow_eq_zero (k : ℕ) (f : (ZMod (p ^ k))[X]) : (p : GaloisRings p k f) ^ k = 0 := by
  rw [← Nat.cast_pow, ← map_natCast (algebraMap (ZMod (p ^ k)) (GaloisRings p k f)),
    ZMod.natCast_self, map_zero]

variable [Fact p.Prime]

/-- Let `p` be a prime, `k` a natural number, and `f` a monic polynomial over `ℤ/p^k`. Then
`(ℤ/p^k)[x]/(f)` is finite, being a free module of rank `deg f` over the finite ring `ℤ/p^k`. -/
theorem isFiniteRing (k : ℕ) {f : (ZMod (p ^ k))[X]} (hf : f.Monic) :
    IsFiniteRing (GaloisRings p k f) := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  have := (AdjoinRoot.powerBasis' hf).finite
  exact Module.finite_of_finite (ZMod (p ^ k))

/-- Let `p` be a prime, `k` a natural number, and `f` a monic polynomial over `ℤ/p^k`. Then
`(ℤ/p^k)[x]/(f)` is Artinian, being finite. -/
theorem isArtinianRing (k : ℕ) {f : (ZMod (p ^ k))[X]} (hf : f.Monic) :
    IsArtinianRing (GaloisRings p k f) :=
  have : Finite (GaloisRings p k f) := isFiniteRing p k hf
  isArtinian_of_finite

/-- Let `p` be a prime, `k` a natural number, and `f` a monic polynomial over `ℤ/p^k`. Then
`(ℤ/p^k)[x]/(f)` is noetherian, being finite. -/
theorem isNoetherianRing (k : ℕ) {f : (ZMod (p ^ k))[X]} (hf : f.Monic) :
    IsNoetherianRing (GaloisRings p k f) :=
  have : Finite (GaloisRings p k f) := isFiniteRing p k hf
  isNoetherian_of_finite _ _

variable {k : ℕ} (hk : k ≠ 0)

include hk in
/-- Let `p` be a prime, `k ≥ 1`, and `f` a monic polynomial of degree `r` over `ℤ/p^k`. Then
`(ℤ/p^k)[x]/(f)` is Frobenius over `ℤ/p^k`: with the linear form `φ` that takes the coefficient of
`x^(r - 1)`, the pairing `(a, b) ↦ φ(ab)` identifies `(ℤ/p^k)[x]/(f)` with its dual. -/
theorem isFrobeniusOver {f : (ZMod (p ^ k))[X]} (hf : f.Monic) :
    IsFrobeniusOver (ZMod (p ^ k)) (GaloisRings p k f) :=
  have : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  have : Nontrivial (ZMod (p ^ k)) :=
    ZMod.nontrivial_iff.2 (Nat.one_lt_pow hk (Fact.out : p.Prime).one_lt).ne'
  isFrobeniusOver_adjoinRoot hf

/-- The reduction `ℤ/p^k → 𝔽_p` modulo `p`, for `k ≥ 1`. -/
abbrev reduction : ZMod (p ^ k) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p hk) (ZMod p)

/-- An element of `ℤ/p^k` whose reduction modulo `p` is `0` is a multiple of `p`. -/
theorem eq_mul_of_reduction_eq_zero {c : ZMod (p ^ k)} (hc : reduction p hk c = 0) :
    ∃ d, c = (p : ZMod (p ^ k)) * d := by
  have : NeZero (p ^ k) := ⟨pow_ne_zero k (Fact.out : p.Prime).ne_zero⟩
  rw [← ZMod.natCast_zmod_val c, map_natCast, ZMod.natCast_eq_zero_iff] at hc
  obtain ⟨d, hd⟩ := hc
  exact ⟨d, by rw [← ZMod.natCast_zmod_val c, hd, Nat.cast_mul]⟩

/-- A polynomial over `ℤ/p^k` whose reduction modulo `p` is `0` is `p` times a polynomial. -/
theorem eq_mul_of_map_reduction_eq_zero {g : (ZMod (p ^ k))[X]} (hg : g.map (reduction p hk) = 0) :
    ∃ t, g = C (p : ZMod (p ^ k)) * t := by
  have hker : g ∈ RingHom.ker (mapRingHom (reduction p hk)) := hg
  rw [ker_mapRingHom] at hker
  have hle : RingHom.ker (reduction p hk) ≤ Ideal.span {(p : ZMod (p ^ k))} := fun c hc => by
    obtain ⟨d, hd⟩ := eq_mul_of_reduction_eq_zero p hk hc
    exact Ideal.mem_span_singleton'.2 ⟨d, by rw [hd, mul_comm]⟩
  have h := Ideal.map_mono (f := C) hle hker
  rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton'] at h
  obtain ⟨t, ht⟩ := h
  exact ⟨t, by rw [← ht, mul_comm]⟩

/-- The reduction homomorphism `ψ : (ℤ/p^k)[x]/(f) → 𝔽_p[x]/(f̄)`, which reduces the coefficients
modulo `p`. -/
noncomputable abbrev reductionMap (f : (ZMod (p ^ k))[X]) :
    GaloisRings p k f →+* AdjoinRoot (f.map (reduction p hk)) :=
  AdjoinRoot.map (reduction p hk) f (f.map (reduction p hk)) dvd_rfl

/-- The reduction homomorphism sends the class of `g` to the class of its reduction `ḡ`. -/
theorem reductionMap_mk (f g : (ZMod (p ^ k))[X]) :
    reductionMap p hk f (AdjoinRoot.mk f g) = AdjoinRoot.mk _ (g.map (reduction p hk)) := by
  unfold reductionMap AdjoinRoot.map
  rw [AdjoinRoot.lift_mk, ← eval₂_map, ← AdjoinRoot.aeval_eq, aeval_def,
    AdjoinRoot.algebraMap_eq]

/-- The reduction homomorphism is surjective. -/
theorem reductionMap_surjective (f : (ZMod (p ^ k))[X]) :
    Function.Surjective (reductionMap p hk f) := by
  intro z
  obtain ⟨q, rfl⟩ := AdjoinRoot.mk_surjective z
  obtain ⟨q', rfl⟩ := map_surjective (reduction p hk) (ZMod.ringHom_surjective _) q
  exact ⟨AdjoinRoot.mk f q', reductionMap_mk p hk f q'⟩

/-- Every element of the kernel of the reduction homomorphism is `p` times an element. -/
theorem eq_mul_of_reductionMap_eq_zero (f : (ZMod (p ^ k))[X]) {z : GaloisRings p k f}
    (hz : reductionMap p hk f z = 0) : ∃ w, z = (p : GaloisRings p k f) * w := by
  obtain ⟨g, rfl⟩ := AdjoinRoot.mk_surjective z
  rw [reductionMap_mk, AdjoinRoot.mk_eq_zero] at hz
  obtain ⟨s, hs⟩ := hz
  obtain ⟨s', rfl⟩ := map_surjective (reduction p hk) (ZMod.ringHom_surjective _) s
  obtain ⟨t, ht⟩ := eq_mul_of_map_reduction_eq_zero p hk (g := g - f * s')
    (by rw [Polynomial.map_sub, Polynomial.map_mul, hs, sub_self])
  refine ⟨AdjoinRoot.mk f t, ?_⟩
  rw [show g = f * s' + C (p : ZMod (p ^ k)) * t by rw [← ht]; ring, map_add, map_mul,
    AdjoinRoot.mk_self, zero_mul, zero_add, map_mul, AdjoinRoot.mk_C, map_natCast]

/-- Let `p` be a prime, `k ≥ 1`, and `f` a polynomial over `ℤ/p^k` whose reduction `f̄` modulo `p`
is irreducible. Then `(ℤ/p^k)[x]/(f)` is local: the reduction onto the field `𝔽_p[x]/(f̄)` is
surjective, and its kernel consists of multiples `pw`, which are nilpotent. -/
theorem isLocal {f : (ZMod (p ^ k))[X]} (hf : Irreducible (f.map (reduction p hk))) :
    IsLocal (GaloisRings p k f) := by
  have := Fact.mk hf
  refine isLocal_of_surjective_of_isNilpotent (reductionMap p hk f) (reductionMap_surjective p hk f)
    fun z hz => ?_
  obtain ⟨w, rfl⟩ := eq_mul_of_reductionMap_eq_zero p hk f hz
  exact ⟨k, by rw [mul_pow, natCast_pow_eq_zero p k f, zero_mul]⟩

/-- Let `p` be a prime and `f` a polynomial over `ℤ/p` whose reduction `f̄` modulo `p` is
irreducible. Then `(ℤ/p)[x]/(f)` is a field, being isomorphic to `𝔽_p[x]/(f̄)` by the reduction,
whose kernel `p · (ℤ/p)[x]/(f)` is zero. -/
theorem isField_one {f : (ZMod (p ^ 1))[X]} (hf : Irreducible (f.map (reduction p one_ne_zero))) :
    Properties.IsField (GaloisRings p 1 f) := by
  have := Fact.mk hf
  have hinj : Function.Injective (reductionMap p one_ne_zero f) := by
    rw [injective_iff_map_eq_zero]
    intro z hz
    obtain ⟨w, rfl⟩ := eq_mul_of_reductionMap_eq_zero p one_ne_zero f hz
    rw [← pow_one (p : GaloisRings p 1 f), natCast_pow_eq_zero p 1 f, zero_mul]
  exact (isField_congr (RingEquiv.ofBijective _ ⟨hinj, reductionMap_surjective p _ f⟩).toMulEquiv).2
    (Field.toIsField _)

/-- Let `p` be a prime and `f` a polynomial over `ℤ/p` whose reduction modulo `p` is irreducible.
Then `(ℤ/p)[x]/(f)` is an integral domain. -/
theorem isIntegralDomain_one {f : (ZMod (p ^ 1))[X]}
    (hf : Irreducible (f.map (reduction p one_ne_zero))) : IsIntegralDomain (GaloisRings p 1 f) :=
  let := (isField_one p hf).toField
  ⟨isCommutative p 1 f, inferInstance⟩

/-- Let `p` be a prime and `f` a polynomial over `ℤ/p` whose reduction modulo `p` is irreducible.
Then `(ℤ/p)[x]/(f)` is reduced. -/
theorem isReducedRing_one {f : (ZMod (p ^ 1))[X]}
    (hf : Irreducible (f.map (reduction p one_ne_zero))) : IsReducedRing (GaloisRings p 1 f) :=
  let := (isField_one p hf).toField
  inferInstanceAs (IsReduced (GaloisRings p 1 f))

/-- For `k ≥ 2` and a monic `f` of positive degree over `ℤ/p^k`, the element `p` of
`(ℤ/p^k)[x]/(f)` is not zero. -/
theorem natCast_ne_zero {k : ℕ} (hk : 2 ≤ k) {f : (ZMod (p ^ k))[X]} (hf : f.Monic)
    (hdeg : f.natDegree ≠ 0) : (p : GaloisRings p k f) ≠ 0 := by
  have hp0 : (p : ZMod (p ^ k)) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    have h' : p ^ k ∣ p ^ 1 := by rwa [pow_one]
    rw [Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt] at h'
    omega
  rw [← map_natCast (AdjoinRoot.of f), ← AdjoinRoot.mk_C]
  exact adjoinRoot_mk_ne_zero hf (C_ne_zero.2 hp0) (by rw [natDegree_C]; omega)

/-- Let `p` be a prime, `k ≥ 2`, and `f` a monic polynomial of positive degree over `ℤ/p^k`. Then
`(ℤ/p^k)[x]/(f)` is not reduced, since `p` is nonzero and `p^k = 0`. -/
theorem not_isReducedRing {k : ℕ} (hk : 2 ≤ k) {f : (ZMod (p ^ k))[X]} (hf : f.Monic)
    (hdeg : f.natDegree ≠ 0) : ¬IsReducedRing (GaloisRings p k f) := fun h =>
  natCast_ne_zero p hk hf hdeg (h.eq_zero _ ⟨k, natCast_pow_eq_zero p k f⟩)

/-- Let `p` be a prime, `k ≥ 2`, and `f` a monic polynomial of positive degree over `ℤ/p^k`. Then
`(ℤ/p^k)[x]/(f)` is not an integral domain, since `p` is nonzero and `p^k = 0`. -/
theorem not_isIntegralDomain {k : ℕ} (hk : 2 ≤ k) {f : (ZMod (p ^ k))[X]} (hf : f.Monic)
    (hdeg : f.natDegree ≠ 0) : ¬IsIntegralDomain (GaloisRings p k f) := fun h =>
  have := h.2
  not_isReducedRing p hk hf hdeg (inferInstanceAs (IsReduced (GaloisRings p k f)))

/-- Let `p` be a prime, `k ≥ 2`, and `f` a monic polynomial of positive degree over `ℤ/p^k`. Then
`(ℤ/p^k)[x]/(f)` is not a field, since `p` is nonzero and `p^k = 0`. -/
theorem not_isField {k : ℕ} (hk : 2 ≤ k) {f : (ZMod (p ^ k))[X]} (hf : f.Monic)
    (hdeg : f.natDegree ≠ 0) : ¬Properties.IsField (GaloisRings p k f) := fun h =>
  let := h.toField
  not_isReducedRing p hk hf hdeg (inferInstanceAs (IsReduced (GaloisRings p k f)))

end Catalogue.GaloisRings
