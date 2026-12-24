import Catalogue.Properties.Rings
import Catalogue.Properties.Fields
import Catalogue.Properties.Support.PolynomialCrypto
import Catalogue.HurwitzQuaternions
import Mathlib.Algebra.CharP.Basic
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.SimpleModule.Basic
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.SetTheory.Cardinal.Finite

/-! Lemmas for the properties of the rings and fields of the catalogue: the integers and the
integers modulo `n`, the finite fields, Galois rings, and finite chain rings, the number fields and
their orders, and the integral quaternions and octonions.

* In a nontrivial ring with a basis over `ℤ`, no integer `n ≥ 2` is a unit, since from `nu = 1`
  the coordinates of `1` would be divisible by every power of `n` (`not_isUnit_natCast_of_basis`,
  `not_isUnit_two_of_basis`); so such a ring is not a field and not a division ring, as
  `2 ≠ 0` (`two_ne_zero_of_basis`, `not_isField_of_basis`, `not_isDivisionRing_of_basis`).
* The property `frobenius` over a commutative ring that need not be a field, `IsFrobeniusOver R A`:
  `A` is free of finite rank over `R`, and for some linear form `φ` the pairing
  `(a, b) ↦ φ(ab)` identifies `A` with its dual on either side. Over a finite ring it follows from
  nondegeneracy on both sides, by counting (`isFrobeniusOver_of_nondegenerate`), and every quotient
  `R[x]/(f)` of a finite commutative ring by a monic `f` is Frobenius with the coefficient of
  `x^(n - 1)` as linear form (`isFrobeniusOver_adjoinRoot`).
* A commutative ring isomorphic to a Euclidean domain is a Euclidean domain
  (`isEuclideanDomain_of_ringEquiv`), and one isomorphic to a Dedekind domain is a Dedekind domain
  (`isDedekindDomain_of_ringEquiv`).
* A commutative ring in which `a + b = 1` for two non-units is not local
  (`not_isLocal_of_add_eq_one`), and an integral domain that is not a field is not Artinian
  (`not_isArtinianRing_of_not_isField`).
* A ring of characteristic zero is infinite (`not_finite_of_charZero`).
* A commutative ring with a surjective homomorphism onto a field whose kernel consists of
  nilpotent elements is local (`isLocal_of_surjective_of_isNilpotent`), the route to the locality
  of the Galois rings and the finite chain rings.
* A ring with a nonzero nilpotent element in its center is not semisimple
  (`not_isSemisimple_of_isNilpotent_of_commute`), such as `p · 1` in `M_n(ℤ/p^k)` for `k ≥ 2`.
* A monic polynomial over `ℤ` of degree at most `3` whose reduction modulo `2` has degree at least
  `1` and no root in `𝔽_2` is irreducible over `ℚ` (`irreducible_map_rat_of_mod_two`), and a monic
  cubic that splits is `(x - a)(x - b)(x - c)` with Vieta's relations for its coefficients
  (`exists_eq_prod_of_splits_cubic`, `prod_X_sub_C_three`).
* A free module over `ℤ` with a nonempty basis is infinite (`not_finite_of_basis_int`).
* An alternative nonassociative ring, not necessarily unital, is flexible
  (`IsAlternative.isFlexible`), and `StructAlg R T` is alternative when its structure constants
  satisfy the alternative laws and their linearizations on basis elements
  (`StructAlg.isAlternative_of_tensor`).
* The Hurwitz quaternions `StructAlg ℤ HurwitzQuaternions.tensor` form a ring, with identity the
  basis element `1` and associativity checked on the structure constants
  (`HurwitzQuaternions.instRing`). -/

namespace Catalogue.Properties

open Polynomial

section General

variable {A : Type*}

/-- Let `A` be a nontrivial ring with a basis over `ℤ`, and let `n ≥ 2` be a natural number. Then
`n` is not a unit of `A`: from `nu = 1` it follows that `n^m u^m = 1` for every `m`, so every
coordinate of `1` is divisible by every power of `n`, which forces `1 = 0`. -/
theorem not_isUnit_natCast_of_basis [Ring A] [Nontrivial A] [Module ℤ A] {ι : Type*}
    (b : Module.Basis ι ℤ A) {n : ℕ} (hn : 2 ≤ n) : ¬IsUnit (n : A) := by
  rintro ⟨u, hu⟩
  have h1 : ∀ m : ℕ, (1 : A) = (n ^ m : ℕ) • ((u⁻¹ ^ m : Aˣ) : A) := by
    intro m
    rw [nsmul_eq_mul, Nat.cast_pow, ← hu, ← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow,
      mul_inv_cancel, Units.val_one]
  obtain ⟨i, hi⟩ : ∃ i, b.coord i 1 ≠ 0 := by
    by_contra! h
    exact one_ne_zero (b.ext_elem fun i => by
      rw [← b.coord_apply, h i, map_zero, Finsupp.zero_apply])
  have hdvd : ∀ m : ℕ, (n : ℤ) ^ m ∣ b.coord i 1 := fun m =>
    ⟨b.coord i ((u⁻¹ ^ m : Aˣ) : A), by
      conv_lhs => rw [h1 m]
      rw [map_nsmul, nsmul_eq_mul, Nat.cast_pow]⟩
  have hlt : (b.coord i 1).natAbs < ((n : ℤ) ^ (b.coord i 1).natAbs).natAbs := by
    rw [Int.natAbs_pow, Int.natAbs_natCast]
    exact Nat.lt_pow_self (by omega)
  exact hi (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (hdvd _) hlt)

/-- Let `A` be a nontrivial ring with a basis over `ℤ`. Then `2` is not a unit of `A`. -/
theorem not_isUnit_two_of_basis [Ring A] [Nontrivial A] [Module ℤ A] {ι : Type*}
    (b : Module.Basis ι ℤ A) : ¬IsUnit (2 : A) := by
  have := not_isUnit_natCast_of_basis b (le_refl 2)
  rwa [Nat.cast_ofNat] at this

/-- Let `A` be a nontrivial ring with a basis over `ℤ`. Then `2 ≠ 0` in `A`, since `2 = 0` would
make every coordinate of `1` vanish. -/
theorem two_ne_zero_of_basis [Ring A] [Nontrivial A] [Module ℤ A] {ι : Type*}
    (b : Module.Basis ι ℤ A) : (2 : A) ≠ 0 := by
  intro h
  apply one_ne_zero (α := A)
  refine b.ext_elem fun i => ?_
  have h2 : (2 : ℕ) • (1 : A) = 0 := by rw [two_nsmul, ← two_mul, mul_one, h]
  have := congrArg (b.coord i) h2
  rw [map_nsmul, map_zero, nsmul_eq_mul, Nat.cast_ofNat, mul_eq_zero] at this
  rw [← b.coord_apply, this.resolve_left two_ne_zero, map_zero, Finsupp.zero_apply]

/-- Let `A` be a nontrivial ring with a basis over `ℤ`. Then `A` is not a division ring, since
`2 ≠ 0` is not a unit. -/
theorem not_isDivisionRing_of_basis [Ring A] [Nontrivial A] [Module ℤ A] {ι : Type*}
    (b : Module.Basis ι ℤ A) : ¬IsDivisionRing A := by
  rintro ⟨D, hD⟩
  have h2 := two_ne_zero_of_basis b
  have hu := not_isUnit_two_of_basis b
  subst hD
  let := D
  exact hu (IsUnit.mk0 _ h2)

/-- Let `A` be a nontrivial commutative ring with a basis over `ℤ`. Then `A` is not a field, since
`2 ≠ 0` is not a unit. -/
theorem not_isField_of_basis [CommRing A] [Nontrivial A] [Module ℤ A] {ι : Type*}
    (b : Module.Basis ι ℤ A) : ¬IsField A := fun h => by
  obtain ⟨u, hu⟩ := h.mul_inv_cancel (two_ne_zero_of_basis b)
  exact not_isUnit_two_of_basis b (IsUnit.of_mul_eq_one u hu)

/-- Let `A` be a commutative ring and `S` a Euclidean domain, and let `e : A ≃ S` be a ring
isomorphism. Then `A` is a Euclidean domain, with the quotient, remainder, and order of `S`
carried back by `e`. -/
theorem isEuclideanDomain_of_ringEquiv [CommRing A] {S : Type*} [EuclideanDomain S]
    (e : A ≃+* S) : IsEuclideanDomain A := by
  have : Nontrivial A := e.symm.injective.nontrivial
  refine ⟨{ ‹CommRing A›, ‹Nontrivial A› with
    quotient := fun a b => e.symm (e a / e b)
    quotient_zero := fun a => by simp
    remainder := fun a b => e.symm (e a % e b)
    quotient_mul_add_remainder_eq := fun a b => e.injective (by
      simp [EuclideanDomain.div_add_mod])
    r := fun a b => EuclideanDomain.r (e a) (e b)
    r_wellFounded := InvImage.wf _ EuclideanDomain.r_wellFounded
    remainder_lt := fun a b hb => by
      simpa using EuclideanDomain.mod_lt (e a) (fun h => hb (e.injective (h.trans (map_zero e).symm)))
    mul_left_not_lt := fun a b hb => by
      simpa using EuclideanDomain.mul_left_not_lt (e a) (fun h => hb (e.injective (h.trans (map_zero e).symm))) }, rfl⟩

/-- Let `A` be a commutative ring and `B` a Dedekind domain, and let `e : A ≃ B` be a ring
isomorphism. Then `A` is a Dedekind domain: it is a noetherian integral domain, integrally closed,
and of dimension at most one, each property carried by `e`. -/
theorem isDedekindDomain_of_ringEquiv [CommRing A] {B : Type*} [CommRing B] [IsDedekindDomain B]
    (e : A ≃+* B) : IsDedekindDomain A := by
  have : IsDomain A := MulEquiv.isDomain B e.toMulEquiv
  have : IsNoetherianRing A := isNoetherianRing_of_ringEquiv B e.symm
  have : IsIntegrallyClosed A := IsIntegrallyClosed.of_equiv e.symm
  let _ : Algebra B A := e.symm.toRingHom.toAlgebra
  have : Algebra.IsIntegral B A :=
    ⟨fun x => ⟨Polynomial.X - Polynomial.C (e x), Polynomial.monic_X_sub_C _, by
      simp [RingHom.algebraMap_toAlgebra]⟩⟩
  have : Ring.DimensionLEOne A := Ring.DimensionLEOne.of_isIntegral B A
  exact { }

/-- Let `A` be a commutative ring, and let `a, b ∈ A` be non-units with `a + b = 1`. Then `A` is
not local. -/
theorem not_isLocal_of_add_eq_one [CommRing A] {a b : A} (hab : a + b = 1) (ha : ¬IsUnit a)
    (hb : ¬IsUnit b) : ¬IsLocal A := fun h => by
  have : IsLocalRing A := h
  exact (IsLocalRing.isUnit_or_isUnit_of_add_one hab).elim ha hb

/-- Let `A` be an integral domain that is not a field. Then `A` is not Artinian. -/
theorem not_isArtinianRing_of_not_isField [CommRing A] [IsDomain A] (h : ¬IsField A) :
    ¬IsArtinianRing A := fun _ => h (IsArtinianRing.isField_of_isDomain A)

/-- Let `A` be a ring of characteristic zero. Then `A` is infinite. -/
theorem not_finite_of_charZero [AddMonoidWithOne A] [CharZero A] : ¬Finite A := fun _ => by
  have : Infinite A := Infinite.of_injective _ Nat.cast_injective
  exact _root_.not_finite A

/-- Let `A` be a commutative ring and `K` a field, and let `ψ : A → K` be a surjective ring
homomorphism whose kernel consists of nilpotent elements. Then `A` is local: if `ψ(x)` is a unit
with inverse `ψ(y)`, then `xy - 1` is nilpotent, so `xy` and hence `x` are units. -/
theorem isLocal_of_surjective_of_isNilpotent [CommRing A] {K : Type*} [Field K] (ψ : A →+* K)
    (hψ : Function.Surjective ψ) (hker : ∀ z, ψ z = 0 → IsNilpotent z) : IsLocal A := by
  have : IsLocalHom ψ := ⟨fun x hx => by
    obtain ⟨y, hy⟩ := hψ (hx.unit⁻¹ : Kˣ)
    have hxy : ψ (x * y - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hy, IsUnit.mul_val_inv, sub_self]
    have hu : IsUnit (x * y) := by
      have := (hker _ hxy).isUnit_add_one
      rwa [sub_add_cancel] at this
    exact isUnit_of_mul_isUnit_left hu⟩
  exact ψ.domain_isLocalRing

/-- Let `A` be a ring, and let `x ≠ 0` be a nilpotent element of `A` that commutes with every
element. Then `A` is not semisimple: a complement `J` of the left ideal `I := Ax` gives
`1 = e + f` with `e ∈ I` and `f ∈ J`, so that `y = ye` for every `y ∈ I`; then `e = e^2` is
nilpotent, hence `0`, and `I = 0`. -/
theorem not_isSemisimple_of_isNilpotent_of_commute [Ring A] {x : A} (hc : ∀ y, x * y = y * x)
    (hx : IsNilpotent x) (hx0 : x ≠ 0) : ¬IsSemisimple A := fun h => by
  have : IsSemisimpleRing A := h
  set I := Submodule.span A {x}
  obtain ⟨J, hIJ⟩ := exists_isCompl I
  obtain ⟨e, he, f, hf, hef⟩ := Submodule.mem_sup.1 (hIJ.sup_eq_top ▸ Submodule.mem_top (x := 1))
  have hy : ∀ y ∈ I, y = y * e := by
    intro y hyI
    have h1 : y * f ∈ J := J.smul_mem y hf
    have h2 : y * f ∈ I := by
      have : y * f = y - y * e := by rw [show f = 1 - e by rw [← hef]; abel, mul_sub, mul_one]
      rw [this]
      exact I.sub_mem hyI (I.smul_mem y he)
    have h3 : y * f = 0 := (Submodule.disjoint_def.1 hIJ.disjoint) _ h2 h1
    calc y = y * (e + f) := by rw [hef, mul_one]
      _ = y * e := by rw [mul_add, h3, add_zero]
  have he2 : e * e = e := (hy e he).symm
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.1 he
  obtain ⟨m, hm⟩ := hx
  have hem : e ^ m = 0 := by
    rw [← hr, smul_eq_mul, (show Commute r x from (hc r).symm).mul_pow, hm, mul_zero]
  have hepow : ∀ k : ℕ, e ^ (k + 1) = e := by
    intro k
    induction k with
    | zero => rw [zero_add, pow_one]
    | succ k ih => rw [pow_succ, ih, he2]
  have he0 : e = 0 := by
    rcases m with _ | m
    · rw [pow_zero] at hem
      have : Nontrivial A := ⟨⟨x, 0, hx0⟩⟩
      exact absurd hem one_ne_zero
    · rwa [hepow m] at hem
  apply hx0
  rw [hy x (Submodule.mem_span_singleton_self x), he0, mul_zero]

/-- The property `frobenius` over a commutative ring `R`: `A` is a free `R`-module of finite rank,
and for some linear form `φ : A → R` the maps `a ↦ (x ↦ φ(ax))` and `b ↦ (x ↦ φ(xb))` from `A` to
its dual `Hom_R(A, R)` are bijective, so that `(a, b) ↦ φ(ab)` is a perfect pairing. Over a field
the bijectivity is equivalent to the nondegeneracy that `IsFrobenius` asks for. -/
def IsFrobeniusOver (R A : Type*) [CommRing R] [Ring A] [Algebra R A] : Prop :=
  Module.Free R A ∧ Module.Finite R A ∧ ∃ φ : A →ₗ[R] R,
    Function.Bijective (fun a : A => φ ∘ₗ LinearMap.mulLeft R a) ∧
    Function.Bijective (fun b : A => φ ∘ₗ LinearMap.mulRight R b)

/-- Let `R` be a finite commutative ring and `A` an `R`-algebra with a finite basis, and let
`φ : A → R` be a linear form such that `φ(ax) = 0` for every `x` forces `a = 0` and `φ(xb) = 0` for
every `x` forces `b = 0`. Then `A` is Frobenius over `R`: both maps from `A` to its dual are
injective, and `A` and its dual have the same number of elements. -/
theorem isFrobeniusOver_of_nondegenerate {R : Type*} [CommRing R] [Finite R] [Ring A] [Algebra R A]
    {ι : Type*} [Finite ι] (b : Module.Basis ι R A) (φ : A →ₗ[R] R)
    (hl : ∀ a : A, (∀ x, φ (a * x) = 0) → a = 0) (hr : ∀ c : A, (∀ x, φ (x * c) = 0) → c = 0) :
    IsFrobeniusOver R A := by
  classical
  have hfin : Module.Finite R A := Module.Finite.of_basis b
  have : Finite A := Module.finite_of_finite R
  have hcard : Nat.card (Module.Dual R A) = Nat.card A := (Nat.card_congr b.toDualEquiv.toEquiv).symm
  have : Finite (Module.Dual R A) := Finite.of_equiv A b.toDualEquiv.toEquiv
  refine ⟨Module.Free.of_basis b, hfin, φ, ?_, ?_⟩
  · refine Function.Injective.bijective_of_nat_card_le (fun a a' h => ?_) hcard.le
    rw [← sub_eq_zero]
    exact hl _ fun x => by
      have := LinearMap.congr_fun h x
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply] at this
      rw [sub_mul, map_sub, this, sub_self]
  · refine Function.Injective.bijective_of_nat_card_le (fun c c' h => ?_) hcard.le
    rw [← sub_eq_zero]
    exact hr _ fun x => by
      have := LinearMap.congr_fun h x
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply] at this
      rw [mul_sub, map_sub, this, sub_self]

/-- Let `R` be a finite nonzero commutative ring and `f` a monic polynomial of degree `n` over `R`.
Then `R[x]/(f)` is Frobenius over `R`, with the linear form `φ` that takes the coefficient of
`x^(n - 1)` in the remainder modulo `f`: for the remainder `r ≠ 0` of degree `m < n` of an element
`a ≠ 0`, `φ(a x^(n - 1 - m))` is the leading coefficient of `r`. -/
theorem isFrobeniusOver_adjoinRoot {R : Type*} [CommRing R] [Finite R] [Nontrivial R] {f : R[X]}
    (hf : f.Monic) : IsFrobeniusOver R (AdjoinRoot f) := by
  let φ : AdjoinRoot f →ₗ[R] R :=
    (Polynomial.lcoeff R (f.natDegree - 1)).comp (AdjoinRoot.modByMonicHom hf)
  have hl : ∀ a : AdjoinRoot f, (∀ x, φ (a * x) = 0) → a = 0 := by
    intro a ha
    by_contra hne
    induction a using AdjoinRoot.induction_on with
    | ih p =>
    by_cases hf1 : f = 1
    · exact hne (AdjoinRoot.mk_eq_zero.2 (hf1 ▸ one_dvd p))
    set r := p %ₘ f with hr_def
    have hr : AdjoinRoot.mk f r = AdjoinRoot.mk f p := by
      rw [AdjoinRoot.mk_eq_mk, ← modByMonic_add_div p f, hr_def, sub_add_cancel_left, dvd_neg]
      exact dvd_mul_right _ _
    have hr0 : r ≠ 0 := fun h => hne (by rw [← hr, h, map_zero])
    have hrdeg : r.natDegree < f.natDegree := natDegree_modByMonic_lt p hf hf1
    set k := f.natDegree - 1 - r.natDegree
    have hdeg : (r * X ^ k).natDegree = f.natDegree - 1 := by
      rw [natDegree_mul_X_pow k hr0]
      omega
    have hb := ha (AdjoinRoot.mk f (X ^ k))
    rw [← hr, ← map_mul] at hb
    change (Polynomial.lcoeff R (f.natDegree - 1)) (AdjoinRoot.modByMonicHom hf
      (AdjoinRoot.mk f (r * X ^ k))) = 0 at hb
    rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hf).2
      (degree_lt_degree (by omega)), lcoeff_apply,
      show f.natDegree - 1 = r.natDegree + k by omega, coeff_mul_X_pow] at hb
    exact hr0 (leadingCoeff_eq_zero.1 hb)
  exact isFrobeniusOver_of_nondegenerate (AdjoinRoot.powerBasis' hf).basis φ hl
    fun c hc => hl c fun x => by rw [mul_comm]; exact hc x

end General

section Polynomials

/-- Let `f` be a monic polynomial over `ℤ` whose reduction `f̄` modulo `2` has degree between `1`
and `3` and no root in `𝔽_2`. Then the image of `f` in `ℚ[x]` is irreducible: `f̄` is irreducible,
so the monic `f` is irreducible over `ℤ`, and by Gauss's lemma over `ℚ`. -/
theorem irreducible_map_rat_of_mod_two {f : ℤ[X]} (hm : f.Monic)
    (hdeg : (f.map (Int.castRingHom (ZMod 2))).natDegree ∈ Finset.Icc 1 3)
    (hroot : ∀ x, ¬(f.map (Int.castRingHom (ZMod 2))).IsRoot x) :
    Irreducible (f.map (Int.castRingHom ℚ)) := by
  have h2 := irreducible_of_degree_le_three_of_not_isRoot hdeg hroot
  have hz := hm.irreducible_of_irreducible_map (Int.castRingHom (ZMod 2)) f h2
  exact (Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast hm.isPrimitive).1 hz

/-- Let `a`, `b`, and `c` be elements of a commutative ring `K`. Then
`(x - a)(x - b)(x - c) = x^3 - (a + b + c)x^2 + (ab + bc + ca)x - abc`. -/
theorem prod_X_sub_C_three {K : Type*} [CommRing K] (a b c : K) :
    (X - C a) * (X - C b) * (X - C c) =
      X ^ 3 - C (a + b + c) * X ^ 2 + C (a * b + b * c + c * a) * X - C (a * b * c) := by
  simp only [map_add, map_mul]
  ring

/-- Let `s`, `t`, and `u` be elements of a commutative ring `K`. Then the coefficients of
`x^2`, `x`, and `1` in `x^3 - sx^2 + tx - u` are `-s`, `t`, and `-u`. -/
theorem coeff_cubic {K : Type*} [CommRing K] (s t u : K) :
    (X ^ 3 - C s * X ^ 2 + C t * X - C u).coeff 2 = -s ∧
      (X ^ 3 - C s * X ^ 2 + C t * X - C u).coeff 1 = t ∧
      (X ^ 3 - C s * X ^ 2 + C t * X - C u).coeff 0 = -u := by
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [coeff_sub, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C] <;> norm_num

/-- Let `f` be a monic polynomial of degree `3` over a field `K` that splits over `K`. Then
`f = (x - a)(x - b)(x - c)` for some `a, b, c ∈ K`. -/
theorem exists_eq_prod_of_splits_cubic {K : Type*} [Field K] {f : K[X]} (hs : f.Splits)
    (hm : f.Monic) (hdeg : f.natDegree = 3) :
    ∃ a b c : K, f = (X - C a) * (X - C b) * (X - C c) := by
  obtain ⟨a, b, c, habc⟩ := Multiset.card_eq_three.1 (hs.natDegree_eq_card_roots ▸ hdeg)
  refine ⟨a, b, c, ?_⟩
  conv_lhs => rw [hs.eq_prod_roots_of_monic hm, habc]
  simp [mul_assoc]

end Polynomials

section Orders

variable {A : Type*}

/-- Let `A` be a module over `ℤ` with a nonempty basis `b`. Then `A` is infinite, since
`n ↦ n b_i` is injective. -/
theorem not_finite_of_basis_int [AddCommGroup A] [Module ℤ A] {ι : Type*} [Nonempty ι]
    (b : Module.Basis ι ℤ A) : ¬Finite A := fun _ => by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have : Infinite A := Infinite.of_injective (fun n : ℤ => n • b i) fun m n h => by
    simpa using congrArg (b.coord i) h
  exact _root_.not_finite A

/-- Let `A` be a nonassociative ring, not necessarily unital, that is alternative. Then `A` is
flexible: the linearized left alternative law at `(x, y, x)` and the right alternative law at
`(y, x)` give `(xy)x = x(yx)`. -/
theorem IsAlternative.isFlexible [NonUnitalNonAssocRing A] (h : IsAlternative A) :
    IsFlexible A := by
  intro x y
  have e : x * (y * x) - x * y * x =
      ((x + y) * ((x + y) * x) - (x + y) * (x + y) * x) - (x * (x * x) - x * x * x) -
        (y * (y * x) - y * y * x) + (y * x * x - y * (x * x)) := by
    simp only [mul_add, add_mul]
    abel
  rw [(h (x + y) x).1, (h x x).1, (h y x).1, (h x y).2] at e
  simp only [sub_self, add_zero] at e
  exact (sub_eq_zero.1 e).symm

end Orders

end Catalogue.Properties

namespace Catalogue.StructAlg

open OpenTanuki Properties

variable {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}

/-- `StructAlg R T` is alternative when its structure constants satisfy the equations of the left
alternative law `e_i (e_i e_k) = (e_i e_i) e_k` and of its linearization
`e_i (e_j e_k) + e_j (e_i e_k) = (e_i e_j) e_k + (e_j e_i) e_k`, and the equations of the right
alternative law `(e_k e_i) e_i = e_k (e_i e_i)` and of its linearization
`(e_k e_i) e_j + (e_k e_j) e_i = e_k (e_i e_j) + e_k (e_j e_i)`, coordinate by coordinate. -/
theorem isAlternative_of_tensor
    (hl : ∀ i k l, ∑ m, T i k m * T i m l = ∑ m, T i i m * T m k l)
    (hl' : ∀ i j k l, ∑ m, T j k m * T i m l + ∑ m, T i k m * T j m l =
      ∑ m, T i j m * T m k l + ∑ m, T j i m * T m k l)
    (hr : ∀ i k l, ∑ m, T k i m * T m i l = ∑ m, T i i m * T k m l)
    (hr' : ∀ i j k l, ∑ m, T k i m * T m j l + ∑ m, T k j m * T m i l =
      ∑ m, T i j m * T k m l + ∑ m, T j i m * T k m l) : IsAlternative (StructAlg R T) :=
  isAlternative_of_basis basis
    (fun i k => ext fun l => by
      rw [basis_mul_basis_mul_basis_apply', basis_mul_basis_mul_basis_apply, hl])
    (fun i j k => ext fun l => by
      rw [add_apply, add_apply, basis_mul_basis_mul_basis_apply', basis_mul_basis_mul_basis_apply',
        basis_mul_basis_mul_basis_apply, basis_mul_basis_mul_basis_apply, hl'])
    (fun i k => ext fun l => by
      rw [basis_mul_basis_mul_basis_apply, basis_mul_basis_mul_basis_apply', hr])
    (fun i j k => ext fun l => by
      rw [add_apply, add_apply, basis_mul_basis_mul_basis_apply, basis_mul_basis_mul_basis_apply,
        basis_mul_basis_mul_basis_apply', basis_mul_basis_mul_basis_apply', hr'])

end Catalogue.StructAlg

namespace Catalogue.HurwitzQuaternions

open OpenTanuki

/-- The structure constants of the Hurwitz quaternions satisfy the associativity equations
`∑ m, T i j m * T m k l = ∑ m, T j k m * T i m l`, checked by evaluation. -/
theorem tensor_assoc : ∀ i j k l : Fin 4, ∑ m, tensor i j m * tensor m k l =
    ∑ m, tensor j k m * tensor i m l := by
  decide +kernel

/-- The basis element `1` of the Hurwitz quaternions is a left identity in the structure
constants, `T 0 j k = δ_jk`. -/
theorem tensor_one_left : ∀ j k : Fin 4, tensor 0 j k = if j = k then 1 else 0 := by
  decide +kernel

/-- The basis element `1` of the Hurwitz quaternions is a right identity in the structure
constants, `T i 0 k = δ_ik`. -/
theorem tensor_one_right : ∀ i k : Fin 4, tensor i 0 k = if i = k then 1 else 0 := by
  decide +kernel

/-- The ring of Hurwitz quaternions: the product of `StructAlg ℤ HurwitzQuaternions.tensor`, which
is associative by `tensor_assoc`, with the basis element `1` as identity. -/
noncomputable instance instRing : Ring HurwitzQuaternions :=
  StructAlg.ring (StructAlg.basis 0) (StructAlg.basis_mul_of_tensor tensor_one_left)
    (StructAlg.mul_basis_of_tensor tensor_one_right) (StructAlg.mul_assoc_of_tensor tensor_assoc)

end Catalogue.HurwitzQuaternions
