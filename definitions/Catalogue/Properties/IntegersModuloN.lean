import Catalogue.IntegersModuloN
import Catalogue.Properties.Integers
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.IsPrimePow
import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.RingTheory.LocalRing.NonLocalRing
import Mathlib.RingTheory.ZMod.LocalRing

/-! The properties of the rings `ℤ/n` of integers modulo `n` that the record O000951 asserts.
The record asks for `n ≥ 2`; most statements hold for every `n`, and each says which `n` it needs.

* `ℤ/n` is unital, associative, and commutative for every `n` (`isUnital`, `isAssociative`,
  `isCommutative`), and finite and Artinian for `n ≠ 0` (`isFiniteRing`, `isArtinianRing`), while
  it is noetherian for every `n` (`isNoetherianRing`).
* `ℤ/n` is a field exactly when `n` is prime (`isField_iff`), and for `n ≠ 0` it is an integral
  domain and a principal ideal domain exactly when `n` is prime (`isIntegralDomain_iff`,
  `isPrincipalIdealDomain_iff`), since a domain of characteristic `n ≠ 0` has prime
  characteristic.
* `ℤ/n` is local exactly when `n` is a prime power (`isLocal_iff`): `ℤ/p^k` is local by Mathlib,
  and otherwise `ℤ/n ≅ ℤ/p^a × ℤ/m` with `m ≥ 2` prime to `p` by the Chinese remainder theorem.
* For `n ≠ 0`, `ℤ/n` is reduced exactly when `n` is squarefree (`isReducedRing_iff`), and
  semisimple exactly when it is reduced, being Artinian (`isSemisimple_iff`). -/

namespace Catalogue.IntegersModuloN

open Properties

/-- Let `n` be a natural number. Then `ℤ/n` is unital, with identity the residue of `1`. -/
theorem isUnital (n : ℕ) : Properties.IsUnital (IntegersModuloN n) :=
  isUnital_of_mulOneClass

/-- Let `n` be a natural number. Then `ℤ/n` is associative. -/
theorem isAssociative (n : ℕ) : IsAssociative (IntegersModuloN n) :=
  isAssociative_of_semigroup

/-- Let `n` be a natural number. Then `ℤ/n` is commutative. -/
theorem isCommutative (n : ℕ) : IsCommutative (IntegersModuloN n) :=
  isCommutative_of_commMagma

/-- Let `n ≠ 0` be a natural number. Then `ℤ/n` is finite, with the `n` elements
`0, 1, …, n - 1`. -/
theorem isFiniteRing {n : ℕ} (hn : n ≠ 0) : IsFiniteRing (IntegersModuloN n) := by
  have : NeZero n := ⟨hn⟩
  exact inferInstanceAs (Finite (ZMod n))

/-- Let `n ≠ 0` be a natural number. Then `ℤ/n` is Artinian, being finite. -/
theorem isArtinianRing {n : ℕ} (hn : n ≠ 0) : IsArtinianRing (IntegersModuloN n) := by
  have : Finite (ZMod n) := isFiniteRing hn
  exact isArtinian_of_finite

/-- Let `n` be a natural number. Then `ℤ/n` is noetherian: it is finite for `n ≠ 0`, and it is `ℤ`
for `n = 0`. -/
theorem isNoetherianRing (n : ℕ) : IsNoetherianRing (IntegersModuloN n) := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact inferInstanceAs (IsNoetherianRing ℤ)
  · have : Finite (ZMod n) := isFiniteRing hn
    exact isNoetherian_of_finite _ _

/-- For `n ≠ 0`, an integral domain `ℤ/n` has prime characteristic `n`. -/
private theorem prime_of_isDomain {n : ℕ} (hn : n ≠ 0) (h : IsDomain (ZMod n)) : n.Prime := by
  have : NeZero n := ⟨hn⟩
  exact (CharP.char_is_prime_of_pos (ZMod n) n).out

/-- Let `n` be a natural number. Then `ℤ/n` is a field exactly when `n` is prime. -/
theorem isField_iff (n : ℕ) : Properties.IsField (IntegersModuloN n) ↔ n.Prime := by
  constructor
  · intro h
    rcases eq_or_ne n 0 with rfl | hn
    · exact absurd h Int.not_isField
    · let := h.toField
      exact prime_of_isDomain hn inferInstance
  · intro hp
    have : Fact n.Prime := ⟨hp⟩
    exact Field.toIsField (ZMod n)

/-- Let `n ≠ 0` be a natural number. Then `ℤ/n` is an integral domain exactly when `n` is
prime. -/
theorem isIntegralDomain_iff {n : ℕ} (hn : n ≠ 0) :
    IsIntegralDomain (IntegersModuloN n) ↔ n.Prime := by
  constructor
  · exact fun h => prime_of_isDomain hn h.2
  · intro hp
    have : Fact n.Prime := ⟨hp⟩
    exact ⟨isCommutative n, inferInstanceAs (IsDomain (ZMod n))⟩

/-- Let `n ≠ 0` be a natural number. Then `ℤ/n` is a principal ideal domain exactly when `n` is
prime. -/
theorem isPrincipalIdealDomain_iff {n : ℕ} (hn : n ≠ 0) :
    IsPrincipalIdealDomain (IntegersModuloN n) ↔ n.Prime := by
  constructor
  · exact fun h => prime_of_isDomain hn h.1
  · intro hp
    have : Fact n.Prime := ⟨hp⟩
    exact ⟨inferInstanceAs (IsDomain (ZMod n)), inferInstanceAs (IsPrincipalIdealRing (ZMod n))⟩

/-- Let `n` be a natural number that is not a prime power. Then `ℤ/n` is not local. -/
private theorem not_isLocal_of_not_isPrimePow {n : ℕ} (h : ¬IsPrimePow n) :
    ¬IsLocal (ZMod n) := by
  intro hloc
  have : IsLocalRing (ZMod n) := hloc
  rcases eq_or_ne n 0 with rfl | hn0
  · exact Integers.not_isLocal hloc
  rcases eq_or_ne n 1 with rfl | hn1
  · have : Nontrivial (ZMod 1) := IsLocalRing.toNontrivial
    exact (ZMod.nontrivial_iff.1 this) rfl
  set p := n.minFac
  have hp : p.Prime := Nat.minFac_prime hn1
  obtain ⟨e, m, hpm, hnm⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn0 p hp.one_lt.ne'
  have he : e ≠ 0 := by
    rintro rfl
    rw [pow_zero, one_mul] at hnm
    exact hpm (hnm ▸ Nat.minFac_dvd n)
  have hm : m ≠ 1 := by
    rintro rfl
    exact h ((isPrimePow_nat_iff n).2 ⟨p, e, hp, Nat.pos_of_ne_zero he, by rw [hnm, mul_one]⟩)
  have hm0 : m ≠ 0 := by
    rintro rfl
    exact hn0 (by rw [hnm, mul_zero])
  have hcop : (p ^ e).Coprime m := Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).2 hpm)
  have : Nontrivial (ZMod (p ^ e)) := ZMod.nontrivial_iff.2 (Nat.one_lt_pow he hp.one_lt).ne'
  have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.2 hm
  have e1 : ZMod n ≃+* ZMod (p ^ e) × ZMod m := (ZMod.ringEquivCongr hnm).trans
    (ZMod.chineseRemainder hcop)
  exact IsLocalRing.not_isLocalRing_of_prod_of_nontrivial (ZMod (p ^ e)) (ZMod m) ((isLocal_congr e1).1 hloc)

/-- Let `n` be a natural number. Then `ℤ/n` is local exactly when `n` is a power `p^k` of a prime
`p` with `k ≥ 1`. -/
theorem isLocal_iff (n : ℕ) : IsLocal (IntegersModuloN n) ↔ IsPrimePow n := by
  constructor
  · intro h
    by_contra hn
    exact not_isLocal_of_not_isPrimePow hn h
  · intro h
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).1 h
    have : Fact p.Prime := ⟨hp⟩
    have : NeZero k := ⟨hk.ne'⟩
    exact inferInstanceAs (IsLocalRing (ZMod (p ^ k)))

/-- Let `n ≠ 0` be a natural number. Then `ℤ/n` is reduced exactly when `n` is squarefree: if
`n` is squarefree, then `n ∣ a^m` forces `n ∣ a`, and if `x^2 ∣ n`, say `n = x^2 c`, then the
residue of `xc` squares to `0`, so that `n ∣ xc` and `x` is a unit. -/
theorem isReducedRing_iff {n : ℕ} (hn : n ≠ 0) :
    IsReducedRing (IntegersModuloN n) ↔ Squarefree n := by
  have : NeZero n := ⟨hn⟩
  constructor
  · intro h
    have : IsReduced (ZMod n) := h
    intro x hx
    obtain ⟨c, hc⟩ := hx
    have hsq : ((x * c : ℕ) : ZMod n) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact ⟨c, by rw [hc]; ring⟩
    have h0 : ((x * c : ℕ) : ZMod n) = 0 := IsReduced.eq_zero _ ⟨2, hsq⟩
    rw [ZMod.natCast_eq_zero_iff, hc] at h0
    have hxc : x * c ≠ 0 := by
      intro h'
      apply hn
      rw [hc, mul_assoc, h', mul_zero]
    rw [Nat.isUnit_iff]
    obtain ⟨d, hd⟩ := h0
    have : x * c * 1 = x * c * (x * d) := by rw [mul_one]; nth_rw 1 [hd]; ring
    have := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hxc) this
    exact Nat.eq_one_of_mul_eq_one_right this.symm
  · intro h
    refine ⟨fun x ⟨m, hm⟩ => ?_⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [pow_zero] at hm
      have := subsingleton_of_zero_eq_one hm.symm
      exact Subsingleton.elim x 0
    · rw [← ZMod.natCast_zmod_val x] at hm ⊢
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff] at hm
      rw [ZMod.natCast_eq_zero_iff]
      exact (h.dvd_pow_iff_dvd hm0).1 hm

/-- Let `n ≠ 0` be a natural number. Then `ℤ/n` is semisimple exactly when `n` is squarefree:
being Artinian, `ℤ/n` is semisimple exactly when it is reduced. -/
theorem isSemisimple_iff {n : ℕ} (hn : n ≠ 0) :
    IsSemisimple (IntegersModuloN n) ↔ Squarefree n := by
  rw [← isReducedRing_iff hn]
  constructor
  · intro h
    exact ⟨fun x hx => by_contra fun hx0 => not_isSemisimple_of_isNilpotent hx hx0 h⟩
  · intro h
    have : IsReduced (ZMod n) := h
    have : IsArtinianRing (ZMod n) := isArtinianRing hn
    exact IsArtinianRing.isSemisimpleRing_of_isReduced _

end Catalogue.IntegersModuloN
