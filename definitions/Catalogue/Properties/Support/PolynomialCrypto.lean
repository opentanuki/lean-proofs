import Catalogue.Properties.Transfer
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Jacobson.Semiprimary
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.RingTheory.Norm.Basic
import Mathlib.Tactic.NormNum.Prime

/-! Lemmas for the properties of the polynomial quotients and the fields and rings of
cryptography, which are rings of Mathlib or quotients `R[x]/(f)` given as `AdjoinRoot f`.

* Every monoid is unital, every semigroup is associative, and every commutative magma is
  commutative (`isUnital_of_mulOneClass`, `isAssociative_of_semigroup`,
  `isCommutative_of_commMagma`), which settles these three properties for every commutative ring
  of these families.
* For a monic polynomial `f` over a field, `K[x]/(f)` is Frobenius, with the linear form that takes
  the coefficient of `x^(n - 1)` (`isFrobenius_adjoinRoot`).
* For an irreducible `p` over a field and `k ≥ 1`, `K[x]/(p^k)` is local, since an element is a
  unit as soon as `p` does not divide its representative (`isLocal_adjoinRoot_pow`), in
  particular `K[x]/(x^n)` for `n ≥ 1` (`isLocal_adjoinRoot_X_pow`).
* For a squarefree `f` over a field, `K[x]/(f)` is semisimple, since it is Artinian and has no
  nonzero nilpotent element (`isSemisimple_adjoinRoot_of_squarefree`), and a commutative ring with
  a nonzero nilpotent element is not semisimple (`not_isSemisimple_of_isNilpotent`), such as
  `R[x]/(x^n)` for `n ≥ 2` (`not_isSemisimple_adjoinRoot_X_pow`).
* For an irreducible `f` over a field, `K[x]/(f)` is a field (`isField_adjoinRoot`), and
  `R[x]/(f)` is not a field when `f = ab` with `f` dividing neither `a` nor `b`
  (`not_isField_adjoinRoot`), which holds for a monic `f` when `a` and `b` are nonzero of smaller
  degree, whose classes are then nonzero (`adjoinRoot_mk_ne_zero`). -/

namespace Catalogue.Properties

open Polynomial

/-! ### Rings -/

section Rings

variable {A : Type*}

/-- A monoid, or more generally a type with a product and a two-sided identity `1`, is unital. -/
theorem isUnital_of_mulOneClass [MulOneClass A] : IsUnital A :=
  ⟨⟨1, fun x => ⟨one_mul x, mul_one x⟩⟩⟩

/-- A semigroup, such as a ring, is associative. -/
theorem isAssociative_of_semigroup [Semigroup A] : IsAssociative A :=
  isAssociative_iff.2 mul_assoc

/-- A commutative magma, such as a commutative ring, is commutative. -/
theorem isCommutative_of_commMagma [CommMagma A] : IsCommutative A :=
  isCommutative_iff.2 mul_comm

/-- A commutative ring with a nonzero nilpotent element `x` is not semisimple. -/
theorem not_isSemisimple_of_isNilpotent [CommRing A] {x : A} (hx : IsNilpotent x) (hx0 : x ≠ 0) :
    ¬IsSemisimple A := fun h => by
  have : IsSemisimpleRing A := h
  exact hx0 hx.eq_zero

end Rings

/-! ### Quotients of polynomial rings -/

section AdjoinRoot

/-- For a monic polynomial `f` of degree `n` over a commutative ring `R`, the class of a nonzero
polynomial `g` of degree less than `n` is not zero in `R[x]/(f)`. -/
theorem adjoinRoot_mk_ne_zero {R : Type*} [CommRing R] {f g : R[X]} (hf : f.Monic) (hg : g ≠ 0)
    (hdeg : g.natDegree < f.natDegree) : AdjoinRoot.mk f g ≠ 0 :=
  AdjoinRoot.mk_ne_zero_of_natDegree_lt hf hg hdeg

/-- Over a nontrivial commutative ring `R`, the truncated polynomial algebra `R[x]/(x^n)` is not
semisimple for `n ≥ 2`, since the class of `x` is a nonzero nilpotent element. -/
theorem not_isSemisimple_adjoinRoot_X_pow {R : Type*} [CommRing R] [Nontrivial R] {n : ℕ}
    (hn : 2 ≤ n) : ¬IsSemisimple (AdjoinRoot (X ^ n : R[X])) :=
  not_isSemisimple_of_isNilpotent ⟨n, by rw [← map_pow, AdjoinRoot.mk_self]⟩
    (adjoinRoot_mk_ne_zero (monic_X_pow n) X_ne_zero (by rw [natDegree_X, natDegree_X_pow]; omega))

/-- `R[x]/(f)` is not a field when `f = ab` for polynomials `a` and `b` that `f` does not divide,
since then the classes of `a` and `b` are nonzero and their product is zero. -/
theorem not_isField_adjoinRoot {R : Type*} [CommRing R] {f a b : R[X]} (hab : f = a * b)
    (ha : ¬f ∣ a) (hb : ¬f ∣ b) : ¬IsField (AdjoinRoot f) := fun h => by
  let := h.toField
  have h0 : AdjoinRoot.mk f a * AdjoinRoot.mk f b = 0 := by
    rw [← map_mul, ← hab, AdjoinRoot.mk_self]
  rcases mul_eq_zero.1 h0 with h1 | h1
  · exact ha (AdjoinRoot.mk_eq_zero.1 h1)
  · exact hb (AdjoinRoot.mk_eq_zero.1 h1)

variable {K : Type*} [Field K]

/-- For an irreducible polynomial `f` over a field `K`, `K[x]/(f)` is a field. -/
theorem isField_adjoinRoot {f : K[X]} (hf : Irreducible f) : IsField (AdjoinRoot f) := by
  have := Fact.mk hf
  exact Field.toIsField _

/-- For a monic polynomial `f` of degree `n` over a field `K`, the quotient `K[x]/(f)` is a
Frobenius algebra over `K`: for the linear form `φ` that takes the coefficient of `x^(n - 1)` in
the remainder modulo `f`, and the remainder `r ≠ 0` of degree `m < n` of an element `a ≠ 0`,
`φ(a x^(n - 1 - m))` is the leading coefficient of `r`. -/
theorem isFrobenius_adjoinRoot {f : K[X]} (hf : f.Monic) : IsFrobenius K (AdjoinRoot f) := by
  have := (AdjoinRoot.powerBasis' hf).finite
  let φ : AdjoinRoot f →ₗ[K] K :=
    (Polynomial.lcoeff K (f.natDegree - 1)).comp (AdjoinRoot.modByMonicHom hf)
  refine isFrobenius_of_left φ fun a ha => ?_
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
  change (Polynomial.lcoeff K (f.natDegree - 1)) (AdjoinRoot.modByMonicHom hf
    (AdjoinRoot.mk f (r * X ^ k))) = 0 at hb
  rw [AdjoinRoot.modByMonicHom_mk, (modByMonic_eq_self_iff hf).2
    (degree_lt_degree (by omega)), lcoeff_apply,
    show f.natDegree - 1 = r.natDegree + k by omega, coeff_mul_X_pow] at hb
  exact hr0 (leadingCoeff_eq_zero.1 hb)

/-- For an irreducible polynomial `p` over a field `K` and `k ≥ 1`, the quotient `K[x]/(p^k)` is a
local ring: the class of a polynomial `g` that `p` does not divide is a unit, since `g` is then
coprime to `p^k`, and if `p` divided the representatives of two classes with sum `1`, it would
divide `1`. -/
theorem isLocal_adjoinRoot_pow {p : K[X]} (hp : Irreducible p) {k : ℕ} (hk : k ≠ 0) :
    IsLocal (AdjoinRoot (p ^ k)) := by
  have : Nontrivial (AdjoinRoot (p ^ k)) := AdjoinRoot.nontrivial _ (by
    rw [degree_pow, degree_eq_natDegree hp.ne_zero]
    have := hp.natDegree_pos
    intro h
    rw [nsmul_eq_mul] at h
    norm_cast at h
    simp only [mul_eq_zero] at h
    omega)
  have hunit : ∀ g : K[X], ¬p ∣ g → IsUnit (AdjoinRoot.mk (p ^ k) g) := by
    intro g hg
    obtain ⟨u, v, huv⟩ := ((hp.coprime_iff_not_dvd).2 hg).pow_left (m := k)
    refine IsUnit.of_mul_eq_one (AdjoinRoot.mk _ v) ?_
    rw [← map_mul, ← sub_eq_zero, ← map_one (AdjoinRoot.mk (p ^ k)), ← map_sub,
      AdjoinRoot.mk_eq_zero]
    exact ⟨-u, by linear_combination huv⟩
  refine ⟨fun {a b} hab => ?_⟩
  induction a using AdjoinRoot.induction_on with
  | ih g =>
  induction b using AdjoinRoot.induction_on with
  | ih h =>
  by_cases hg : p ∣ g
  · refine Or.inr (hunit h fun hh => hp.not_isUnit (isUnit_of_dvd_one ?_))
    have h1 : p ^ k ∣ g + h - 1 := AdjoinRoot.mk_eq_zero.1 (by
      rw [map_sub, map_add, hab, map_one, sub_self])
    have h2 := dvd_sub (dvd_add hg hh) ((dvd_pow_self p hk).trans h1)
    rwa [sub_sub_cancel] at h2
  · exact Or.inl (hunit g hg)

/-- Over a field `K`, the truncated polynomial algebra `K[x]/(x^n)` is local for `n ≥ 1`. -/
theorem isLocal_adjoinRoot_X_pow {n : ℕ} (hn : 1 ≤ n) : IsLocal (AdjoinRoot (X ^ n : K[X])) :=
  isLocal_adjoinRoot_pow irreducible_X (by omega)

/-- For a squarefree polynomial `f` over a field `K`, the quotient `K[x]/(f)` is semisimple: it
has finite dimension over `K`, so it is Artinian, and it has no nonzero nilpotent element, since
`f ∣ g^m` forces `f ∣ g`. -/
theorem isSemisimple_adjoinRoot_of_squarefree {f : K[X]} (hf : Squarefree f) :
    IsSemisimple (AdjoinRoot f) := by
  have := (AdjoinRoot.powerBasis hf.ne_zero).finite
  have : IsArtinianRing (AdjoinRoot f) := IsArtinianRing.of_finite K _
  have : IsReduced (AdjoinRoot f) := ⟨fun x ⟨m, hm⟩ => by
    induction x using AdjoinRoot.induction_on with
    | ih g =>
    rw [← map_pow, AdjoinRoot.mk_eq_zero] at hm
    rcases eq_or_ne m 0 with rfl | hm0
    · rw [pow_zero] at hm
      exact AdjoinRoot.mk_eq_zero.2 (hm.trans (one_dvd g))
    · exact AdjoinRoot.mk_eq_zero.2 ((hf.dvd_pow_iff_dvd hm0).1 hm)⟩
  exact IsArtinianRing.isSemisimpleRing_of_isReduced _

end AdjoinRoot

end Catalogue.Properties
