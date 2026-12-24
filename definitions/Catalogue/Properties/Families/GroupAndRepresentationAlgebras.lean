import Catalogue.Properties.Transfer
import Mathlib.RepresentationTheory.Maschke
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.RingTheory.Jacobson.Semiprimary

/-! The properties that every group algebra of the family of group and representation algebras
shares. Each group algebra `R[G]` of the catalogue is Mathlib's `MonoidAlgebra R G`, the free
`R`-module with basis `e_g` for `g ∈ G` and product `e_g e_h := e_{gh}`, so its properties follow
from those of `G`.

* `R[M]` is unital and associative for every monoid `M` (`monoidAlgebra_isUnital`,
  `monoidAlgebra_isAssociative`).
* `R[M]` is commutative when `M` is commutative (`monoidAlgebra_isCommutative`), and it is not
  commutative over a nonzero ring when two elements of `M` do not commute, since `e_g e_h = e_{gh}`
  and `e_h e_g = e_{hg}` are then different basis elements (`monoidAlgebra_not_isCommutative`).
* Over a field `F` in which the order of a finite group `G` is not zero, `F[G]` is semisimple, which
  is Maschke's theorem (`monoidAlgebra_isSemisimple`).
* Over a field `F`, `F[G]` is Frobenius for every finite group `G`, with the linear form taking the
  coefficient of `e_1` (`monoidAlgebra_isFrobenius`).
* A field `F` of characteristic `0` or of characteristic greater than `n` does not have
  characteristic dividing `n!` (`not_ringChar_dvd_factorial`). -/

namespace Catalogue.GroupAndRepresentationAlgebras

open Properties

/-- For every semiring `R` and every monoid `M`, the monoid algebra `R[M]` is unital, with identity
`e_1`. -/
theorem monoidAlgebra_isUnital (R M : Type*) [Semiring R] [Monoid M] :
    Properties.IsUnital (MonoidAlgebra R M) :=
  MulOneClass.isUnital

/-- For every semiring `R` and every monoid `M`, the monoid algebra `R[M]` is associative. -/
theorem monoidAlgebra_isAssociative (R M : Type*) [Semiring R] [Monoid M] :
    IsAssociative (MonoidAlgebra R M) :=
  isAssociative_iff.2 mul_assoc

/-- For every commutative semiring `R` and every monoid `M` whose elements commute with each other,
the monoid algebra `R[M]` is commutative. -/
theorem monoidAlgebra_isCommutative (R M : Type*) [CommSemiring R] [Monoid M]
    (h : ∀ g h : M, g * h = h * g) : IsCommutative (MonoidAlgebra R M) := by
  let : CommMonoid M := { ‹Monoid M› with mul_comm := h }
  exact isCommutative_iff.2 mul_comm

/-- For every nonzero semiring `R` and every monoid `M` with elements `g` and `h` such that
`gh ≠ hg`, the monoid algebra `R[M]` is not commutative, since `e_g e_h = e_{gh}` and
`e_h e_g = e_{hg}` are different basis elements. -/
theorem monoidAlgebra_not_isCommutative (R M : Type*) [Semiring R] [Nontrivial R] [Monoid M]
    {g h : M} (hgh : g * h ≠ h * g) : ¬IsCommutative (MonoidAlgebra R M) := by
  intro hc
  have e := isCommutative_iff.1 hc (MonoidAlgebra.single g (1 : R)) (MonoidAlgebra.single h 1)
  rw [MonoidAlgebra.single_mul_single, MonoidAlgebra.single_mul_single, one_mul,
    MonoidAlgebra.single_left_inj one_ne_zero] at e
  exact hgh e

/-- Maschke's theorem: for every field `F` and every finite group `G` whose order is not zero in
`F`, the group algebra `F[G]` is semisimple. -/
theorem monoidAlgebra_isSemisimple (F G : Type*) [Field F] [Group G] [Fintype G]
    (h : (Fintype.card G : F) ≠ 0) : IsSemisimple (MonoidAlgebra F G) := by
  have : NeZero (Nat.card G : F) := ⟨by rwa [Nat.card_eq_fintype_card]⟩
  unfold IsSemisimple
  infer_instance

/-- The linear form `x ↦ x_1` of a group algebra, which takes the coefficient of `e_1`. -/
noncomputable def coeffOne (F G : Type*) [Field F] [Group G] : MonoidAlgebra F G →ₗ[F] F where
  toFun x := x.coeff 1
  map_add' x y := by rw [MonoidAlgebra.coeff_add, Finsupp.add_apply]
  map_smul' c x := by rw [MonoidAlgebra.coeff_smul, Finsupp.smul_apply, RingHom.id_apply]

/-- For every field `F` and every finite group `G`, the group algebra `F[G]` is Frobenius: for the
linear form `φ(x) := x_1` taking the coefficient of `e_1`, `φ(x e_{g⁻¹}) = x_g`, so `φ(xy) = 0` for
every `y` forces `x = 0`. -/
theorem monoidAlgebra_isFrobenius (F G : Type*) [Field F] [Group G] [Finite G] :
    IsFrobenius F (MonoidAlgebra F G) := by
  refine isFrobenius_of_left (coeffOne F G) fun a ha => ?_
  refine MonoidAlgebra.coeff_injective (Finsupp.ext fun g => ?_)
  have hg := ha (MonoidAlgebra.single g⁻¹ 1)
  simp only [coeffOne, LinearMap.coe_mk, AddHom.coe_mk, MonoidAlgebra.coeff_mul_single_apply,
    inv_inv, one_mul, mul_one] at hg
  rw [hg, MonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply]

/-- In a ring `A`, an element `N` that commutes with every element and has `N² = 0` lies in the
Jacobson radical: if `N` were outside a maximal left ideal `M`, then `1 = m + rN` with `m ∈ M`, and
`m = 1 - rN` would be a unit, since `(rN)² = r² N² = 0`. -/
theorem mem_jacobson_of_central_mul_self {A : Type*} [Ring A] {N : A} (hc : ∀ x, N * x = x * N)
    (h2 : N * N = 0) : N ∈ Ring.jacobson A := by
  rw [Ring.jacobson_eq_sInf_isMaximal, Ideal.mem_sInf]
  intro M hM
  by_contra hN
  have hlt : M < M ⊔ Ideal.span {N} := lt_of_le_of_ne le_sup_left fun h =>
    hN (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self N))
  have hsup : M ⊔ Ideal.span {N} = ⊤ := hM.1.2 _ hlt
  obtain ⟨m, hm, y, hy, hmy⟩ := Submodule.mem_sup.1 ((Ideal.eq_top_iff_one _).1 hsup)
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton'.1 hy
  have hnil : IsNilpotent (r * N) := ⟨2, by
    rw [pow_two, mul_assoc, ← mul_assoc N, hc r, mul_assoc, h2, mul_zero, mul_zero]⟩
  have hm' : m = 1 - r * N := by rw [← hmy, add_sub_cancel_right]
  exact hM.ne_top (Ideal.eq_top_of_isUnit_mem M hm (hm' ▸ hnil.isUnit_one_sub))

/-- In a semisimple ring, an element that commutes with every element and has square `0` is `0`,
since the Jacobson radical of a semisimple ring is `0`. -/
theorem eq_zero_of_central_mul_self {A : Type*} [Ring A] [IsSemisimpleRing A] {N : A}
    (hc : ∀ x, N * x = x * N) (h2 : N * N = 0) : N = 0 := by
  have := mem_jacobson_of_central_mul_self hc h2
  rw [IsSemisimpleRing.jacobson_eq_bot] at this
  exact this

section GroupSum

variable (F G : Type*) [Field F] [Group G] [Fintype G]

/-- The sum `N := ∑_g e_g` of the basis elements of a group algebra. -/
noncomputable def groupSum : MonoidAlgebra F G := ∑ g : G, MonoidAlgebra.single g 1

/-- `N r e_h = r N`, since right multiplication by `h` permutes `G`. -/
theorem groupSum_mul_single (h : G) (r : F) :
    groupSum F G * MonoidAlgebra.single h r = r • groupSum F G := by
  rw [groupSum, Finset.sum_mul, Finset.smul_sum]
  simp only [MonoidAlgebra.single_mul_single, one_mul, MonoidAlgebra.smul_single', mul_one]
  exact Fintype.sum_equiv (Equiv.mulRight h) _ _ fun g => rfl

/-- `r e_h N = r N`, since left multiplication by `h` permutes `G`. -/
theorem single_mul_groupSum (h : G) (r : F) :
    MonoidAlgebra.single h r * groupSum F G = r • groupSum F G := by
  rw [groupSum, Finset.mul_sum, Finset.smul_sum]
  simp only [MonoidAlgebra.single_mul_single, mul_one, MonoidAlgebra.smul_single']
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => rfl

/-- The element `N = ∑_g e_g` is central: `Nx = xN` for every `x ∈ F[G]`. -/
theorem groupSum_comm (x : MonoidAlgebra F G) : groupSum F G * x = x * groupSum F G := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => rw [mul_zero, zero_mul]
  | add x y hx hy => rw [mul_add, add_mul, hx, hy]
  | single h r => rw [groupSum_mul_single, single_mul_groupSum]

/-- `N² = |G| N` for `N = ∑_g e_g`. -/
theorem groupSum_mul_self :
    groupSum F G * groupSum F G = (Fintype.card G : F) • groupSum F G := by
  conv_lhs => arg 2; rw [groupSum]
  rw [Finset.mul_sum]
  simp only [groupSum_mul_single, one_smul, Finset.sum_const, Finset.card_univ]
  rw [Nat.cast_smul_eq_nsmul]

/-- `N = ∑_g e_g` is not `0`, since its coefficient of `e_1` is `1`. -/
theorem groupSum_ne_zero : groupSum F G ≠ 0 := by
  intro h
  have := congrArg (fun x : MonoidAlgebra F G => x.coeff 1) h
  simp [groupSum, MonoidAlgebra.coeff_sum, MonoidAlgebra.coeff_single] at this

/-- For every field `F` and every finite group `G` whose order is zero in `F`, the group algebra
`F[G]` is not semisimple: `N = ∑_g e_g` is a nonzero central element with `N² = |G| N = 0`. -/
theorem monoidAlgebra_not_isSemisimple (h : (Fintype.card G : F) = 0) :
    ¬IsSemisimple (MonoidAlgebra F G) := by
  intro hs
  unfold IsSemisimple at hs
  exact groupSum_ne_zero F G (eq_zero_of_central_mul_self (groupSum_comm F G)
    (by rw [groupSum_mul_self, h, zero_smul]))

end GroupSum

/-- For every field `F` whose characteristic is `0` or greater than `n`, the characteristic of `F`
does not divide `n!`. -/
theorem not_ringChar_dvd_factorial (F : Type*) [Field F] {n : ℕ}
    (h : ringChar F = 0 ∨ n < ringChar F) : ¬ringChar F ∣ n.factorial := by
  rcases h with h | h
  · rw [h, zero_dvd_iff]
    exact Nat.factorial_ne_zero n
  · rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | hp
    · rw [Nat.Prime.dvd_factorial hp]
      omega
    · omega

/-- For every field `F` and every natural number `n`, `n` is not zero in `F` exactly when the
characteristic of `F` does not divide `n`. -/
theorem natCast_ne_zero_iff (F : Type*) [Field F] (n : ℕ) :
    (n : F) ≠ 0 ↔ ¬ringChar F ∣ n := by
  rw [Ne, CharP.cast_eq_zero_iff F (ringChar F)]

end Catalogue.GroupAndRepresentationAlgebras
