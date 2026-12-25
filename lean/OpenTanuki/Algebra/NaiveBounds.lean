import OpenTanuki.Bilinear.NaiveBounds
import OpenTanuki.Algebra.Division

/-! Elementary bounds on the rank of the multiplication of an algebra `A`, associative or not,
that is free of finite rank `n` over its coefficient ring.

The upper bounds count products. Multiplication has rank at most `n²`, and at most the number of
pairs of basis vectors whose product is not zero. The lower bounds come from the flattenings of
multiplication. A left or right unit makes every element a product, so a unital algebra has rank
at least `n`, with or without associativity. The elements `x` with `x y = 0` for every `y` form
the kernel of the first flattening, so multiplication has rank at least `n` minus the dimension
of this left annihilator, and the products of pairs of elements span a subspace whose dimension
is a lower bound as well. For an associative algebra, the commutator `(x, y) ↦ xy - yx` has
rank at least `n` minus the dimension of the center. An algebra in which left multiplication by
every nonzero element is injective, such as a division algebra, has rank at least `2 n - 1`. -/

namespace OpenTanuki

open Module

section Ring

variable {R : Type*} [CommRing R] [StrongRankCondition R]
variable {A : Type*} [NonUnitalNonAssocRing A] [Module R A] [SMulCommClass R A A]
  [IsScalarTower R A A] [Module.Free R A] [Module.Finite R A]

/-- An algebra of rank `n` over a commutative ring, associative or not, has multiplication rank
at most `n²`: one product for each pair of basis vectors. -/
theorem algebraRank_le_finrank_mul_finrank : algebraRank R A ≤ finrank R A * finrank R A :=
  bilinearRank_le_finrank_mul_finrank _

/-- Let `b` be a finite basis of an algebra `A` and `S` a set of pairs of indices such that
`b i * b j = 0` for every pair `(i, j)` outside `S`. Then the multiplication rank of `A` is at
most the size of `S`. -/
theorem algebraRank_le_card_support {ι : Type*} [Fintype ι] (b : Basis ι R A)
    (S : Finset (ι × ι)) (hS : ∀ i j, (i, j) ∉ S → b i * b j = 0) :
    algebraRank R A ≤ S.card :=
  bilinearRank_le_card_support b b S fun i j h => by
    rw [LinearMap.mul_apply']
    exact hS i j h

end Ring

section Field

variable {F : Type*} [Field F]
variable {A : Type*} [NonUnitalNonAssocRing A] [Module F A] [SMulCommClass F A A]
  [IsScalarTower F A A] [Module.Finite F A]

/-- An algebra of dimension `n` with an element `e` such that `e * x = x` for every `x` has
multiplication rank at least `n`. No associativity is assumed. -/
theorem finrank_le_algebraRank_of_left_unit (e : A) (he : ∀ x, e * x = x) :
    finrank F A ≤ algebraRank F A :=
  finrank_le_bilinearRank_of_left_unit (LinearMap.mul F A) e fun y => by
    rw [LinearMap.mul_apply']
    exact he y

/-- An algebra of dimension `n` with an element `e` such that `x * e = x` for every `x` has
multiplication rank at least `n`. No associativity is assumed. -/
theorem finrank_le_algebraRank_of_right_unit (e : A) (he : ∀ x, x * e = x) :
    finrank F A ≤ algebraRank F A :=
  finrank_le_bilinearRank_of_right_unit (LinearMap.mul F A) e fun x => by
    rw [LinearMap.mul_apply']
    exact he x

/-- An algebra of dimension `n` that is unital in the sense of Mathlib's `IsUnital`, that is,
with some element `e` such that `e * x = x` and `x * e = x` for every `x`, has multiplication rank
at least `n`. No associativity is assumed. -/
theorem finrank_le_algebraRank_of_isUnital (h : IsUnital A) : finrank F A ≤ algebraRank F A := by
  obtain ⟨e, he⟩ := @IsUnital.isUnital A _ h
  exact finrank_le_algebraRank_of_left_unit e fun x => (he x).1

/-- Let `A` be an algebra of dimension `n` in which left multiplication `x ↦ a * x` by every
nonzero `a` is injective, as in a division algebra, associative or not. Then `A` has no zero
divisors, and its multiplication rank is at least `2 n - 1`. -/
theorem two_finrank_sub_one_le_algebraRank_of_injective
    (h : ∀ a : A, a ≠ 0 → Function.Injective fun x => a * x) :
    2 * finrank F A - 1 ≤ algebraRank F A := by
  have : NoZeroDivisors A := ⟨fun {a b} hab =>
    or_iff_not_imp_left.mpr fun ha => h a ha (hab.trans (mul_zero a).symm)⟩
  exact two_finrank_sub_one_le_algebraRank F A

/-- Let `Z` be a subspace of an algebra `A` that contains every `x` with `x * y = 0` for all
`y`, the left annihilator of `A`. Then the multiplication rank of `A` is at least
`dim A - dim Z`. For a Lie algebra whose product is its bracket, the left annihilator is the
center. -/
theorem finrank_sub_finrank_le_algebraRank (Z : Submodule F A)
    (hZ : ∀ x, (∀ y, x * y = 0) → x ∈ Z) : finrank F A - finrank F Z ≤ algebraRank F A := by
  have hle : LinearMap.ker (LinearMap.mul F A) ≤ Z := fun x hx => hZ x fun y => by
    have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hx) y
    rwa [LinearMap.mul_apply', LinearMap.zero_apply] at h
  have h₁ : finrank F (LinearMap.ker (LinearMap.mul F A)) ≤ finrank F Z :=
    Submodule.finrank_mono hle
  have h₂ := finrank_sub_finrank_ker_le_bilinearRank (LinearMap.mul F A)
  change finrank F A - finrank F (LinearMap.ker (LinearMap.mul F A)) ≤ algebraRank F A at h₂
  omega

/-- Let `Z` be a subspace of an algebra `A` that contains every `y` with `x * y = 0` for all
`x`, the right annihilator of `A`. Then the multiplication rank of `A` is at least
`dim A - dim Z`. -/
theorem finrank_sub_finrank_le_algebraRank_of_right (Z : Submodule F A)
    (hZ : ∀ y, (∀ x, x * y = 0) → y ∈ Z) : finrank F A - finrank F Z ≤ algebraRank F A := by
  have hle : LinearMap.ker (LinearMap.mul F A).flip ≤ Z := fun y hy => hZ y fun x => by
    have h := LinearMap.congr_fun (LinearMap.mem_ker.mp hy) x
    rwa [LinearMap.flip_apply, LinearMap.mul_apply', LinearMap.zero_apply] at h
  have h₁ : finrank F (LinearMap.ker (LinearMap.mul F A).flip) ≤ finrank F Z :=
    Submodule.finrank_mono hle
  have h₂ := finrank_sub_finrank_ker_flip_le_bilinearRank (LinearMap.mul F A)
  change finrank F A - finrank F (LinearMap.ker (LinearMap.mul F A).flip) ≤ algebraRank F A
    at h₂
  omega

/-- The multiplication rank of an algebra `A` is at least the dimension of the span `A²` of all
products `x * y`. For a Lie algebra whose product is its bracket, `A²` is the derived algebra. -/
theorem finrank_span_mul_le_algebraRank :
    finrank F (Submodule.span F (Set.range fun p : A × A => p.1 * p.2)) ≤ algebraRank F A :=
  finrank_span_values_le_bilinearRank (LinearMap.mul F A)

/-- The anticommutator `(x, y) ↦ x y + y x` of an algebra of dimension `n` with a two-sided unit
`e` has rank at least `n`, over a field in which `2 ≠ 0`. No associativity is assumed. -/
theorem finrank_le_bilinearRank_mul_add_flip (e : A) (h₁ : ∀ x, e * x = x)
    (h₂ : ∀ x, x * e = x) (h2 : (2 : F) ≠ 0) :
    finrank F A ≤ bilinearRank (LinearMap.mul F A + (LinearMap.mul F A).flip) :=
  finrank_le_bilinearRank_add_flip (LinearMap.mul F A) e (fun y => by
    rw [LinearMap.mul_apply']; exact h₁ y) (fun x => by rw [LinearMap.mul_apply']; exact h₂ x) h2

end Field

section Unital

variable (F : Type*) [Field F]
variable (A : Type*) [NonAssocRing A] [Module F A] [SMulCommClass F A A] [IsScalarTower F A A]
  [Module.Finite F A]

/-- A unital algebra of dimension `n`, associative or not, has multiplication rank at least
`n`. -/
theorem finrank_le_algebraRank : finrank F A ≤ algebraRank F A :=
  finrank_le_algebraRank_of_left_unit (1 : A) one_mul

end Unital

section Associative

variable (F : Type*) [Field F] (A : Type*) [Ring A] [Algebra F A] [Module.Finite F A]

/-- The commutator `(x, y) ↦ x y - y x` of an associative algebra `A` of dimension `n` has rank
at least `n - dim Z(A)`, where `Z(A)` is the center of `A`. -/
theorem finrank_sub_finrank_center_le_bilinearRank_commutator :
    finrank F A - finrank F (Subalgebra.center F A) ≤
      bilinearRank (LinearMap.mul F A - (LinearMap.mul F A).flip) := by
  have h := finrank_sub_finrank_le_bilinearRank_sub_flip (LinearMap.mul F A)
    (Subalgebra.toSubmodule (Subalgebra.center F A)) fun x hx => by
      rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff]
      intro y
      have hy := hx y
      rw [LinearMap.mul_apply', LinearMap.mul_apply'] at hy
      exact hy.symm
  rwa [Subalgebra.finrank_toSubmodule] at h

end Associative

end OpenTanuki
