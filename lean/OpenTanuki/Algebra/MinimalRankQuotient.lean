import OpenTanuki.Algebra.QuadraticAlderStrassen
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic

/-! Lower bounds `2 dim A` pass from quotients by nilpotent ideals to the whole algebra.

Passing to the quotient by a nilpotent two-sided ideal `I` removes at least `2 dim I` from the
multiplication rank, from the number of products of a quadratic algorithm and from the number of
products of a straight-line program. Since `dim A = dim (A ⧸ I) + dim I`, the excess of each count
over twice the dimension can only drop in the quotient. In particular, if `A ⧸ I` needs at least
`2 dim (A ⧸ I)` products, then `A` needs at least `2 dim A`.

In a finite-dimensional commutative local algebra every proper ideal is nilpotent, so the bound
moves to `A` from every nonzero algebra onto which `A` maps surjectively. -/

namespace OpenTanuki

open Module StraightLine

section Transfer

variable (F : Type*) [Field F]

/-- Isomorphic algebras need the same number of products in quadratic algorithms. -/
theorem quadraticComplexity_mul_le_of_algEquiv {A A' : Type*} [Ring A] [Algebra F A]
    [Module.Finite F A] [Ring A'] [Algebra F A'] [Module.Finite F A'] (e : A ≃ₐ[F] A') :
    quadraticComplexity (bilinearPolynomials (LinearMap.mul F A')) ≤
      quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) :=
  quadraticComplexity_bilinearPolynomials_le_of_quadraticAlgorithmWithin _
    ((quadraticAlgorithmWithin_of_bilinearPolynomials (LinearMap.mul F A)
      (Nat.sInf_mem (exists_quadraticWithin_bilinearPolynomials (LinearMap.mul F A)))).congr_mul e)

/-- Isomorphic algebras need the same number of products in quadratic algorithms. -/
theorem quadraticComplexity_mul_congr {A A' : Type*} [Ring A] [Algebra F A]
    [Module.Finite F A] [Ring A'] [Algebra F A'] [Module.Finite F A'] (e : A ≃ₐ[F] A') :
    quadraticComplexity (bilinearPolynomials (LinearMap.mul F A')) =
      quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) :=
  le_antisymm (quadraticComplexity_mul_le_of_algEquiv F e)
    (quadraticComplexity_mul_le_of_algEquiv F e.symm)

/-- Isomorphic algebras need the same number of products in straight-line programs. -/
theorem multiplicativeComplexity_mul_congr {A A' : Type*} [Ring A] [Algebra F A]
    [Module.Finite F A] [Ring A'] [Algebra F A'] [Module.Finite F A'] (e : A ≃ₐ[F] A') :
    multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A')) =
      multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  rw [multiplicativeComplexity_bilinearPolynomials_eq_quadraticComplexity,
    multiplicativeComplexity_bilinearPolynomials_eq_quadraticComplexity]
  exact quadraticComplexity_mul_congr F e

end Transfer

section Quotient

variable (F : Type*) [Field F] {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]

private theorem finrank_quotient_add_finrank_ideal (I : Ideal A) [I.IsTwoSided] :
    finrank F (A ⧸ I) + finrank F (I.restrictScalars F) = finrank F A :=
  (I.restrictScalars F).finrank_quotient_add_finrank

/-- The rank of `A` exceeds `2 dim A` by at least as much as the rank of a quotient by a
nilpotent two-sided ideal exceeds twice the dimension of the quotient. -/
theorem algebraRank_quotient_add_two_finrank_le_add (I : Ideal A) [I.IsTwoSided]
    (hI : IsNilpotent I) :
    algebraRank F (A ⧸ I) + 2 * finrank F A ≤ algebraRank F A + 2 * finrank F (A ⧸ I) := by
  have h := algebraRank_quotient_add_two_finrank_le F I hI
  have hd := finrank_quotient_add_finrank_ideal F I
  omega

/-- The number of products of a quadratic algorithm for `A` exceeds `2 dim A` by at least as
much as for a quotient by a nilpotent two-sided ideal. -/
theorem quadraticComplexity_quotient_add_two_finrank_le_add (I : Ideal A) [I.IsTwoSided]
    (hI : IsNilpotent I) :
    quadraticComplexity (bilinearPolynomials (LinearMap.mul F (A ⧸ I))) + 2 * finrank F A ≤
      quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) + 2 * finrank F (A ⧸ I) := by
  have h := quadraticComplexity_quotient_add_two_finrank_le F A I hI
  have hd := finrank_quotient_add_finrank_ideal F I
  omega

/-- The number of products of a straight-line program for `A` exceeds `2 dim A` by at least as
much as for a quotient by a nilpotent two-sided ideal. -/
theorem multiplicativeComplexity_quotient_add_two_finrank_le_add (I : Ideal A) [I.IsTwoSided]
    (hI : IsNilpotent I) :
    multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F (A ⧸ I))) +
        2 * finrank F A ≤
      multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) +
        2 * finrank F (A ⧸ I) := by
  have h := multiplicativeComplexity_quotient_add_two_finrank_le F A I hI
  have hd := finrank_quotient_add_finrank_ideal F I
  omega

/-- If a quotient by a nilpotent two-sided ideal has rank at least twice its dimension, so does
the algebra. -/
theorem two_mul_finrank_le_algebraRank_of_quotient (I : Ideal A) [I.IsTwoSided]
    (hI : IsNilpotent I) (h : 2 * finrank F (A ⧸ I) ≤ algebraRank F (A ⧸ I)) :
    2 * finrank F A ≤ algebraRank F A := by
  have := algebraRank_quotient_add_two_finrank_le_add F I hI
  omega

/-- If a quotient by a nilpotent two-sided ideal needs at least twice its dimension in products
of quadratic algorithms, so does the algebra. -/
theorem two_mul_finrank_le_quadraticComplexity_of_quotient (I : Ideal A) [I.IsTwoSided]
    (hI : IsNilpotent I)
    (h : 2 * finrank F (A ⧸ I) ≤
      quadraticComplexity (bilinearPolynomials (LinearMap.mul F (A ⧸ I)))) :
    2 * finrank F A ≤ quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  have := quadraticComplexity_quotient_add_two_finrank_le_add F I hI
  omega

/-- If a quotient by a nilpotent two-sided ideal needs at least twice its dimension in products
of straight-line programs, so does the algebra. -/
theorem two_mul_finrank_le_multiplicativeComplexity_of_quotient (I : Ideal A) [I.IsTwoSided]
    (hI : IsNilpotent I)
    (h : 2 * finrank F (A ⧸ I) ≤
      multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F (A ⧸ I)))) :
    2 * finrank F A ≤ multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  have := multiplicativeComplexity_quotient_add_two_finrank_le_add F I hI
  omega

variable {B : Type*} [Ring B] [Algebra F B] [Module.Finite F B]

/-- The bound `2 dim` moves from an algebra isomorphic to a quotient by a nilpotent two-sided
ideal to the whole algebra. -/
theorem two_mul_finrank_le_algebraRank_of_quotient_algEquiv (I : Ideal A) [I.IsTwoSided]
    (hI : IsNilpotent I) (e : (A ⧸ I) ≃ₐ[F] B) (h : 2 * finrank F B ≤ algebraRank F B) :
    2 * finrank F A ≤ algebraRank F A := by
  apply two_mul_finrank_le_algebraRank_of_quotient F I hI
  rw [e.toLinearEquiv.finrank_eq, ← algebraRank_congr e.toLinearEquiv (map_mul e)]
  exact h

/-- The bound `2 dim` for quadratic algorithms moves from an algebra isomorphic to a quotient by
a nilpotent two-sided ideal to the whole algebra. -/
theorem two_mul_finrank_le_quadraticComplexity_of_quotient_algEquiv (I : Ideal A)
    [I.IsTwoSided] (hI : IsNilpotent I) (e : (A ⧸ I) ≃ₐ[F] B)
    (h : 2 * finrank F B ≤ quadraticComplexity (bilinearPolynomials (LinearMap.mul F B))) :
    2 * finrank F A ≤ quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  apply two_mul_finrank_le_quadraticComplexity_of_quotient F I hI
  have hf := e.toLinearEquiv.finrank_eq
  have hq := quadraticComplexity_mul_congr F e
  omega

/-- The bound `2 dim` for straight-line programs moves from an algebra isomorphic to a quotient
by a nilpotent two-sided ideal to the whole algebra. -/
theorem two_mul_finrank_le_multiplicativeComplexity_of_quotient_algEquiv (I : Ideal A)
    [I.IsTwoSided] (hI : IsNilpotent I) (e : (A ⧸ I) ≃ₐ[F] B)
    (h : 2 * finrank F B ≤ multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F B))) :
    2 * finrank F A ≤ multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  apply two_mul_finrank_le_multiplicativeComplexity_of_quotient F I hI
  have hf := e.toLinearEquiv.finrank_eq
  have hq := multiplicativeComplexity_mul_congr F e
  omega

end Quotient

section Local

variable (F : Type*) [Field F] {A : Type*} [CommRing A] [Algebra F A] [Module.Finite F A]
  [IsLocalRing A]

include F in
/-- In a finite-dimensional commutative local algebra every proper ideal is nilpotent. -/
theorem isNilpotent_of_ne_top_of_isLocalRing {I : Ideal A} (hI : I ≠ ⊤) : IsNilpotent I := by
  have : IsArtinianRing A := isArtinian_of_tower F (inferInstance : IsArtinian F A)
  obtain ⟨k, hk⟩ := IsArtinianRing.isNilpotent_jacobson_bot (R := A)
  rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top] at hk
  refine ⟨k, le_bot_iff.mp ?_⟩
  have hle := Ideal.pow_right_mono (IsLocalRing.le_maximalIdeal hI) k
  rw [hk] at hle
  exact hle

variable {B : Type*} [Ring B] [Algebra F B] [Module.Finite F B] [Nontrivial B]

/-- A finite-dimensional commutative local algebra that maps onto a nonzero algebra `B` of rank
at least `2 dim B` has rank at least twice its dimension. -/
theorem two_mul_finrank_le_algebraRank_of_surjective (φ : A →ₐ[F] B)
    (hφ : Function.Surjective φ) (h : 2 * finrank F B ≤ algebraRank F B) :
    2 * finrank F A ≤ algebraRank F A :=
  two_mul_finrank_le_algebraRank_of_quotient_algEquiv F (RingHom.ker φ)
    (isNilpotent_of_ne_top_of_isLocalRing F (RingHom.ker_ne_top φ))
    (Ideal.quotientKerAlgEquivOfSurjective hφ) h

/-- A finite-dimensional commutative local algebra that maps onto a nonzero algebra `B` needing
at least `2 dim B` products in quadratic algorithms needs at least twice its dimension. -/
theorem two_mul_finrank_le_quadraticComplexity_of_surjective (φ : A →ₐ[F] B)
    (hφ : Function.Surjective φ)
    (h : 2 * finrank F B ≤ quadraticComplexity (bilinearPolynomials (LinearMap.mul F B))) :
    2 * finrank F A ≤ quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) :=
  two_mul_finrank_le_quadraticComplexity_of_quotient_algEquiv F (RingHom.ker φ)
    (isNilpotent_of_ne_top_of_isLocalRing F (RingHom.ker_ne_top φ))
    (Ideal.quotientKerAlgEquivOfSurjective hφ) h

/-- A finite-dimensional commutative local algebra that maps onto a nonzero algebra `B` needing
at least `2 dim B` products in straight-line programs needs at least twice its dimension. -/
theorem two_mul_finrank_le_multiplicativeComplexity_of_surjective (φ : A →ₐ[F] B)
    (hφ : Function.Surjective φ)
    (h : 2 * finrank F B ≤ multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F B))) :
    2 * finrank F A ≤ multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) :=
  two_mul_finrank_le_multiplicativeComplexity_of_quotient_algEquiv F (RingHom.ker φ)
    (isNilpotent_of_ne_top_of_isLocalRing F (RingHom.ker_ne_top φ))
    (Ideal.quotientKerAlgEquivOfSurjective hφ) h

end Local

end OpenTanuki
