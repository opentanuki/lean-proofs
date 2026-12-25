import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Basic

/-! The multiplication of a quotient `R[x]/(g)` of a polynomial ring by a monic polynomial `g` of
degree two, over a commutative ring `R`, has rank at most three.

Let `u` be the class of `x`, so that `1, u` is a basis of `R[x]/(g)`. Two elements
`a = a₀ + a₁ u` and `b = b₀ + b₁ u` have the product `a₀ b₀ + (a₀ b₁ + a₁ b₀) u + a₁ b₁ u²`, and
Karatsuba's identity `a₀ b₁ + a₁ b₀ = (a₀ + a₁)(b₀ + b₁) - a₀ b₀ - a₁ b₁` writes it with three
products of coordinates:
`ab = a₀ b₀ (1 - u) + a₁ b₁ (u² - u) + (a₀ + a₁)(b₀ + b₁) u`.
The identity holds in every commutative algebra with basis `1, u`, whatever `u²` is, so it covers
the complex numbers, the dual numbers, and the quadratic extensions of finite fields alike. -/

namespace OpenTanuki.Phase1

open Module Catalogue Polynomial

variable {R : Type*} [CommRing R] [StrongRankCondition R]

/-- Over a commutative ring `R` with the strong rank condition, multiplication in `R[x]/(g)` for a
monic polynomial `g` of degree two, given by `g.degree ≤ 2` and `g.coeff 2 = 1`, has rank at most
`3`, by Karatsuba's identity in the basis `1, u` with `u` the class of `x`. -/
theorem algebraRank_adjoinRoot_le_three (g : R[X]) (hdeg : g.degree ≤ 2) (hcoeff : g.coeff 2 = 1) :
    haveI := Module.Free.of_basis (monicQuotientBasis g 2 hdeg hcoeff)
    haveI := Module.Finite.of_basis (monicQuotientBasis g 2 hdeg hcoeff)
    algebraRank R (AdjoinRoot g) ≤ 3 := by
  let b := monicQuotientBasis g 2 hdeg hcoeff
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  let u := AdjoinRoot.root g
  have hb0 : b 0 = 1 := by
    rw [monicQuotientBasis_apply, Fin.val_zero, pow_zero]
  have hb1 : b 1 = u := by
    rw [monicQuotientBasis_apply, Fin.val_one, pow_one]
  have hsum (x : AdjoinRoot g) : x = b.repr x 0 • (1 : AdjoinRoot g) + b.repr x 1 • u := by
    conv_lhs => rw [← b.sum_repr x]
    rw [Fin.sum_univ_two, hb0, hb1]
  let a : Fin 3 → AdjoinRoot g →ₗ[R] R := ![b.coord 0, b.coord 1, b.coord 0 + b.coord 1]
  let c : Fin 3 → AdjoinRoot g := ![1 - u, u * u - u, u]
  have ha0 : a 0 = b.coord 0 := rfl
  have ha1 : a 1 = b.coord 1 := rfl
  have ha2 : a 2 = b.coord 0 + b.coord 1 := rfl
  have hc0 : c 0 = 1 - u := rfl
  have hc1 : c 1 = u * u - u := rfl
  have hc2 : c 2 = u := rfl
  have h := bilinearRank_le_card_of_eq_sum Finset.univ a a c (f := LinearMap.mul R (AdjoinRoot g))
    fun x y => by
      rw [Fin.sum_univ_three, LinearMap.mul_apply', ha0, ha1, ha2, hc0, hc1, hc2]
      simp only [LinearMap.add_apply, Basis.coord_apply]
      conv_lhs => rw [hsum x, hsum y]
      simp only [Algebra.smul_def, map_mul, map_add, mul_one]
      ring
  rw [Finset.card_univ, Fintype.card_fin] at h
  exact h

end OpenTanuki.Phase1
