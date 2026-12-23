import Catalogue.Support.Hypercomplex
import Mathlib.LinearAlgebra.CrossProduct

/-! The hyperbolic quaternions and their maps: O000313 (Hyperbolic quaternions), M001065 (Hyperbolic
quaternion multiplication), M001066 (Hyperbolic quaternion squaring), M001067 (Hyperbolic quaternion
conjugation), M001068 (Hyperbolic quaternion norm), and M001069 (Hyperbolic quaternion inverse).

An element of the hyperbolic quaternions over a commutative ring `R` is `a + u` with a scalar `a`
and a vector `u = u₁i + u₂j + u₃k`, written in the basis `1, i, j, k` as the coordinates
`(a, u₁, u₂, u₃)`. The product is the record's
`(a + u)(b + v) := (ab + u ⬝ᵥ v) + (av + bu + u ⨯₃ v)`, with the dot product `⬝ᵥ` and the cross
product `⨯₃` of the coordinates, so that `i^2 = j^2 = k^2 = 1`, `ij = k`, `jk = i`, `ki = j`, and
reversed products are negated. The algebra is given by the structure constants of this product
(`mul_eq_product`). The conjugate `x̄ := a - u` satisfies `x x̄ = x̄ x = N(x) 1` with
`N(x) := a^2 - u₁^2 - u₂^2 - u₃^2` (`mul_conjugation`, `conjugation_mul`). The algebra is not
associative over the integers, so it has no `Ring` instance. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Matrix

/-- The product of the hyperbolic quaternions on the coordinates `(a, u₁, u₂, u₃)` of `a + u`:
`(a + u)(b + v) := (ab + u ⬝ᵥ v) + (av + bu + u ⨯₃ v)`. -/
def HyperbolicQuaternions.product (R : Type*) [CommRing R] :
    (Fin 4 → R) →ₗ[R] (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  LinearMap.mk₂ R (fun p q =>
    let a := p 0; let u := ![p 1, p 2, p 3]; let b := q 0; let v := ![q 1, q 2, q 3]
    let w := a • v + b • u + u ⨯₃ v
    ![a * b + u ⬝ᵥ v, w 0, w 1, w 2])
    (fun p p' q => by
      ext k; fin_cases k <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring)
    (fun c p q => by
      ext k; fin_cases k <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring)
    (fun p q q' => by
      ext k; fin_cases k <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring)
    (fun c p q => by
      ext k; fin_cases k <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring)

/-- The structure constants of the hyperbolic quaternions in the basis `1, i, j, k`. -/
def HyperbolicQuaternions.tensor (R : Type*) [CommRing R] : Tensor 4 4 4 R :=
  Hypercomplex.tensorOfBilin (HyperbolicQuaternions.product R)

/-- The hyperbolic quaternions over a commutative ring `R`: the free `R`-module with basis
`1, i, j, k`, where `1` is the identity, `i^2 = j^2 = k^2 = 1`, `ij = k`, `jk = i`, `ki = j`, and
reversed products are negated; equivalently `(a + u)(b + v) = (ab + u ⬝ᵥ v) + (av + bu + u ⨯₃ v)`. -/
abbrev HyperbolicQuaternions (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (HyperbolicQuaternions.tensor R)

/-- The basis `1, i, j, k` of the hyperbolic quaternions. -/
noncomputable def HyperbolicQuaternions.basis (R : Type*) [CommRing R] :
    Basis (Fin 4) R (HyperbolicQuaternions R) :=
  StructAlg.basis

/-- Hyperbolic quaternion multiplication, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def hyperbolicQuaternionMultiplication (R : Type*) [CommRing R] :
    HyperbolicQuaternions R →ₗ[R] HyperbolicQuaternions R →ₗ[R] HyperbolicQuaternions R :=
  LinearMap.mul R (HyperbolicQuaternions R)

/-- Hyperbolic quaternion squaring `x ↦ xx`: the coordinates of `xx` in the basis `1, i, j, k`
as polynomials in the coordinates of `x`. -/
noncomputable def hyperbolicQuaternionSquaring (R : Type*) [CommRing R] :
    Fin 4 → MvPolynomial (Fin 4) R :=
  diagonalPolynomial (HyperbolicQuaternions.basis R) (HyperbolicQuaternions.basis R)
    (LinearMap.mul R (HyperbolicQuaternions R))

/-- Hyperbolic quaternion conjugation `a + bi + cj + dk ↦ a - bi - cj - dk`, which negates the
three imaginary coordinates. -/
def hyperbolicQuaternionConjugation (R : Type*) [CommRing R] :
    HyperbolicQuaternions R →ₗ[R] HyperbolicQuaternions R :=
  Hypercomplex.structAlgLinear
    { toFun := fun x => ![x 0, -x 1, -x 2, -x 3]
      map_add' := fun x y => by funext k; fin_cases k <;> simp [add_comm]
      map_smul' := fun c x => by funext k; fin_cases k <;> simp }

/-- The hyperbolic quaternion norm `N(x) := x x̄ = a^2 - b^2 - c^2 - d^2` of
`x = a + bi + cj + dk`, as a polynomial in its coordinates. -/
noncomputable def hyperbolicQuaternionNorm (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin 4) R :=
  fun _ => X 0 ^ 2 - X 1 ^ 2 - X 2 ^ 2 - X 3 ^ 2

/-- The hyperbolic quaternion inverse `x⁻¹ := N(x)⁻¹ x̄` with `N(x) = a^2 - b^2 - c^2 - d^2`, as
rational functions of the coordinates `a, b, c, d` of `x` over a field `F`. -/
noncomputable def hyperbolicQuaternionInverse (F : Type*) [Field F] :
    Fin 4 → StraightLine.Division.RatFun 4 F :=
  let x := StraightLine.Division.vars 4 F
  let N := x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2
  ![x 0 / N, -x 1 / N, -x 2 / N, -x 3 / N]

namespace HyperbolicQuaternions

variable {R : Type*} [CommRing R]

/-- The product of the hyperbolic quaternions is the record's product. -/
theorem mul_eq_product (x y : HyperbolicQuaternions R) : x * y = product R x y :=
  Hypercomplex.mul_eq_bilin _ x y

/-- The identity `1`. -/
def identity (R : Type*) [CommRing R] : HyperbolicQuaternions R :=
  ![1, 0, 0, 0]

private theorem product_conj (x : Fin 4 → R) :
    product R x ![x 0, -x 1, -x 2, -x 3] =
      (x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) • ![1, 0, 0, 0] := by
  funext k
  fin_cases k <;> simp [product, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private theorem conj_product (x : Fin 4 → R) :
    product R ![x 0, -x 1, -x 2, -x 3] x =
      (x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) • ![1, 0, 0, 0] := by
  funext k
  fin_cases k <;> simp [product, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- The product of an element with its conjugate is its norm: `x x̄ = N(x) 1`. -/
theorem mul_conjugation (x : HyperbolicQuaternions R) :
    x * hyperbolicQuaternionConjugation R x =
      (x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) • identity R :=
  (mul_eq_product _ _).trans (product_conj x)

/-- The product of the conjugate of an element with the element is its norm: `x̄ x = N(x) 1`. -/
theorem conjugation_mul (x : HyperbolicQuaternions R) :
    hyperbolicQuaternionConjugation R x * x =
      (x 0 ^ 2 - x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2) • identity R :=
  (mul_eq_product _ _).trans (conj_product x)

end HyperbolicQuaternions

end Catalogue
