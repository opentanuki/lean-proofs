import Catalogue.Support.Hypercomplex

/-! The trionions and their maps: O000014 (Trionions), M000028 (Trionion multiplication), M000029
(Trionion squaring), M000030 (Trionion commutator), M000031 (Trionion associator), M000032 (Trionion
conjugation), M000033 (Trionion norm), and M000034 (Trionion inverse).

An element of the trionions over a commutative ring `R` is `a + bU + cV`, written in the basis
`1, U, V` as the coordinates `(a, b, c)`, and the product is the record's
`(a + bU + cV)(d + eU + fV) := (ad - 6be - 2cf) + (ae + bd - 2bf + 2ce)U + (af + cd)V`, so that
`U^2 = -6`, `V^2 = -2`, `UV = -2U`, and `VU = 2U`. The algebra is given by the structure constants
of this product (`mul_eq_product`). The conjugate `x̄ := 2a - x` satisfies `x x̄ = x̄ x = N(x) 1`
with `N(x) := a^2 + 6b^2 + 2c^2` (`mul_conjugation`, `conjugation_mul`). The algebra is not
associative over the integers, so it has no `Ring` instance. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The product of the trionions on the coordinates `(a, b, c)` of `a + bU + cV`:
`(a + bU + cV)(d + eU + fV) := (ad - 6be - 2cf) + (ae + bd - 2bf + 2ce)U + (af + cd)V`. -/
def Trionions.product (R : Type*) [CommRing R] :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  LinearMap.mk₂ R (fun p q =>
    let a := p 0; let b := p 1; let c := p 2; let d := q 0; let e := q 1; let f := q 2
    ![a * d - 6 * b * e - 2 * c * f, a * e + b * d - 2 * b * f + 2 * c * e, a * f + c * d])
    (fun p p' q => by ext k; fin_cases k <;> simp <;> ring)
    (fun c p q => by ext k; fin_cases k <;> simp <;> ring)
    (fun p q q' => by ext k; fin_cases k <;> simp <;> ring)
    (fun c p q => by ext k; fin_cases k <;> simp <;> ring)

/-- The structure constants of the trionions in the basis `1, U, V`. -/
def Trionions.tensor (R : Type*) [CommRing R] : Tensor 3 3 3 R :=
  Hypercomplex.tensorOfBilin (Trionions.product R)

/-- The trionions over a commutative ring `R`: the free `R`-module with basis `1, U, V`, where `1`
is the identity, `U^2 := -6`, `V^2 := -2`, `UV := -2U`, and `VU := 2U`. -/
abbrev Trionions (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (Trionions.tensor R)

/-- The basis `1, U, V` of the trionions. -/
noncomputable def Trionions.basis (R : Type*) [CommRing R] : Basis (Fin 3) R (Trionions R) :=
  StructAlg.basis

/-- Trionion multiplication, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def trionionMultiplication (R : Type*) [CommRing R] :
    Trionions R →ₗ[R] Trionions R →ₗ[R] Trionions R :=
  LinearMap.mul R (Trionions R)

/-- Trionion squaring `x ↦ xx`: the coordinates of `xx` in the basis `1, U, V` as polynomials in
the coordinates of `x`. -/
noncomputable def trionionSquaring (R : Type*) [CommRing R] : Fin 3 → MvPolynomial (Fin 3) R :=
  diagonalPolynomial (Trionions.basis R) (Trionions.basis R) (LinearMap.mul R (Trionions R))

/-- The trionion commutator, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def trionionCommutator (R : Type*) [CommRing R] :
    Trionions R →ₗ[R] Trionions R →ₗ[R] Trionions R :=
  LinearMap.mul R (Trionions R) - (LinearMap.mul R (Trionions R)).flip

/-- The trionion associator, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def trionionAssociator (R : Type*) [CommRing R] :
    Trionions R →ₗ[R] Trionions R →ₗ[R] Trionions R →ₗ[R] Trionions R :=
  Hypercomplex.associatorMap R (Trionions R)

/-- Trionion conjugation `x ↦ x̄ := 2a - x` for `x = a + bU + cV`, which is `a - bU - cV`. -/
def trionionConjugation (R : Type*) [CommRing R] : Trionions R →ₗ[R] Trionions R :=
  Hypercomplex.structAlgLinear
    { toFun := fun x => Pi.single 0 (2 * x 0) - x
      map_add' := fun x y => by funext k; fin_cases k <;> simp <;> ring
      map_smul' := fun c x => by funext k; fin_cases k <;> simp; ring }

/-- The trionion norm `N(x) := x x̄ = a^2 + 6b^2 + 2c^2` of `x = a + bU + cV`, as a polynomial in
its coordinates. -/
noncomputable def trionionNorm (R : Type*) [CommRing R] : Fin 1 → MvPolynomial (Fin 3) R :=
  fun _ => X 0 ^ 2 + 6 * X 1 ^ 2 + 2 * X 2 ^ 2

/-- The trionion inverse `x⁻¹ := N(x)⁻¹ x̄` with `x̄ = 2a - x` and `N(x) = a^2 + 6b^2 + 2c^2`, as
rational functions of the coordinates of `x` over a field `F`. -/
noncomputable def trionionInverse (F : Type*) [Field F] :
    Fin 3 → StraightLine.Division.RatFun 3 F :=
  let x := StraightLine.Division.vars 3 F
  let N := x 0 ^ 2 + 6 * x 1 ^ 2 + 2 * x 2 ^ 2
  fun k => ((Pi.single 0 (2 * x 0) : Fin 3 → StraightLine.Division.RatFun 3 F) - x) k / N

namespace Trionions

variable {R : Type*} [CommRing R]

/-- The product of the trionions is the record's product. -/
theorem mul_eq_product (x y : Trionions R) : x * y = product R x y :=
  Hypercomplex.mul_eq_bilin _ x y

/-- The identity `1`. -/
def identity (R : Type*) [CommRing R] : Trionions R :=
  ![1, 0, 0]

private theorem product_conj (x : Fin 3 → R) :
    product R x (Pi.single 0 (2 * x 0) - x) =
      (x 0 ^ 2 + 6 * x 1 ^ 2 + 2 * x 2 ^ 2) • ![1, 0, 0] := by
  funext k
  fin_cases k <;> simp [product] <;> ring

private theorem conj_product (x : Fin 3 → R) :
    product R (Pi.single 0 (2 * x 0) - x) x =
      (x 0 ^ 2 + 6 * x 1 ^ 2 + 2 * x 2 ^ 2) • ![1, 0, 0] := by
  funext k
  fin_cases k <;> simp [product] <;> ring

/-- The product of an element with its conjugate is its norm: `x x̄ = N(x) 1`. -/
theorem mul_conjugation (x : Trionions R) :
    x * trionionConjugation R x = (x 0 ^ 2 + 6 * x 1 ^ 2 + 2 * x 2 ^ 2) • identity R :=
  (mul_eq_product _ _).trans (product_conj x)

/-- The product of the conjugate of an element with the element is its norm: `x̄ x = N(x) 1`. -/
theorem conjugation_mul (x : Trionions R) :
    trionionConjugation R x * x = (x 0 ^ 2 + 6 * x 1 ^ 2 + 2 * x 2 ^ 2) • identity R :=
  (mul_eq_product _ _).trans (conj_product x)

end Trionions

end Catalogue
