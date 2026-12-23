import Catalogue.Support.Hypercomplex
import Mathlib.LinearAlgebra.CrossProduct

/-! The split octonions and their maps: O000303 (Split octonions), M001014 (Split octonion
multiplication), M001600 (Split octonion squaring), M001601 (Split octonion conjugation), and
M001602 (Split octonion norm).

An element of the split octonions over a commutative ring `R` is a vector matrix
`(a, u; v, b)` with scalars `a, b` and vectors `u, v ∈ R^3`, written in the basis
`e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2` as the coordinates `(a, u₁, u₂, u₃, v₁, v₂, v₃, b)`. The
product is Zorn's product
`(a, u; v, b)(c, x; y, d) := (ac + u ⬝ᵥ y, ax + du - v ⨯₃ y; cv + by + u ⨯₃ x, v ⬝ᵥ x + bd)` of the
record, with the dot product `⬝ᵥ` and the cross product `⨯₃` of `R^3`; the algebra is given by
the structure constants of this product (`mul_eq_zornProduct`). The identity is `e_1 + e_2`
(`identity_mul`, `mul_identity`), and `x x̄ = x̄ x = N(x) (e_1 + e_2)` (`mul_conjugation`,
`conjugation_mul`). The algebra is not associative over the integers, so it has
no `Ring` instance. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Matrix

/-- Zorn's product of vector matrices,
`(a, u; v, b)(c, x; y, d) := (ac + u ⬝ᵥ y, ax + du - v ⨯₃ y; cv + by + u ⨯₃ x, v ⬝ᵥ x + bd)`, on
the coordinates `(a, u₁, u₂, u₃, v₁, v₂, v₃, b)`. -/
def SplitOctonions.zornProduct (R : Type*) [CommRing R] :
    (Fin 8 → R) →ₗ[R] (Fin 8 → R) →ₗ[R] (Fin 8 → R) :=
  LinearMap.mk₂ R (fun p q =>
    let a := p 0; let u := ![p 1, p 2, p 3]; let v := ![p 4, p 5, p 6]; let b := p 7
    let c := q 0; let x := ![q 1, q 2, q 3]; let y := ![q 4, q 5, q 6]; let d := q 7
    let s := a • x + d • u - v ⨯₃ y
    let t := c • v + b • y + u ⨯₃ x
    ![a * c + u ⬝ᵥ y, s 0, s 1, s 2, t 0, t 1, t 2, v ⬝ᵥ x + b * d])
    (fun p p' q => by
      ext k; fin_cases k <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring)
    (fun c p q => by
      ext k; fin_cases k <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring)
    (fun p q q' => by
      ext k; fin_cases k <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring)
    (fun c p q => by
      ext k; fin_cases k <;> simp [cross_apply, dotProduct, Fin.sum_univ_three] <;> ring)

/-- The structure constants of the split octonions in the basis
`e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2`, those of Zorn's product. -/
def SplitOctonions.tensor (R : Type*) [CommRing R] : Tensor 8 8 8 R :=
  Hypercomplex.tensorOfBilin (SplitOctonions.zornProduct R)

/-- The split octonions over a commutative ring `R`: the vector matrices `(a, u; v, b)` with
`a, b ∈ R` and `u, v ∈ R^3`, under Zorn's product
`(a, u; v, b)(c, x; y, d) := (ac + u ⬝ᵥ y, ax + du - v ⨯₃ y; cv + by + u ⨯₃ x, v ⬝ᵥ x + bd)`. -/
abbrev SplitOctonions (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (SplitOctonions.tensor R)

/-- The basis `e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2` of the split octonions, where `e_1` and
`e_2` are the vector matrices with `a = 1` and with `b = 1`, and `u_i` and `v_i` those whose
vector `u` or `v` is the `i`-th unit vector. -/
noncomputable def SplitOctonions.basis (R : Type*) [CommRing R] :
    Basis (Fin 8) R (SplitOctonions R) :=
  StructAlg.basis

namespace SplitOctonions

/-- The product of the split octonions is Zorn's product. -/
theorem mul_eq_zornProduct {R : Type*} [CommRing R] (x y : SplitOctonions R) :
    x * y = zornProduct R x y :=
  Hypercomplex.mul_eq_bilin _ x y

/-- The identity `e_1 + e_2`, the vector matrix with `a = b = 1` and `u = v = 0`. -/
def identity (R : Type*) [CommRing R] : SplitOctonions R :=
  ![1, 0, 0, 0, 0, 0, 0, 1]

private theorem zornProduct_identity_left {R : Type*} [CommRing R] (x : Fin 8 → R) :
    zornProduct R ![1, 0, 0, 0, 0, 0, 0, 1] x = x := by
  funext k
  fin_cases k <;> simp [zornProduct, cross_apply, dotProduct, Fin.sum_univ_three]

private theorem zornProduct_identity_right {R : Type*} [CommRing R] (x : Fin 8 → R) :
    zornProduct R x ![1, 0, 0, 0, 0, 0, 0, 1] = x := by
  funext k
  fin_cases k <;> simp [zornProduct, cross_apply, dotProduct, Fin.sum_univ_three]

/-- The element `e_1 + e_2` is a left identity. -/
theorem identity_mul {R : Type*} [CommRing R] (x : SplitOctonions R) : identity R * x = x :=
  (mul_eq_zornProduct _ x).trans (zornProduct_identity_left x)

/-- The element `e_1 + e_2` is a right identity. -/
theorem mul_identity {R : Type*} [CommRing R] (x : SplitOctonions R) : x * identity R = x :=
  (mul_eq_zornProduct x _).trans (zornProduct_identity_right x)

end SplitOctonions

/-- Split octonion multiplication, the bilinear map `(x, y) ↦ xy` given by Zorn's product. -/
noncomputable def splitOctonionMultiplication (R : Type*) [CommRing R] :
    SplitOctonions R →ₗ[R] SplitOctonions R →ₗ[R] SplitOctonions R :=
  LinearMap.mul R (SplitOctonions R)

/-- Split octonion squaring `x ↦ xx`: the coordinates of `xx` in the basis
`e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2` as polynomials in the coordinates of `x`. -/
noncomputable def splitOctonionSquaring (R : Type*) [CommRing R] :
    Fin 8 → MvPolynomial (Fin 8) R :=
  diagonalPolynomial (SplitOctonions.basis R) (SplitOctonions.basis R)
    (LinearMap.mul R (SplitOctonions R))

/-- Split octonion conjugation `(a, u; v, b) ↦ (b, -u; -v, a)`, which swaps the coordinates of
`e_1` and `e_2` and negates the others. -/
def splitOctonionConjugation (R : Type*) [CommRing R] :
    SplitOctonions R →ₗ[R] SplitOctonions R :=
  Hypercomplex.structAlgLinear
    { toFun := fun x => ![x 7, -x 1, -x 2, -x 3, -x 4, -x 5, -x 6, x 0]
      map_add' := fun x y => by funext k; fin_cases k <;> simp [add_comm]
      map_smul' := fun c x => by funext k; fin_cases k <;> simp }

/-- The split octonion norm `N(x) := ab - u ⬝ᵥ v = ab - u₁v₁ - u₂v₂ - u₃v₃` of
`x = (a, u; v, b)`, as a polynomial in the coordinates `(a, u₁, u₂, u₃, v₁, v₂, v₃, b)`. -/
noncomputable def splitOctonionNorm (R : Type*) [CommRing R] : Fin 1 → MvPolynomial (Fin 8) R :=
  fun _ => X 0 * X 7 - X 1 * X 4 - X 2 * X 5 - X 3 * X 6

namespace SplitOctonions

variable {R : Type*} [CommRing R]

private theorem zornProduct_conj (x : Fin 8 → R) :
    zornProduct R x ![x 7, -x 1, -x 2, -x 3, -x 4, -x 5, -x 6, x 0] =
      (x 0 * x 7 - x 1 * x 4 - x 2 * x 5 - x 3 * x 6) • ![1, 0, 0, 0, 0, 0, 0, 1] := by
  funext k
  fin_cases k <;> simp [zornProduct, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private theorem conj_zornProduct (x : Fin 8 → R) :
    zornProduct R ![x 7, -x 1, -x 2, -x 3, -x 4, -x 5, -x 6, x 0] x =
      (x 0 * x 7 - x 1 * x 4 - x 2 * x 5 - x 3 * x 6) • ![1, 0, 0, 0, 0, 0, 0, 1] := by
  funext k
  fin_cases k <;> simp [zornProduct, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- The product of an element with its conjugate is its norm `ab - u ⬝ᵥ v` times the identity
`e_1 + e_2`. -/
theorem mul_conjugation (x : SplitOctonions R) :
    x * splitOctonionConjugation R x =
      (x 0 * x 7 - x 1 * x 4 - x 2 * x 5 - x 3 * x 6) • identity R :=
  (mul_eq_zornProduct _ _).trans (zornProduct_conj x)

/-- The product of the conjugate of an element with the element is its norm `ab - u ⬝ᵥ v` times
the identity `e_1 + e_2`. -/
theorem conjugation_mul (x : SplitOctonions R) :
    splitOctonionConjugation R x * x =
      (x 0 * x 7 - x 1 * x 4 - x 2 * x 5 - x 3 * x 6) • identity R :=
  (mul_eq_zornProduct _ _).trans (conj_zornProduct x)

end SplitOctonions

end Catalogue
