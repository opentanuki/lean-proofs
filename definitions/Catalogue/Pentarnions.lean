import Catalogue.Support.Hypercomplex

/-! The pentarnions and their maps: O000013 (Pentarnions), M000021 (Pentarnion multiplication),
M000022 (Pentarnion squaring), M000023 (Pentarnion commutator), M000024 (Pentarnion associator),
M000025 (Pentarnion conjugation), M000026 (Pentarnion norm), and M000027 (Pentarnion inverse).

An element of the pentarnions over a commutative ring `R` is `(a, u)` with `a ∈ R` and
`u = u₁I + u₂J + u₃K + u₄L`, written in the basis `1, I, J, K, L` as the coordinates
`(a, u₁, u₂, u₃, u₄)`. The product is the record's `(a, u)(b, v) := (ab - 2 u ⬝ v, av + bu + u × v)`
with `u ⬝ v := ∑ r, u_r v_r` and with `u × v` of coordinates `w₂₃ - w₂₄ - w₃₄`, `-w₁₃ - w₁₄ - w₃₄`,
`w₁₂ - w₁₄ - w₂₄`, and `w₁₂ - w₁₃ + w₂₃`, where `w_rs := u_r v_s - u_s v_r`; the algebra is given by
the structure constants of this product (`mul_eq_product`). The conjugate `x̄ := 2a - x` satisfies
`x x̄ = x̄ x = N(x) 1` with `N(x) := a^2 + 2 (u₁^2 + u₂^2 + u₃^2 + u₄^2)` (`mul_conjugation`,
`conjugation_mul`). The algebra is not associative over a nonzero ring, so it has no `Ring`
instance. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The product of the pentarnions on the coordinates `(a, u₁, u₂, u₃, u₄)`:
`(a, u)(b, v) := (ab - 2 u ⬝ v, av + bu + u × v)`, where `u × v` has the coordinates
`w₂₃ - w₂₄ - w₃₄`, `-w₁₃ - w₁₄ - w₃₄`, `w₁₂ - w₁₄ - w₂₄`, and `w₁₂ - w₁₃ + w₂₃` with
`w_rs := u_r v_s - u_s v_r`. -/
def Pentarnions.product (R : Type*) [CommRing R] :
    (Fin 5 → R) →ₗ[R] (Fin 5 → R) →ₗ[R] (Fin 5 → R) :=
  LinearMap.mk₂ R (fun p q =>
    let w : Fin 5 → Fin 5 → R := fun r s => p r * q s - p s * q r
    ![p 0 * q 0 - 2 * (p 1 * q 1 + p 2 * q 2 + p 3 * q 3 + p 4 * q 4),
      p 0 * q 1 + q 0 * p 1 + (w 2 3 - w 2 4 - w 3 4),
      p 0 * q 2 + q 0 * p 2 + (-w 1 3 - w 1 4 - w 3 4),
      p 0 * q 3 + q 0 * p 3 + (w 1 2 - w 1 4 - w 2 4),
      p 0 * q 4 + q 0 * p 4 + (w 1 2 - w 1 3 + w 2 3)])
    (fun p p' q => by ext k; fin_cases k <;> simp <;> ring)
    (fun c p q => by ext k; fin_cases k <;> simp <;> ring)
    (fun p q q' => by ext k; fin_cases k <;> simp <;> ring)
    (fun c p q => by ext k; fin_cases k <;> simp <;> ring)

/-- The structure constants of the pentarnions in the basis `1, I, J, K, L`. -/
def Pentarnions.tensor (R : Type*) [CommRing R] : Tensor 5 5 5 R :=
  Hypercomplex.tensorOfBilin (Pentarnions.product R)

/-- The pentarnions over a commutative ring `R`, the integral form of the pentarnions of
Poshtkohi and Pumplün: the free `R`-module with basis `1, I, J, K, L` and the product
`(a, u)(b, v) := (ab - 2 u ⬝ v, av + bu + u × v)`, in which each of `I, J, K, L` squares to `-2`
and distinct units anticommute. -/
abbrev Pentarnions (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (Pentarnions.tensor R)

/-- The basis `1, I, J, K, L` of the pentarnions. -/
noncomputable def Pentarnions.basis (R : Type*) [CommRing R] : Basis (Fin 5) R (Pentarnions R) :=
  StructAlg.basis

/-- Pentarnion multiplication, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def pentarnionMultiplication (R : Type*) [CommRing R] :
    Pentarnions R →ₗ[R] Pentarnions R →ₗ[R] Pentarnions R :=
  LinearMap.mul R (Pentarnions R)

/-- Pentarnion squaring `x ↦ xx`: the coordinates of `xx` in the basis `1, I, J, K, L` as
polynomials in the coordinates of `x`. -/
noncomputable def pentarnionSquaring (R : Type*) [CommRing R] : Fin 5 → MvPolynomial (Fin 5) R :=
  diagonalPolynomial (Pentarnions.basis R) (Pentarnions.basis R) (LinearMap.mul R (Pentarnions R))

/-- The pentarnion commutator, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def pentarnionCommutator (R : Type*) [CommRing R] :
    Pentarnions R →ₗ[R] Pentarnions R →ₗ[R] Pentarnions R :=
  LinearMap.mul R (Pentarnions R) - (LinearMap.mul R (Pentarnions R)).flip

/-- The pentarnion associator, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def pentarnionAssociator (R : Type*) [CommRing R] :
    Pentarnions R →ₗ[R] Pentarnions R →ₗ[R] Pentarnions R →ₗ[R] Pentarnions R :=
  Hypercomplex.associatorMap R (Pentarnions R)

/-- Pentarnion conjugation `x ↦ x̄ := 2a - x` for `x = a + bI + cJ + dK + eL`, which is
`a - bI - cJ - dK - eL`. -/
def pentarnionConjugation (R : Type*) [CommRing R] : Pentarnions R →ₗ[R] Pentarnions R :=
  Hypercomplex.structAlgLinear
    { toFun := fun x => Pi.single 0 (2 * x 0) - x
      map_add' := fun x y => by funext k; fin_cases k <;> simp <;> ring
      map_smul' := fun c x => by funext k; fin_cases k <;> simp; ring }

/-- The pentarnion norm `N(x) := x x̄ = a^2 + 2 (b^2 + c^2 + d^2 + e^2)` of
`x = a + bI + cJ + dK + eL`, as a polynomial in its coordinates. -/
noncomputable def pentarnionNorm (R : Type*) [CommRing R] : Fin 1 → MvPolynomial (Fin 5) R :=
  fun _ => X 0 ^ 2 + 2 * (X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 + X 4 ^ 2)

/-- The pentarnion inverse `x⁻¹ := N(x)⁻¹ x̄` with `x̄ = 2a - x` and
`N(x) = a^2 + 2 (b^2 + c^2 + d^2 + e^2)`, as rational functions of the coordinates of `x` over a
field `F`. -/
noncomputable def pentarnionInverse (F : Type*) [Field F] :
    Fin 5 → StraightLine.Division.RatFun 5 F :=
  let x := StraightLine.Division.vars 5 F
  let N := x 0 ^ 2 + 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2)
  fun k => ((Pi.single 0 (2 * x 0) : Fin 5 → StraightLine.Division.RatFun 5 F) - x) k / N

namespace Pentarnions

variable {R : Type*} [CommRing R]

/-- The product of the pentarnions is the record's product. -/
theorem mul_eq_product (x y : Pentarnions R) : x * y = product R x y :=
  Hypercomplex.mul_eq_bilin _ x y

/-- The identity `1`, the element `(1, 0)`. -/
def identity (R : Type*) [CommRing R] : Pentarnions R :=
  ![1, 0, 0, 0, 0]

private theorem product_conj (x : Fin 5 → R) :
    product R x (Pi.single 0 (2 * x 0) - x) =
      (x 0 ^ 2 + 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2)) • ![1, 0, 0, 0, 0] := by
  funext k
  fin_cases k <;> simp [product] <;> ring

private theorem conj_product (x : Fin 5 → R) :
    product R (Pi.single 0 (2 * x 0) - x) x =
      (x 0 ^ 2 + 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2)) • ![1, 0, 0, 0, 0] := by
  funext k
  fin_cases k <;> simp [product] <;> ring

/-- The product of an element with its conjugate is its norm: `x x̄ = N(x) 1`. -/
theorem mul_conjugation (x : Pentarnions R) :
    x * pentarnionConjugation R x =
      (x 0 ^ 2 + 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2)) • identity R :=
  (mul_eq_product _ _).trans (product_conj x)

/-- The product of the conjugate of an element with the element is its norm: `x̄ x = N(x) 1`. -/
theorem conjugation_mul (x : Pentarnions R) :
    pentarnionConjugation R x * x =
      (x 0 ^ 2 + 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 + x 4 ^ 2)) • identity R :=
  (mul_eq_product _ _).trans (conj_product x)

end Pentarnions

end Catalogue
