import Catalogue.SplitOctonions
import Mathlib.Algebra.CharP.Two

/-! The octonions in characteristic 2 and their maps: O000005 (Octonions in characteristic 2),
M000003 (Octonion multiplication in characteristic 2), M000600 (Octonion squaring in characteristic
2), M000601 (Octonion commutator in characteristic 2), M000602 (Octonion associator in
characteristic 2), M000603 (Octonion conjugation in characteristic 2), M000604 (Octonion norm in
characteristic 2), and M000605 (Octonion inverse in characteristic 2).

An element over a field `F` of characteristic 2 is a vector matrix `(a, u; v, b)` with scalars
`a, b ∈ F` and vectors `u, v ∈ F^3`, written in the basis `e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2`
as the coordinates `(a, u₁, u₂, u₃, v₁, v₂, v₃, b)`. The product is the record's form of Zorn's
product,
`(a, u; v, b)(c, x; y, d) := (ac + u ⬝ᵥ y, ax + du + v ⨯₃ y; cv + by + u ⨯₃ x, v ⬝ᵥ x + bd)`, and
the algebra is given by its structure constants. In characteristic 2 these are the structure
constants of the split octonions (`tensor_eq_splitOctonions`), and `x x̄ = x̄ x = N(x) (e_1 + e_2)`
(`mul_conjugation`, `conjugation_mul`). The algebra is not associative, so it has no `Ring`
instance. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Matrix

/-- Zorn's product in the form of the record,
`(a, u; v, b)(c, x; y, d) := (ac + u ⬝ᵥ y, ax + du + v ⨯₃ y; cv + by + u ⨯₃ x, v ⬝ᵥ x + bd)`, on
the coordinates `(a, u₁, u₂, u₃, v₁, v₂, v₃, b)`. -/
def OctonionsCharacteristic2.zornProduct (F : Type*) [Field F] :
    (Fin 8 → F) →ₗ[F] (Fin 8 → F) →ₗ[F] (Fin 8 → F) :=
  LinearMap.mk₂ F (fun p q =>
    let a := p 0; let u := ![p 1, p 2, p 3]; let v := ![p 4, p 5, p 6]; let b := p 7
    let c := q 0; let x := ![q 1, q 2, q 3]; let y := ![q 4, q 5, q 6]; let d := q 7
    let s := a • x + d • u + v ⨯₃ y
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

/-- The structure constants of the octonions in characteristic 2 in the basis
`e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2`, those of Zorn's product of the record. -/
def OctonionsCharacteristic2.tensor (F : Type*) [Field F] : Tensor 8 8 8 F :=
  Hypercomplex.tensorOfBilin (OctonionsCharacteristic2.zornProduct F)

/-- The octonions over a field `F` of characteristic 2, the split octonion algebra of Zorn's
vector matrices `(a, u; v, b)` with `a, b ∈ F` and `u, v ∈ F^3`, under the product
`(a, u; v, b)(c, x; y, d) := (ac + u ⬝ᵥ y, ax + du + v ⨯₃ y; cv + by + u ⨯₃ x, v ⬝ᵥ x + bd)`. -/
abbrev OctonionsCharacteristic2 (F : Type*) [Field F] [CharP F 2] : Type _ :=
  StructAlg F (OctonionsCharacteristic2.tensor F)

/-- The basis `e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2`, where `e_1` and `e_2` are the vector
matrices with `a = 1` and with `b = 1`, and `u_i` and `v_i` those whose vector `u` or `v` is the
`i`-th unit vector. -/
noncomputable def OctonionsCharacteristic2.basis (F : Type*) [Field F] [CharP F 2] :
    Basis (Fin 8) F (OctonionsCharacteristic2 F) :=
  StructAlg.basis

/-- Octonion multiplication in characteristic 2, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def octonionMultiplicationCharacteristic2 (F : Type*) [Field F] [CharP F 2] :
    OctonionsCharacteristic2 F →ₗ[F] OctonionsCharacteristic2 F →ₗ[F] OctonionsCharacteristic2 F :=
  LinearMap.mul F (OctonionsCharacteristic2 F)

/-- Octonion squaring in characteristic 2, `x ↦ xx`: the coordinates of `xx` in the basis
`e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2` as polynomials in the coordinates of `x`. -/
noncomputable def octonionSquaringCharacteristic2 (F : Type*) [Field F] [CharP F 2] :
    Fin 8 → MvPolynomial (Fin 8) F :=
  diagonalPolynomial (OctonionsCharacteristic2.basis F) (OctonionsCharacteristic2.basis F)
    (LinearMap.mul F (OctonionsCharacteristic2 F))

/-- The octonion commutator in characteristic 2, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def octonionCommutatorCharacteristic2 (F : Type*) [Field F] [CharP F 2] :
    OctonionsCharacteristic2 F →ₗ[F] OctonionsCharacteristic2 F →ₗ[F] OctonionsCharacteristic2 F :=
  LinearMap.mul F (OctonionsCharacteristic2 F) - (LinearMap.mul F (OctonionsCharacteristic2 F)).flip

/-- The octonion associator in characteristic 2, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def octonionAssociatorCharacteristic2 (F : Type*) [Field F] [CharP F 2] :
    OctonionsCharacteristic2 F →ₗ[F] OctonionsCharacteristic2 F →ₗ[F]
      OctonionsCharacteristic2 F →ₗ[F] OctonionsCharacteristic2 F :=
  Hypercomplex.associatorMap F (OctonionsCharacteristic2 F)

/-- Octonion conjugation in characteristic 2, `(a, u; v, b) ↦ (b, u; v, a)`: Zorn's conjugation
`(b, -u; -v, a)`, in which `-1 = 1`. -/
def octonionConjugationCharacteristic2 (F : Type*) [Field F] [CharP F 2] :
    OctonionsCharacteristic2 F →ₗ[F] OctonionsCharacteristic2 F :=
  Hypercomplex.structAlgLinear
    { toFun := fun x => ![x 7, x 1, x 2, x 3, x 4, x 5, x 6, x 0]
      map_add' := fun x y => by funext k; fin_cases k <;> simp
      map_smul' := fun c x => by funext k; fin_cases k <;> simp }

/-- The octonion norm in characteristic 2, `N(x) := x x̄ = ab + u ⬝ᵥ v = ab + u₁v₁ + u₂v₂ + u₃v₃`
of `x = (a, u; v, b)`, as a polynomial in the coordinates `(a, u₁, u₂, u₃, v₁, v₂, v₃, b)`. -/
noncomputable def octonionNormCharacteristic2 (F : Type*) [Field F] [CharP F 2] :
    Fin 1 → MvPolynomial (Fin 8) F :=
  fun _ => X 0 * X 7 + X 1 * X 4 + X 2 * X 5 + X 3 * X 6

/-- The octonion inverse in characteristic 2, `x⁻¹ := N(x)⁻¹ x̄` with `x̄ = (b, u; v, a)` and
`N(x) = ab + u ⬝ᵥ v`, as rational functions of the coordinates `(a, u₁, u₂, u₃, v₁, v₂, v₃, b)`. -/
noncomputable def octonionInverseCharacteristic2 (F : Type*) [Field F] [CharP F 2] :
    Fin 8 → StraightLine.Division.RatFun 8 F :=
  let x := StraightLine.Division.vars 8 F
  let N := x 0 * x 7 + x 1 * x 4 + x 2 * x 5 + x 3 * x 6
  fun k => ![x 7, x 1, x 2, x 3, x 4, x 5, x 6, x 0] k / N

namespace OctonionsCharacteristic2

variable {F : Type*} [Field F] [CharP F 2]

/-- The identity `e_1 + e_2`, the vector matrix with `a = b = 1` and `u = v = 0`. -/
def identity (F : Type*) [Field F] [CharP F 2] : OctonionsCharacteristic2 F :=
  ![1, 0, 0, 0, 0, 0, 0, 1]

/-- The product is Zorn's product of the record. -/
theorem mul_eq_zornProduct (x y : OctonionsCharacteristic2 F) : x * y = zornProduct F x y :=
  Hypercomplex.mul_eq_bilin _ x y

/-- In characteristic 2, Zorn's product of the record is that of the split octonions. -/
theorem zornProduct_eq_splitOctonions : zornProduct F = SplitOctonions.zornProduct F := by
  refine LinearMap.ext₂ fun p q => funext fun k => ?_
  fin_cases k <;>
    simp [zornProduct, SplitOctonions.zornProduct, cross_apply, dotProduct, Fin.sum_univ_three,
      CharTwo.sub_eq_add]

/-- In characteristic 2, the structure constants are those of the split octonions. -/
theorem tensor_eq_splitOctonions : tensor F = SplitOctonions.tensor F := by
  rw [tensor, SplitOctonions.tensor, zornProduct_eq_splitOctonions]

private theorem zornProduct_conj (x : Fin 8 → F) :
    zornProduct F x ![x 7, x 1, x 2, x 3, x 4, x 5, x 6, x 0] =
      (x 0 * x 7 + x 1 * x 4 + x 2 * x 5 + x 3 * x 6) • ![1, 0, 0, 0, 0, 0, 0, 1] := by
  funext k
  fin_cases k <;>
    simp [zornProduct, cross_apply, dotProduct, Fin.sum_univ_three, ← two_mul, CharTwo.two_eq_zero]
    <;> ring

private theorem conj_zornProduct (x : Fin 8 → F) :
    zornProduct F ![x 7, x 1, x 2, x 3, x 4, x 5, x 6, x 0] x =
      (x 0 * x 7 + x 1 * x 4 + x 2 * x 5 + x 3 * x 6) • ![1, 0, 0, 0, 0, 0, 0, 1] := by
  funext k
  fin_cases k <;>
    simp [zornProduct, cross_apply, dotProduct, Fin.sum_univ_three, ← two_mul, CharTwo.two_eq_zero]
    <;> ring

/-- The product of an element with its conjugate is its norm times the identity `e_1 + e_2`. -/
theorem mul_conjugation (x : OctonionsCharacteristic2 F) :
    x * octonionConjugationCharacteristic2 F x =
      (x 0 * x 7 + x 1 * x 4 + x 2 * x 5 + x 3 * x 6) • identity F :=
  (mul_eq_zornProduct _ _).trans (zornProduct_conj x)

/-- The product of the conjugate of an element with the element is its norm times the identity
`e_1 + e_2`. -/
theorem conjugation_mul (x : OctonionsCharacteristic2 F) :
    octonionConjugationCharacteristic2 F x * x =
      (x 0 * x 7 + x 1 * x 4 + x 2 * x 5 + x 3 * x 6) • identity F :=
  (mul_eq_zornProduct _ _).trans (conj_zornProduct x)

end OctonionsCharacteristic2

end Catalogue
