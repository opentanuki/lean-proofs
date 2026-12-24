import Catalogue.Support.PolynomialCrypto
import Catalogue.Support.NaturalMaps

/-! The Cayley integral octonions and their maps: O000968 (Cayley integral octonions), M003117
(Octavian multiplication), M003118 (Octavian squaring), M003119 (Octavian conjugation), M003120
(Octavian norm), M003121 (Octavian trace), M003122 (Octavian associator), and M003125 (Octavian
addition).

The ring is `StructAlg ℤ CayleyIntegralOctonions.tensor` on the coordinates in the integral basis
`b_0, …, b_7` given in the Cayley-Dickson basis `e_0, …, e_7` of the octonions by `b_0 := e_0`,
`b_1 := e_1`, `b_2 := e_2`, `b_3 := (e_0 + e_1 + e_2 + e_3)/2`, `b_4 := e_4`,
`b_5 := (e_0 + e_1 + e_4 + e_5)/2`, `b_6 := (e_1 + e_2 + e_4 + e_6)/2`, and
`b_7 := (e_0 + e_2 + e_4 + e_7)/2`. Its structure constants are the coordinates of the octonion
products of the basis elements, computed with the Cayley-Dickson product
`(a, b)(c, d) := (ac - d̄b, da + bc̄)` over the rational numbers. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The structure constants of the Cayley integral octonions in the basis `b_0, …, b_7`: entry
`(a, b, c)` is the coefficient of `b_c` in the octonion product `b_a b_b`. For instance
`b_1 b_2 = 2 b_3 - b_0 - b_1 - b_2`, which is `e_3`. -/
def CayleyIntegralOctonions.tensor : Tensor 8 8 8 ℤ :=
  ![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]],
    ![![0, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![-1, -1, -1, 2, 0, 0, 0, 0], ![-1, 0, -1, 1, 0, 0, 0, 0], ![-1, -1, 0, 0, -1, 2, 0, 0], ![-1, 0, 0, 0, -1, 1, 0, 0], ![-1, -1, 0, 1, 0, 1, 0, -1], ![-1, -1, -1, 1, -1, 1, 1, 0]],
    ![![0, 0, 1, 0, 0, 0, 0, 0], ![1, 1, 1, -2, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 1, -1, 0, 0, 0, 0], ![0, -1, -1, 0, -1, 0, 2, 0], ![0, 0, 0, -1, -1, 0, 1, 1], ![0, 0, 0, -1, -1, 0, 1, 0], ![0, 0, 0, 0, 0, -1, 1, 0]],
    ![![0, 0, 0, 1, 0, 0, 0, 0], ![0, 1, 1, -1, 0, 0, 0, 0], ![-1, -1, 0, 1, 0, 0, 0, 0], ![-1, 0, 0, 1, 0, 0, 0, 0], ![-1, -1, -1, 0, -1, 1, 1, 1], ![-1, 0, 0, 0, -1, 1, 0, 1], ![-1, -1, 0, 0, -1, 1, 1, 0], ![-1, -1, -1, 1, -1, 0, 1, 1]],
    ![![0, 0, 0, 0, 1, 0, 0, 0], ![1, 1, 0, 0, 1, -2, 0, 0], ![0, 1, 1, 0, 1, 0, -2, 0], ![1, 1, 1, 0, 2, -1, -1, -1], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 1, -1, 0, 0], ![0, 1, 1, 0, 1, -1, -1, 0], ![-1, 0, 0, 1, 1, 0, -1, 0]],
    ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 1, 0, 0, 1, -1, 0, 0], ![0, 0, 1, 1, 1, 0, -1, -1], ![0, 0, 0, 1, 1, 0, 0, -1], ![-1, -1, 0, 0, 0, 1, 0, 0], ![-1, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 1, 0, 0, -1], ![-1, -1, 0, 1, 0, 1, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 1, 0, -1, 0, -1, 0, 1], ![-1, 0, 0, 1, 1, 0, -1, 0], ![0, 1, 0, 0, 1, -1, 0, 0], ![-1, -1, -1, 0, -1, 1, 1, 0], ![-1, 0, -1, 0, -1, 0, 1, 1], ![-1, 0, 0, 0, 0, 0, 0, 0], ![-1, -1, -1, 1, 0, 0, 1, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 1], ![1, 2, 1, -1, 1, -1, -1, 0], ![-1, 0, 1, 0, 0, 1, -1, 0], ![0, 1, 1, 0, 1, 0, -1, 0], ![0, 0, 0, -1, 0, 0, 1, 0], ![0, 1, 0, -1, 0, 0, 0, 1], ![0, 1, 1, -1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 1]]]

/-- The Cayley integral octonions, the octavians, as the free module over `ℤ` with basis
`b_0, …, b_7` and the octonion product. -/
abbrev CayleyIntegralOctonions : Type :=
  StructAlg ℤ CayleyIntegralOctonions.tensor

/-- The basis `b_0, …, b_7` of the Cayley integral octonions. -/
noncomputable def CayleyIntegralOctonions.basis : Basis (Fin 8) ℤ CayleyIntegralOctonions :=
  StructAlg.basis

/-- Octavian multiplication, the bilinear map `(x, y) ↦ xy` over `ℤ`. -/
noncomputable def octavianMultiplication :
    CayleyIntegralOctonions →ₗ[ℤ] CayleyIntegralOctonions →ₗ[ℤ] CayleyIntegralOctonions :=
  LinearMap.mul ℤ CayleyIntegralOctonions

/-- Octavian squaring `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis `b_0, …, b_7` as
polynomials in the coordinates of `x`. -/
noncomputable def octavianSquaring : Fin 8 → MvPolynomial (Fin 8) ℤ :=
  diagonalPolynomial CayleyIntegralOctonions.basis CayleyIntegralOctonions.basis
    (LinearMap.mul ℤ CayleyIntegralOctonions)

/-- The matrix of octavian conjugation in the basis `b_0, …, b_7`: column `b` holds the coordinates
of the conjugate of `b_b`, which fixes `b_0`, negates `b_1`, `b_2`, `b_4`, `b_6`, and sends `b_3`,
`b_5`, `b_7` to `b_0 - b_3`, `b_0 - b_5`, `b_0 - b_7`. -/
def CayleyIntegralOctonions.conjugationMatrix : Matrix (Fin 8) (Fin 8) ℤ :=
  Matrix.of ![![1, 0, 0, 1, 0, 1, 0, 1], ![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, -1]]

/-- Octavian conjugation `x ↦ x̄`, the restriction of octonion conjugation, as a linear map over
`ℤ`. -/
noncomputable def octavianConjugation : CayleyIntegralOctonions →ₗ[ℤ] CayleyIntegralOctonions :=
  StructAlg.equivFun.symm.toLinearMap ∘ₗ Matrix.toLin' CayleyIntegralOctonions.conjugationMatrix ∘ₗ
    StructAlg.equivFun.toLinearMap

/-- The octavian norm `N(x) := ∑ i, x_i^2 + ∑ x_i x_j`, the second sum over the eighteen pairs
`03, 05, 07, 13, 15, 16, 23, 26, 27, 35, 36, 37, 45, 46, 47, 56, 57, 67`, which is the octonion
norm `x x̄` in the basis `b_0, …, b_7`. -/
noncomputable def octavianNorm : Fin 1 → MvPolynomial (Fin 8) ℤ :=
  fun _ =>
      (∑ i, X i ^ 2) +
      X 0 * X 3 + X 0 * X 5 + X 0 * X 7 + X 1 * X 3 + X 1 * X 5 + X 1 * X 6 +
      X 2 * X 3 + X 2 * X 6 + X 2 * X 7 + X 3 * X 5 + X 3 * X 6 + X 3 * X 7 +
      X 4 * X 5 + X 4 * X 6 + X 4 * X 7 + X 5 * X 6 + X 5 * X 7 + X 6 * X 7

/-- The octavian trace `Tr(x) := x + x̄ = 2 x_0 + x_3 + x_5 + x_7`, as a linear map to `ℤ`. -/
noncomputable def octavianTrace : CayleyIntegralOctonions →ₗ[ℤ] (Fin 1 → ℤ) :=
  Matrix.toLin' (Matrix.of ![![2, 0, 0, 1, 0, 1, 0, 1]]) ∘ₗ StructAlg.equivFun.toLinearMap

/-- The octavian associator `(x, y, z) ↦ (xy)z - x(yz)`, as a trilinear map over `ℤ`. -/
noncomputable def octavianAssociator :
    CayleyIntegralOctonions →ₗ[ℤ] CayleyIntegralOctonions →ₗ[ℤ] CayleyIntegralOctonions →ₗ[ℤ]
      CayleyIntegralOctonions :=
  associatorMap ℤ CayleyIntegralOctonions

/-- Octavian addition `(x, y) ↦ x + y`, coordinate by coordinate in the integral basis. -/
noncomputable def octavianAddition : Fin 8 → MvPolynomial (Fin (8 + 8)) ℤ :=
  basisAddition CayleyIntegralOctonions.basis

end Catalogue
