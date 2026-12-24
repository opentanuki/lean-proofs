import Catalogue.Support.PolynomialCrypto
import Catalogue.Support.NaturalMaps

/-! The Hurwitz quaternions and their maps: O000967 (Hurwitz quaternions), M003112 (Hurwitz
quaternion multiplication), M003113 (Hurwitz quaternion squaring), M003114 (Hurwitz quaternion
conjugation), M003115 (Hurwitz quaternion norm), M003116 (Hurwitz quaternion trace), and M003124
(Hurwitz quaternion addition).

The ring is `StructAlg ℤ HurwitzQuaternions.tensor` on the coordinates in the integral basis
`1, i, j, h` with `h := (1 + i + j + k)/2`, whose structure constants are the coordinates of the
quaternion products of the basis elements, computed in the rational quaternions. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The structure constants of the Hurwitz quaternions in the basis `1, i, j, h` (indices
`0, …, 3`), with `h := (1 + i + j + k)/2`: entry `(a, b, c)` is the coefficient of the `c`-th basis
element in the product of the `a`-th and the `b`-th. For instance `ij = 2h - 1 - i - j`,
`ih = h - 1 - j`, and `h^2 = h - 1`. -/
def HurwitzQuaternions.tensor : Tensor 4 4 4 ℤ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![-1, -1, -1, 2], ![-1, 0, -1, 1]],
    ![![0, 0, 1, 0], ![1, 1, 1, -2], ![-1, 0, 0, 0], ![0, 1, 1, -1]],
    ![![0, 0, 0, 1], ![0, 1, 1, -1], ![-1, -1, 0, 1], ![-1, 0, 0, 1]]]

/-- The Hurwitz quaternions, the quaternions whose coordinates are all integers or all halves of
odd integers, as the free module over `ℤ` with basis `1, i, j, h` and the quaternion product. -/
abbrev HurwitzQuaternions : Type :=
  StructAlg ℤ HurwitzQuaternions.tensor

/-- The basis `1, i, j, h` of the Hurwitz quaternions, with `h := (1 + i + j + k)/2`. -/
noncomputable def HurwitzQuaternions.basis : Basis (Fin 4) ℤ HurwitzQuaternions :=
  StructAlg.basis

/-- Hurwitz quaternion multiplication, the bilinear map `(q, r) ↦ qr` over `ℤ`. -/
noncomputable def hurwitzQuaternionMultiplication :
    HurwitzQuaternions →ₗ[ℤ] HurwitzQuaternions →ₗ[ℤ] HurwitzQuaternions :=
  LinearMap.mul ℤ HurwitzQuaternions

/-- Hurwitz quaternion squaring `q ↦ q^2 := qq`: the coordinates of `q^2` in the basis
`1, i, j, h` as polynomials in the coordinates of `q`. -/
noncomputable def hurwitzQuaternionSquaring : Fin 4 → MvPolynomial (Fin 4) ℤ :=
  diagonalPolynomial HurwitzQuaternions.basis HurwitzQuaternions.basis
    (LinearMap.mul ℤ HurwitzQuaternions)

/-- The matrix of Hurwitz quaternion conjugation in the basis `1, i, j, h`: column `b` holds the
coordinates of the conjugate of the `b`-th basis element, which fixes `1`, negates `i` and `j`, and
sends `h` to `1 - h`. -/
def HurwitzQuaternions.conjugationMatrix : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of ![![1, 0, 0, 1], ![0, -1, 0, 0], ![0, 0, -1, 0], ![0, 0, 0, -1]]

/-- Hurwitz quaternion conjugation `a + bi + cj + dh ↦ (a + d) - bi - cj - dh`, the restriction of
quaternion conjugation, as a linear map over `ℤ`. -/
noncomputable def hurwitzQuaternionConjugation : HurwitzQuaternions →ₗ[ℤ] HurwitzQuaternions :=
  StructAlg.equivFun.symm.toLinearMap ∘ₗ Matrix.toLin' HurwitzQuaternions.conjugationMatrix ∘ₗ
    StructAlg.equivFun.toLinearMap

/-- The Hurwitz quaternion norm `N(q) := a^2 + b^2 + c^2 + d^2 + ad + bd + cd` of
`q = a + bi + cj + dh`, the quaternion norm `q q̄` in the basis `1, i, j, h`. -/
noncomputable def hurwitzQuaternionNorm : Fin 1 → MvPolynomial (Fin 4) ℤ :=
  fun _ => X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 + X 0 * X 3 + X 1 * X 3 + X 2 * X 3

/-- The Hurwitz quaternion trace `Tr(q) := q + q̄ = 2a + d` of `q = a + bi + cj + dh`, as a linear
map to `ℤ`. -/
noncomputable def hurwitzQuaternionTrace : HurwitzQuaternions →ₗ[ℤ] (Fin 1 → ℤ) :=
  Matrix.toLin' (Matrix.of ![![2, 0, 0, 1]]) ∘ₗ StructAlg.equivFun.toLinearMap

/-- Hurwitz quaternion addition `(x, y) ↦ x + y`, coordinate by coordinate in the integral basis. -/
noncomputable def hurwitzQuaternionAddition : Fin 4 → MvPolynomial (Fin (4 + 4)) ℤ :=
  basisAddition HurwitzQuaternions.basis

end Catalogue
