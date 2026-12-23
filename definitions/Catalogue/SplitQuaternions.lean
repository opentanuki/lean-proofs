import Catalogue.Support.Hypercomplex

/-! The split quaternions and their maps: O000310 (Split quaternions), M001045 (Split-quaternion
multiplication), M001046 (Split-quaternion squaring), M001047 (Split-quaternion conjugation),
M001048 (Split-quaternion norm), and M001049 (Split-quaternion inverse).

The split quaternions over a commutative ring `R` are Mathlib's quaternion algebra
`ℍ[R, -1, 0, 1]`, the quotient of the free associative unital algebra on `i, j` by `i^2 + 1`,
`j^2 - 1`, and `ij + ji`, with `k := ij`, and the basis `1, i, j, k`. Then `i^2 = -1`,
`j^2 = k^2 = 1`, `ij = k`, `jk = -i`, and `ki = j`. Polynomial maps take as variables the
coordinates of their input, and the rational inverse is defined over a field. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Quaternion

/-- The split quaternions over a commutative ring `R`, Mathlib's `ℍ[R, -1, 0, 1]` with
`i^2 = -1`, `j^2 = 1`, and `k := ij`. -/
abbrev SplitQuaternions (R : Type*) [CommRing R] : Type _ :=
  ℍ[R, -1, 0, 1]

/-- The basis `1, i, j, k` of the split quaternions. -/
noncomputable def SplitQuaternions.basis (R : Type*) [CommRing R] :
    Basis (Fin 4) R (SplitQuaternions R) :=
  QuaternionAlgebra.basisOneIJK (-1) 0 1

/-- Split-quaternion multiplication, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def splitQuaternionMultiplication (R : Type*) [CommRing R] :
    SplitQuaternions R →ₗ[R] SplitQuaternions R →ₗ[R] SplitQuaternions R :=
  LinearMap.mul R (SplitQuaternions R)

/-- Split-quaternion squaring `q ↦ q^2 := qq`: the coordinates of `q^2` in the basis `1, i, j, k`
as polynomials in the coordinates of `q`. -/
noncomputable def splitQuaternionSquaring (R : Type*) [CommRing R] :
    Fin 4 → MvPolynomial (Fin 4) R :=
  diagonalPolynomial (SplitQuaternions.basis R) (SplitQuaternions.basis R)
    (LinearMap.mul R (SplitQuaternions R))

/-- Split-quaternion conjugation `a + bi + cj + dk ↦ a - bi - cj - dk`, which negates the three
imaginary coordinates. -/
def splitQuaternionConjugation (R : Type*) [CommRing R] :
    SplitQuaternions R →ₗ[R] SplitQuaternions R where
  toFun x := ⟨x.re, -x.imI, -x.imJ, -x.imK⟩
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' c x := by ext <;> simp

/-- The split-quaternion norm `N(q) := q q̄ = a^2 + b^2 - c^2 - d^2` of `q = a + bi + cj + dk`. -/
noncomputable def splitQuaternionNorm (R : Type*) [CommRing R] : Fin 1 → MvPolynomial (Fin 4) R :=
  fun _ => X 0 ^ 2 + X 1 ^ 2 - X 2 ^ 2 - X 3 ^ 2

/-- The split-quaternion inverse `q⁻¹ := N(q)⁻¹ q̄` with `N(q) = a^2 + b^2 - c^2 - d^2`, as rational
functions of the coordinates `a, b, c, d` of `q` over a field `F`. -/
noncomputable def splitQuaternionInverse (F : Type*) [Field F] :
    Fin 4 → StraightLine.Division.RatFun 4 F :=
  let x := StraightLine.Division.vars 4 F
  let N := x 0 ^ 2 + x 1 ^ 2 - x 2 ^ 2 - x 3 ^ 2
  ![x 0 / N, -x 1 / N, -x 2 / N, -x 3 / N]

end Catalogue
