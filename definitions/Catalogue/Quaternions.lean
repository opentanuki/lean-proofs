import Catalogue.Basic
import Mathlib.Algebra.Quaternion

/-! The quaternions and their maps: O000004 (Quaternions), M000001 (Quaternion multiplication),
M000002 (Quaternion squaring), M000004 (Quaternion conjugation), M000005 (Quaternion addition),
M000006 (Quaternion squared norm), M000007 (Quaternion dot product), M000008 (Dot product of pure
quaternions), M000009 (Cross product of pure quaternions), M000010 (Quaternion commutator),
M000012 (Quaternion rotation matrix), M000035 (Quaternion inverse), and M000036 (Quaternion
sandwich product).

The quaternions over a commutative ring `R` are Mathlib's `ℍ[R]`, with the basis `1, i, j, k`.
A pure quaternion `u₁ i + u₂ j + u₃ k` is given by its coordinates `u : Fin 3 → R`. Polynomial
maps take as variables the coordinates of their inputs in order, and the rational inverse is
defined over a field. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Quaternion

/-- The quaternions over a commutative ring `R`, Mathlib's `ℍ[R]` with `i^2 = j^2 = k^2 = -1`,
`ij = k`, `jk = i`, and `ki = j`. It is isomorphic to the quotient of the free associative unital
algebra over `R` on `i` and `j` by `i^2 + 1`, `j^2 + 1`, and `ij + ji`, with `k := ij`. -/
abbrev Quaternions (R : Type*) [CommRing R] : Type _ :=
  ℍ[R]

/-- The basis `1, i, j, k` of the quaternions. -/
noncomputable def Quaternions.basis (R : Type*) [CommRing R] : Basis (Fin 4) R (Quaternions R) :=
  QuaternionAlgebra.basisOneIJK (-1) 0 (-1)

/-- The pure quaternion `u₁ i + u₂ j + u₃ k` with coordinates `u` in `i, j, k`. -/
def Quaternions.ofPure (R : Type*) [CommRing R] : (Fin 3 → R) →ₗ[R] Quaternions R where
  toFun u := ⟨0, u 0, u 1, u 2⟩
  map_add' u v := by ext <;> simp
  map_smul' c u := by ext <;> simp

/-- The real part of a quaternion, as a vector with one coordinate. -/
def Quaternions.rePart (R : Type*) [CommRing R] : Quaternions R →ₗ[R] (Fin 1 → R) where
  toFun x := ![x.re]
  map_add' x y := by ext; simp
  map_smul' c x := by ext; simp

/-- The imaginary part of a quaternion, its coordinates in `i, j, k`. -/
def Quaternions.imPart (R : Type*) [CommRing R] : Quaternions R →ₗ[R] (Fin 3 → R) where
  toFun x := ![x.imI, x.imJ, x.imK]
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- Quaternion multiplication, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def quaternionMultiplication (R : Type*) [CommRing R] :
    Quaternions R →ₗ[R] Quaternions R →ₗ[R] Quaternions R :=
  LinearMap.mul R (Quaternions R)

/-- Quaternion squaring `q ↦ q^2 := qq`: the coordinates of `q^2` in the basis `1, i, j, k` as
polynomials in the coordinates of `q`. -/
noncomputable def quaternionSquaring (R : Type*) [CommRing R] : Fin 4 → MvPolynomial (Fin 4) R :=
  diagonalPolynomial (Quaternions.basis R) (Quaternions.basis R) (LinearMap.mul R (Quaternions R))

/-- Quaternion conjugation, which negates the three imaginary coordinates:
`a + bi + cj + dk ↦ a - bi - cj - dk`. -/
def quaternionConjugation (R : Type*) [CommRing R] : Quaternions R →ₗ[R] Quaternions R where
  toFun x := ⟨x.re, -x.imI, -x.imJ, -x.imK⟩
  map_add' x y := by ext <;> simp [add_comm]
  map_smul' c x := by ext <;> simp

/-- Quaternion addition `(x, y) ↦ x + y`, coordinate by coordinate: output coordinate `k` is
`x_k + y_k`, in the variables `x_0, …, x_3, y_0, …, y_3`. -/
noncomputable def quaternionAddition (R : Type*) [CommRing R] :
    Fin 4 → MvPolynomial (Fin (4 + 4)) R :=
  fun k => X (Fin.castAdd 4 k) + X (Fin.natAdd 4 k)

/-- The squared norm `x x̄ := a^2 + b^2 + c^2 + d^2` of `x = a + bi + cj + dk`. -/
noncomputable def quaternionNorm (R : Type*) [CommRing R] : Fin 1 → MvPolynomial (Fin 4) R :=
  fun _ => X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2

/-- The quaternion dot product `⟨x, y⟩ := Re(x̄ y)`, the sum of the products of the coordinates
of `x` and `y`. -/
noncomputable def quaternionDotProduct (R : Type*) [CommRing R] :
    Quaternions R →ₗ[R] Quaternions R →ₗ[R] (Fin 1 → R) :=
  ((LinearMap.mul R (Quaternions R)).compl₁₂ (quaternionConjugation R) LinearMap.id).compr₂
    (Quaternions.rePart R)

/-- The dot product of pure quaternions `u · v := -Re(uv)` on their coordinates in `i, j, k`,
which is `u₁ v₁ + u₂ v₂ + u₃ v₃`. -/
noncomputable def pureQuaternionDotProduct (R : Type*) [CommRing R] :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 1 → R) :=
  -((LinearMap.mul R (Quaternions R)).compl₁₂ (Quaternions.ofPure R) (Quaternions.ofPure R)).compr₂
    (Quaternions.rePart R)

/-- The cross product of pure quaternions `u × v := Im(uv)` on their coordinates in `i, j, k`. -/
noncomputable def pureQuaternionCrossProduct (R : Type*) [CommRing R] :
    (Fin 3 → R) →ₗ[R] (Fin 3 → R) →ₗ[R] (Fin 3 → R) :=
  ((LinearMap.mul R (Quaternions R)).compl₁₂ (Quaternions.ofPure R) (Quaternions.ofPure R)).compr₂
    (Quaternions.imPart R)

/-- The quaternion commutator `[x, y] := Im(xy - yx)`, the three imaginary coordinates of
`xy - yx`. -/
noncomputable def quaternionCommutator (R : Type*) [CommRing R] :
    Quaternions R →ₗ[R] Quaternions R →ₗ[R] (Fin 3 → R) :=
  (LinearMap.mul R (Quaternions R) - (LinearMap.mul R (Quaternions R)).flip).compr₂
    (Quaternions.imPart R)

/-- The rotation matrix of `x = a + bi + cj + dk`, the matrix of `v ↦ x v x̄` on pure
quaternions, with its entries in row-major order as polynomials in `a, b, c, d`. -/
noncomputable def quaternionRotationMatrix (R : Type*) [CommRing R] :
    Fin (3 * 3) → MvPolynomial (Fin 4) R :=
  let a : MvPolynomial (Fin 4) R := X 0
  let b : MvPolynomial (Fin 4) R := X 1
  let c : MvPolynomial (Fin 4) R := X 2
  let d : MvPolynomial (Fin 4) R := X 3
  vecOfMatrix !![a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2, 2 * (b * c - a * d), 2 * (b * d + a * c);
    2 * (b * c + a * d), a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2, 2 * (c * d - a * b);
    2 * (b * d - a * c), 2 * (c * d + a * b), a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2]

/-- The quaternion inverse `q⁻¹ := N(q)⁻¹ q̄` with `N(q) := a^2 + b^2 + c^2 + d^2`, as rational
functions of the coordinates `a, b, c, d` of `q` over a field `F`. -/
noncomputable def quaternionInverse (F : Type*) [Field F] :
    Fin 4 → StraightLine.Division.RatFun 4 F :=
  let x := StraightLine.Division.vars 4 F
  let N := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2
  ![x 0 / N, -x 1 / N, -x 2 / N, -x 3 / N]

/-- The sandwich product `(q, v) ↦ q v q̄` of a quaternion `q` and a pure quaternion `v`: the
coordinates in `i, j, k` of `q v q̄` as polynomials in the coordinates `X 0, …, X 3` of `q` and
`X 4, X 5, X 6` of `v`. -/
noncomputable def quaternionSandwichProduct (R : Type*) [CommRing R] :
    Fin 3 → MvPolynomial (Fin (4 + 3)) R :=
  let q : Quaternions (MvPolynomial (Fin (4 + 3)) R) := ⟨X 0, X 1, X 2, X 3⟩
  let v : Quaternions (MvPolynomial (Fin (4 + 3)) R) := ⟨0, X 4, X 5, X 6⟩
  Quaternions.imPart _ (q * v * quaternionConjugation _ q)

end Catalogue
