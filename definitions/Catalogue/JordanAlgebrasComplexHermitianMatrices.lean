import Catalogue.Support.JordanNonassociative
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! The real Jordan algebras of complex Hermitian matrices and their maps: O000230 (Real Jordan
algebras
of complex Hermitian matrices), M000480 (Jordan product of complex Hermitian matrices), M000726
(Complex Hermitian matrix Jordan algebra squaring), M000727 (Complex Hermitian matrix Jordan algebra
associator), M000729 (Complex Hermitian matrix Jordan algebra triple product), M000728 (Complex
Hermitian matrix Jordan algebra quadratic representation), M001560 (Complex Hermitian matrix Jordan
algebra trace), M001561 (Complex Hermitian matrix Jordan algebra determinant), and M001562 (Complex
Hermitian matrix Jordan algebra inverse).

The records take the real numbers as base field and the complex numbers `ℂ = ℝ[i]`. The definitions
are stated over every field `F`, with `F[i] := QuadraticAlgebra F (-1) 0`, in which `i^2 = -1` and
the conjugate of `a + bi` is `a - bi`, in place of `ℂ`; for `F = ℝ` they are the records' algebra
and maps. The algebra `H_n(F[i])` of Hermitian `n × n` matrices over `F[i]` with the product `X ∘ Y
:= (XY + YX) / 2` is given by its structure constants in the basis `E_11, …, E_nn`, then `E_ij +
E_ji` for `i < j`, then `i (E_ij - E_ji)` for `i < j`, each in lexicographic order: the positions of
`hermitianPosition` with the units `1` and `i`. The coordinates of a Hermitian matrix in this basis
are its real diagonal entries, then the real parts and then the imaginary parts of its entries above
the diagonal, and `toMatrix` gives the Hermitian matrix with given coordinates over every
commutative ring. In the product, `1/2` is `2⁻¹`, so that over a field of characteristic `2` the
product is zero and the identities `x ∘ x = xx`, `{x, y, z} = (xyz + zyx) / 2`, and `U_x y = xyx`
stated below fail; they hold whenever `2` is invertible, in particular over `ℝ`. Polynomial and
rational maps take as variables the coordinates of their inputs in this basis, all coordinates of
the first input and then those of the second. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

namespace JordanAlgebrasComplexHermitianMatrices

/-- The units `1` (for `t = 0`) and `i` (for `t ≠ 0`) of `R[i] := QuadraticAlgebra R (-1) 0`. -/
def unit (R : Type*) [CommRing R] (t : ℕ) : QuadraticAlgebra R (-1) 0 :=
  if t = 0 then 1 else ⟨0, 1⟩

/-- The coefficient of the unit `1` (for `t = 0`) or `i` (for `t ≠ 0`) in `z ∈ R[i]`: its real or
imaginary part. -/
def component (R : Type*) [CommRing R] (t : ℕ) (z : QuadraticAlgebra R (-1) 0) : R :=
  if t = 0 then z.re else z.im

/-- The basis element with index `a` of `H_n(R[i])`: `E_ii` for `a = i < n`, then `E_ij + E_ji` and
then `i (E_ij - E_ji)` for the pairs `i < j`. -/
def basisMatrix (n : ℕ) (R : Type*) [CommRing R] (a : ℕ) :
    Matrix (Fin n) (Fin n) (QuadraticAlgebra R (-1) 0) :=
  hermitianBasisMatrix n (unit R) star a

/-- The coordinate with index `c` of a Hermitian matrix `M` over `R[i]`: the real part of its
diagonal entry `M_ii` for `c = i < n`, and then the real and the imaginary parts of its entries
`M_ij` for the pairs `i < j`. -/
def coord (n : ℕ) (R : Type*) [CommRing R] (c : ℕ)
    (M : Matrix (Fin n) (Fin n) (QuadraticAlgebra R (-1) 0)) : R :=
  hermitianCoord n (component R) c M

/-- The Hermitian matrix `∑ a, x a • E_a` with coordinates `x` in the basis of `H_n(R[i])`, over a
commutative ring `R`. -/
noncomputable def toMatrix (n : ℕ) (R : Type*) [CommRing R] :
    (Fin (n * n) → R) →ₗ[R] Matrix (Fin n) (Fin n) (QuadraticAlgebra R (-1) 0) :=
  Fintype.linearCombination R fun a => basisMatrix n R a

/-- The structure constants of `H_n(F[i])` in its basis: the coordinates of
`E_a ∘ E_b = (E_a E_b + E_b E_a) / 2`. -/
def tensor (n : ℕ) (F : Type*) [Field F] : Tensor (n * n) (n * n) (n * n) F :=
  fun a b c => coord n F c ((2 : F)⁻¹ •
    (basisMatrix n F a * basisMatrix n F b + basisMatrix n F b * basisMatrix n F a))

end JordanAlgebrasComplexHermitianMatrices

/-- The Jordan algebra `H_n(F[i])` of the Hermitian `n × n` matrices over `F[i]`, as a vector space
over the field `F`, with the symmetrized product `X ∘ Y := (XY + YX) / 2`; for `F = ℝ` it is the
real Jordan algebra `H_n(ℂ)` of complex Hermitian matrices. -/
abbrev JordanAlgebrasComplexHermitianMatrices (n : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (JordanAlgebrasComplexHermitianMatrices.tensor n F)

/-- The basis `E_11, …, E_nn`, then `E_ij + E_ji` for `i < j`, then `i (E_ij - E_ji)` for `i < j`,
each in lexicographic order, of `H_n(F[i])`. -/
noncomputable def JordanAlgebrasComplexHermitianMatrices.basis (n : ℕ) (F : Type*) [Field F] :
    Basis (Fin (n * n)) F (JordanAlgebrasComplexHermitianMatrices n F) :=
  StructAlg.basis

/-- The Jordan product of `H_n(F[i])`, the bilinear map `(x, y) ↦ x ∘ y = (xy + yx) / 2`. -/
noncomputable def hermitianMatrixJordanProduct (n : ℕ) (F : Type*) [Field F] :
    JordanAlgebrasComplexHermitianMatrices n F →ₗ[F]
      JordanAlgebrasComplexHermitianMatrices n F →ₗ[F] JordanAlgebrasComplexHermitianMatrices n F :=
  LinearMap.mul F (JordanAlgebrasComplexHermitianMatrices n F)

/-- Squaring in `H_n(F[i])`, `x ↦ x^2 := x ∘ x`, which is the matrix square `xx` when `2` is
invertible:
the coordinates of `x^2` as polynomials in the coordinates of `x`. -/
noncomputable def hermitianMatrixJordanSquaring (n : ℕ) (F : Type*) [Field F] :
    Fin (n * n) → MvPolynomial (Fin (n * n)) F :=
  diagonalPolynomial (JordanAlgebrasComplexHermitianMatrices.basis n F)
    (JordanAlgebrasComplexHermitianMatrices.basis n F)
    (LinearMap.mul F (JordanAlgebrasComplexHermitianMatrices n F))

/-- The associator `(x, y, z) := (x ∘ y) ∘ z - x ∘ (y ∘ z)` of `H_n(F[i])`, a trilinear map. -/
noncomputable def hermitianMatrixJordanAssociator (n : ℕ) (F : Type*) [Field F] :
    JordanAlgebrasComplexHermitianMatrices n F →ₗ[F]
      JordanAlgebrasComplexHermitianMatrices n F →ₗ[F]
        JordanAlgebrasComplexHermitianMatrices n F →ₗ[F]
          JordanAlgebrasComplexHermitianMatrices n F :=
  associatorMap F (JordanAlgebrasComplexHermitianMatrices n F)

/-- The Jordan triple product `{x, y, z} := (x ∘ y) ∘ z + x ∘ (y ∘ z) - (x ∘ z) ∘ y` of
`H_n(F[i])`, which is `(xyz + zyx) / 2` when `2` is invertible, a trilinear map. -/
noncomputable def hermitianMatrixJordanTripleProduct (n : ℕ) (F : Type*) [Field F] :
    JordanAlgebrasComplexHermitianMatrices n F →ₗ[F]
      JordanAlgebrasComplexHermitianMatrices n F →ₗ[F]
        JordanAlgebrasComplexHermitianMatrices n F →ₗ[F]
          JordanAlgebrasComplexHermitianMatrices n F :=
  jordanTripleMap F (JordanAlgebrasComplexHermitianMatrices n F)

/-- The quadratic representation `U_x y := 2x ∘ (x ∘ y) - x^2 ∘ y` of `H_n(F[i])`, which is `xyx`
when
`2` is invertible: the coordinates of `U_x y` as polynomials in the coordinates of `x` and then of
`y`. -/
noncomputable def hermitianMatrixJordanQuadraticRepresentation (n : ℕ) (F : Type*) [Field F] :
    Fin (n * n) → MvPolynomial (Fin (n * n + n * n)) F :=
  quadraticRepresentationPolynomial (JordanAlgebrasComplexHermitianMatrices.basis n F)

/-- The trace `tr(x) := ∑ i, x_ii` of a Hermitian matrix `x` in `H_n(F[i])`, the sum of its
diagonal entries, which are in `F`: the real part of the matrix trace, as a vector with one
coordinate. -/
noncomputable def hermitianMatrixJordanTrace (n : ℕ) (F : Type*) [Field F] :
    JordanAlgebrasComplexHermitianMatrices n F →ₗ[F] (Fin 1 → F) :=
  LinearMap.pi fun _ => QuadraticAlgebra.reₗ (-1) 0 ∘ₗ
    Matrix.traceLinearMap (Fin n) F (QuadraticAlgebra F (-1) 0) ∘ₗ
    JordanAlgebrasComplexHermitianMatrices.toMatrix n F ∘ₗ StructAlg.equivFun.toLinearMap

/-- The determinant `det(x) := ∑_π sgn(π) ∏ i, x_{iπ(i)}` of a Hermitian matrix `x` in
`H_n(F[i])`, which lies in `F`: the real part of the determinant of the Hermitian matrix with
polynomial entries, as a polynomial in the coordinates of `x`. -/
noncomputable def hermitianMatrixJordanDeterminant (n : ℕ) (F : Type*) [Field F] :
    Fin 1 → MvPolynomial (Fin (n * n)) F :=
  fun _ => (JordanAlgebrasComplexHermitianMatrices.toMatrix n (MvPolynomial (Fin (n * n)) F)
    fun a => X a).det.re

/-- The coordinates of the inverse `det(X)⁻¹ adj(X)` of the Hermitian matrix `X` over `K[i]` with
coordinates `x`, over a field `K`, where `det(X)` is the real part of the determinant. -/
noncomputable def JordanAlgebrasComplexHermitianMatrices.inverseOf (n : ℕ) (K : Type*) [Field K]
    (x : Fin (n * n) → K) : Fin (n * n) → K :=
  let X := JordanAlgebrasComplexHermitianMatrices.toMatrix n K x
  fun c => JordanAlgebrasComplexHermitianMatrices.coord n K c (X.det.re⁻¹ • X.adjugate)

/-- The inverse `x⁻¹ := det(x)⁻¹ adj(x)` of a Hermitian matrix `x` in `H_n(F[i])`, the matrix
inverse, where `det(x)` is the real part of the determinant: its coordinates as rational functions
of the coordinates of `x` over a field `F`, the function `inverseOf` at the generic point. -/
noncomputable def hermitianMatrixJordanInverse (n : ℕ) (F : Type*) [Field F] :
    Fin (n * n) → StraightLine.Division.RatFun (n * n) F :=
  JordanAlgebrasComplexHermitianMatrices.inverseOf n _ (StraightLine.Division.vars (n * n) F)

end Catalogue
