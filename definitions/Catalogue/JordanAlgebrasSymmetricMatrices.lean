import Catalogue.Support.JordanNonassociative

/-! The Jordan algebras of symmetric matrices and their maps: O000228 (Jordan algebras of
symmetric matrices), M000478 (Jordan product of symmetric matrices), M000718 (Symmetric matrix
Jordan algebra squaring), M000719 (Symmetric matrix Jordan algebra associator), M000721 (Symmetric
matrix Jordan algebra triple product), M000720 (Symmetric matrix Jordan algebra quadratic
representation), M001554 (Symmetric matrix Jordan algebra trace), M001555 (Symmetric matrix Jordan
algebra determinant), and M001556 (Symmetric matrix Jordan algebra inverse).

The algebra `Sym_n(F)^+` of symmetric `n × n` matrices with the product `X ∘ Y := (XY + YX) / 2`
is given by its structure constants in the basis `E_11, …, E_nn` followed by `E_ij + E_ji` for
`i < j` in lexicographic order, the positions of `hermitianPosition` with the single unit `1`.
The coordinates of a symmetric matrix in this basis are its entries on and above the diagonal,
in the same order, and `toMatrix` gives the symmetric matrix with given coordinates over every
commutative ring. The record requires a field `F` of characteristic other than `2`, here an
invertible `2` (`[Invertible (2 : F)]`), and `1/2` is its inverse `⅟2`. Polynomial and rational
maps take as variables the coordinates of their inputs in this basis, all coordinates of the first
input and then those of the second; the inverse is a rational map over a field, the function
`inverseOf` at the generic point. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

namespace JordanAlgebrasSymmetricMatrices

/-- The basis element with index `a` of `Sym_n(R)^+`: `E_ii` for `a = i < n`, and `E_ij + E_ji` for
the `(a - n)`-th pair `i < j`. -/
def basisMatrix (n : ℕ) (R : Type*) [CommRing R] (a : ℕ) : Matrix (Fin n) (Fin n) R :=
  hermitianBasisMatrix n (fun _ => 1) id a

/-- The coordinate with index `c` of a symmetric matrix `M`: its entry `M_ii` for `c = i < n`, and
its entry `M_ij` for the `(c - n)`-th pair `i < j`. -/
def coord (n : ℕ) (R : Type*) [CommRing R] (c : ℕ) (M : Matrix (Fin n) (Fin n) R) : R :=
  hermitianCoord n (fun _ r => r) c M

/-- The symmetric matrix `∑ a, x a • E_a` with coordinates `x` in the basis of `Sym_n(R)^+`, over a
commutative ring `R`. -/
noncomputable def toMatrix (n : ℕ) (R : Type*) [CommRing R] :
    (Fin (n * (n + 1) / 2) → R) →ₗ[R] Matrix (Fin n) (Fin n) R :=
  Fintype.linearCombination R fun a => basisMatrix n R a

/-- The structure constants of `Sym_n(F)^+` in its basis: the coordinates of
`E_a ∘ E_b = (E_a E_b + E_b E_a) / 2`. -/
def tensor (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    Tensor (n * (n + 1) / 2) (n * (n + 1) / 2) (n * (n + 1) / 2) F :=
  fun a b c => coord n F c (⅟(2 : F) •
    (basisMatrix n F a * basisMatrix n F b + basisMatrix n F b * basisMatrix n F a))

end JordanAlgebrasSymmetricMatrices

/-- The Jordan algebra `Sym_n(F)^+` of the symmetric `n × n` matrices over a field `F` with the
symmetrized product `X ∘ Y := (XY + YX) / 2`. -/
abbrev JordanAlgebrasSymmetricMatrices (n : ℕ) (F : Type*) [Field F]
    [Invertible (2 : F)] : Type _ :=
  StructAlg F (JordanAlgebrasSymmetricMatrices.tensor n F)

/-- The basis `E_11, …, E_nn`, then `E_ij + E_ji` for `i < j` in lexicographic order, of
`Sym_n(F)^+`. -/
noncomputable def JordanAlgebrasSymmetricMatrices.basis (n : ℕ) (F : Type*) [Field F]
    [Invertible (2 : F)] :
    Basis (Fin (n * (n + 1) / 2)) F (JordanAlgebrasSymmetricMatrices n F) :=
  StructAlg.basis

/-- The Jordan product of `Sym_n(F)^+`, the bilinear map `(x, y) ↦ x ∘ y = (xy + yx) / 2`. -/
noncomputable def symmetricMatrixJordanProduct (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    JordanAlgebrasSymmetricMatrices n F →ₗ[F] JordanAlgebrasSymmetricMatrices n F →ₗ[F]
      JordanAlgebrasSymmetricMatrices n F :=
  LinearMap.mul F (JordanAlgebrasSymmetricMatrices n F)

/-- Squaring in `Sym_n(F)^+`, `x ↦ x^2 := x ∘ x`, which is the matrix square `xx`: the coordinates
of `x^2` as polynomials in the coordinates of `x`. -/
noncomputable def symmetricMatrixJordanSquaring (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    Fin (n * (n + 1) / 2) → MvPolynomial (Fin (n * (n + 1) / 2)) F :=
  diagonalPolynomial (JordanAlgebrasSymmetricMatrices.basis n F)
    (JordanAlgebrasSymmetricMatrices.basis n F)
    (LinearMap.mul F (JordanAlgebrasSymmetricMatrices n F))

/-- The associator `(x, y, z) := (x ∘ y) ∘ z - x ∘ (y ∘ z)` of `Sym_n(F)^+`, a trilinear map. -/
noncomputable def symmetricMatrixJordanAssociator (n : ℕ) (F : Type*) [Field F]
    [Invertible (2 : F)] :
    JordanAlgebrasSymmetricMatrices n F →ₗ[F] JordanAlgebrasSymmetricMatrices n F →ₗ[F]
      JordanAlgebrasSymmetricMatrices n F →ₗ[F] JordanAlgebrasSymmetricMatrices n F :=
  associatorMap F (JordanAlgebrasSymmetricMatrices n F)

/-- The Jordan triple product `{x, y, z} := (x ∘ y) ∘ z + x ∘ (y ∘ z) - (x ∘ z) ∘ y` of
`Sym_n(F)^+`, which is `(xyz + zyx) / 2`, a trilinear map. -/
noncomputable def symmetricMatrixJordanTripleProduct (n : ℕ) (F : Type*) [Field F]
    [Invertible (2 : F)] :
    JordanAlgebrasSymmetricMatrices n F →ₗ[F] JordanAlgebrasSymmetricMatrices n F →ₗ[F]
      JordanAlgebrasSymmetricMatrices n F →ₗ[F] JordanAlgebrasSymmetricMatrices n F :=
  jordanTripleMap F (JordanAlgebrasSymmetricMatrices n F)

/-- The quadratic representation `U_x y := 2x ∘ (x ∘ y) - x^2 ∘ y` of `Sym_n(F)^+`, which is `xyx`:
the coordinates of `U_x y` as polynomials in the coordinates of `x` and then of `y`. -/
noncomputable def symmetricMatrixJordanQuadraticRepresentation (n : ℕ) (F : Type*) [Field F]
    [Invertible (2 : F)] :
    Fin (n * (n + 1) / 2) → MvPolynomial (Fin (n * (n + 1) / 2 + n * (n + 1) / 2)) F :=
  quadraticRepresentationPolynomial (JordanAlgebrasSymmetricMatrices.basis n F)

/-- The trace `tr(x) := ∑ i, x_ii` of a symmetric matrix `x` in `Sym_n(F)^+`, the sum of its
diagonal entries, as a vector with one coordinate. -/
noncomputable def symmetricMatrixJordanTrace (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    JordanAlgebrasSymmetricMatrices n F →ₗ[F] (Fin 1 → F) :=
  LinearMap.pi fun _ => Matrix.traceLinearMap (Fin n) F F ∘ₗ
    JordanAlgebrasSymmetricMatrices.toMatrix n F ∘ₗ StructAlg.equivFun.toLinearMap

/-- The determinant `det(x) := ∑_π sgn(π) ∏ i, x_{iπ(i)}` of a symmetric matrix `x` in
`Sym_n(F)^+`, as a polynomial in the coordinates of `x`. -/
noncomputable def symmetricMatrixJordanDeterminant (n : ℕ) (F : Type*) [Field F]
    [Invertible (2 : F)] :
    Fin 1 → MvPolynomial (Fin (n * (n + 1) / 2)) F :=
  fun _ => (JordanAlgebrasSymmetricMatrices.toMatrix n (MvPolynomial (Fin (n * (n + 1) / 2)) F)
    fun a => X a).det

/-- The coordinates of the inverse `det(X)⁻¹ adj(X)` of the symmetric matrix `X` with coordinates
`x`
over a field `K`. -/
noncomputable def JordanAlgebrasSymmetricMatrices.inverseOf (n : ℕ) (K : Type*) [Field K]
    (x : Fin (n * (n + 1) / 2) → K) : Fin (n * (n + 1) / 2) → K :=
  let X := JordanAlgebrasSymmetricMatrices.toMatrix n K x
  fun c => JordanAlgebrasSymmetricMatrices.coord n K c (X.det⁻¹ • X.adjugate)

/-- The inverse `x⁻¹ := det(x)⁻¹ adj(x)` of a symmetric matrix `x` in `Sym_n(F)^+`, the matrix
inverse: its coordinates as rational functions of the coordinates of `x` over a field `F`, the
function `inverseOf` at the generic point. -/
noncomputable def symmetricMatrixJordanInverse (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    Fin (n * (n + 1) / 2) → StraightLine.Division.RatFun (n * (n + 1) / 2) F :=
  JordanAlgebrasSymmetricMatrices.inverseOf n _ (StraightLine.Division.vars (n * (n + 1) / 2) F)

end Catalogue
