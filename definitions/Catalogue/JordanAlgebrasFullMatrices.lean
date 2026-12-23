import Catalogue.Support.JordanNonassociative

/-! The special Jordan algebras of full matrix algebras and their maps: O000229 (Special Jordan
algebras of full matrix algebras), M000479 (Jordan product of square matrices), M000722 (Full
matrix Jordan algebra squaring), M000723 (Full matrix Jordan algebra associator), M000725 (Full
matrix Jordan algebra triple product), and M000724 (Full matrix Jordan algebra quadratic
representation).

The algebra `M_n(F)^+` of `n × n` matrices with the product `X ∘ Y := (XY + YX) / 2` is given by
its structure constants in the basis of matrix units `E_ij` in lexicographic order of `(i, j)`:
the unit `E_{i+1, j+1}` has the index `n i + j`, which `finProdFinEquiv` writes as the pair
`(i, j)`. The record requires a field `F` of characteristic other than `2`, here an invertible `2`
(`[Invertible (2 : F)]`), and `1/2` is its inverse `⅟2`. Polynomial maps take as variables the
coordinates of their inputs in this basis, all coordinates of the first input and then those of
the second. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

namespace JordanAlgebrasFullMatrices

/-- The basis element with index `a` of `M_n(R)^+`, the matrix unit `E_{i+1, j+1}` for
`(i, j) := finProdFinEquiv.symm a`. -/
def basisMatrix (n : ℕ) (R : Type*) [CommRing R] (a : Fin (n * n)) : Matrix (Fin n) (Fin n) R :=
  Matrix.single (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 1

/-- The coordinate with index `c` of an `n × n` matrix `M`, its entry at
`(i, j) := finProdFinEquiv.symm c`. -/
def coord (n : ℕ) (R : Type*) [CommRing R] (c : Fin (n * n)) (M : Matrix (Fin n) (Fin n) R) : R :=
  M (finProdFinEquiv.symm c).1 (finProdFinEquiv.symm c).2

/-- The structure constants of `M_n(F)^+` in the basis of matrix units: the coordinates of
`E_a ∘ E_b = (E_a E_b + E_b E_a) / 2`. -/
def tensor (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] : Tensor (n * n) (n * n) (n * n) F :=
  fun a b c => coord n F c (⅟(2 : F) •
    (basisMatrix n F a * basisMatrix n F b + basisMatrix n F b * basisMatrix n F a))

end JordanAlgebrasFullMatrices

/-- The special Jordan algebra `M_n(F)^+` of the `n × n` matrices over a field `F` with the
symmetrized product `X ∘ Y := (XY + YX) / 2`. -/
abbrev JordanAlgebrasFullMatrices (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] : Type _ :=
  StructAlg F (JordanAlgebrasFullMatrices.tensor n F)

/-- The basis of matrix units `E_ij` of `M_n(F)^+`, in lexicographic order of `(i, j)`. -/
noncomputable def JordanAlgebrasFullMatrices.basis (n : ℕ) (F : Type*) [Field F]
    [Invertible (2 : F)] :
    Basis (Fin (n * n)) F (JordanAlgebrasFullMatrices n F) :=
  StructAlg.basis

/-- The Jordan product of `M_n(F)^+`, the bilinear map `(x, y) ↦ x ∘ y = (xy + yx) / 2`. -/
noncomputable def matrixJordanProduct (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    JordanAlgebrasFullMatrices n F →ₗ[F] JordanAlgebrasFullMatrices n F →ₗ[F]
      JordanAlgebrasFullMatrices n F :=
  LinearMap.mul F (JordanAlgebrasFullMatrices n F)

/-- Squaring in `M_n(F)^+`, `x ↦ x^2 := x ∘ x`, which is the matrix square `xx`: the coordinates of
`x^2` as polynomials in the coordinates of `x`. -/
noncomputable def matrixJordanSquaring (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    Fin (n * n) → MvPolynomial (Fin (n * n)) F :=
  diagonalPolynomial (JordanAlgebrasFullMatrices.basis n F) (JordanAlgebrasFullMatrices.basis n F)
    (LinearMap.mul F (JordanAlgebrasFullMatrices n F))

/-- The associator `(x, y, z) := (x ∘ y) ∘ z - x ∘ (y ∘ z)` of `M_n(F)^+`, a trilinear map. -/
noncomputable def matrixJordanAssociator (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    JordanAlgebrasFullMatrices n F →ₗ[F] JordanAlgebrasFullMatrices n F →ₗ[F]
      JordanAlgebrasFullMatrices n F →ₗ[F] JordanAlgebrasFullMatrices n F :=
  associatorMap F (JordanAlgebrasFullMatrices n F)

/-- The Jordan triple product `{x, y, z} := (x ∘ y) ∘ z + x ∘ (y ∘ z) - (x ∘ z) ∘ y` of
`M_n(F)^+`, which is `(xyz + zyx) / 2`, a trilinear map. -/
noncomputable def matrixJordanTripleProduct (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    JordanAlgebrasFullMatrices n F →ₗ[F] JordanAlgebrasFullMatrices n F →ₗ[F]
      JordanAlgebrasFullMatrices n F →ₗ[F] JordanAlgebrasFullMatrices n F :=
  jordanTripleMap F (JordanAlgebrasFullMatrices n F)

/-- The quadratic representation `U_x y := 2x ∘ (x ∘ y) - x^2 ∘ y` of `M_n(F)^+`, which is `xyx`:
the coordinates of `U_x y` as polynomials in the coordinates of `x` and then of `y`. -/
noncomputable def matrixJordanQuadraticRepresentation (n : ℕ) (F : Type*) [Field F]
    [Invertible (2 : F)] :
    Fin (n * n) → MvPolynomial (Fin (n * n + n * n)) F :=
  quadraticRepresentationPolynomial (JordanAlgebrasFullMatrices.basis n F)

end Catalogue
