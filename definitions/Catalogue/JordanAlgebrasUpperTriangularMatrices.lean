import Catalogue.Support.JordanNonassociative

/-! The Jordan algebras of upper triangular matrices and their maps: O000233 (Jordan algebras of
upper triangular matrices), M000483 (Jordan product of upper triangular matrices), M000738 (Upper
triangular matrix Jordan algebra squaring), M000739 (Upper triangular matrix Jordan algebra
associator), M000741 (Upper triangular matrix Jordan algebra triple product), and M000740 (Upper
triangular matrix Jordan algebra quadratic representation).

The algebra `T_n(F)^+` of upper triangular `n × n` matrices with the product
`X ∘ Y := (XY + YX) / 2` is given by its structure constants in the basis of matrix units `E_ij`,
`i ≤ j`, in lexicographic order of `(i, j)`, the list `positions n` with rows and columns numbered
from `0`. The record requires a field `F` of characteristic other than `2`, here an invertible `2`
(`[Invertible (2 : F)]`), and `1/2` is its inverse `⅟2`. Polynomial maps take as variables the
coordinates of their inputs in this basis, all coordinates of the first input and then those of
the second. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

namespace JordanAlgebrasUpperTriangularMatrices

/-- The positions `(i, j)` with `i ≤ j < n` of an upper triangular matrix, in lexicographic
order. -/
def positions (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i => ((List.range n).filter (i ≤ ·)).map fun j => (i, j)

/-- The basis element with index `a` of `T_n(R)^+`, the matrix unit `E_ij` for the `a`-th position
`(i, j)` of `positions n`. -/
def basisMatrix (n : ℕ) (R : Type*) [CommRing R] (a : ℕ) : Matrix (Fin n) (Fin n) R :=
  fun i j => if ((i : ℕ), (j : ℕ)) = (positions n).getD a (0, 0) then 1 else 0

/-- The coordinate with index `c` of an upper triangular matrix `M`, its entry at the `c`-th
position of `positions n`. -/
def coord (n : ℕ) (R : Type*) [CommRing R] (c : ℕ) (M : Matrix (Fin n) (Fin n) R) : R :=
  ∑ i : Fin n, ∑ j : Fin n, if ((i : ℕ), (j : ℕ)) = (positions n).getD c (0, 0) then M i j else 0

/-- The structure constants of `T_n(F)^+` in the basis of matrix units: the coordinates of
`E_a ∘ E_b = (E_a E_b + E_b E_a) / 2`. -/
def tensor (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    Tensor (n * (n + 1) / 2) (n * (n + 1) / 2) (n * (n + 1) / 2) F :=
  fun a b c => coord n F c (⅟(2 : F) •
    (basisMatrix n F a * basisMatrix n F b + basisMatrix n F b * basisMatrix n F a))

end JordanAlgebrasUpperTriangularMatrices

/-- The Jordan algebra `T_n(F)^+` of the upper triangular `n × n` matrices over a field `F` with
the symmetrized product `X ∘ Y := (XY + YX) / 2`. -/
abbrev JordanAlgebrasUpperTriangularMatrices (n : ℕ) (F : Type*) [Field F]
    [Invertible (2 : F)] : Type _ :=
  StructAlg F (JordanAlgebrasUpperTriangularMatrices.tensor n F)

/-- The basis of matrix units `E_ij`, `i ≤ j`, of `T_n(F)^+`, in lexicographic order of `(i, j)`. -/
noncomputable def JordanAlgebrasUpperTriangularMatrices.basis (n : ℕ) (F : Type*) [Field F]
    [Invertible (2 : F)] :
    Basis (Fin (n * (n + 1) / 2)) F (JordanAlgebrasUpperTriangularMatrices n F) :=
  StructAlg.basis

/-- The Jordan product of `T_n(F)^+`, the bilinear map `(x, y) ↦ x ∘ y = (xy + yx) / 2`. -/
noncomputable def triangularJordanProduct (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    JordanAlgebrasUpperTriangularMatrices n F →ₗ[F] JordanAlgebrasUpperTriangularMatrices n F →ₗ[F]
      JordanAlgebrasUpperTriangularMatrices n F :=
  LinearMap.mul F (JordanAlgebrasUpperTriangularMatrices n F)

/-- Squaring in `T_n(F)^+`, `x ↦ x^2 := x ∘ x`, which is the matrix square `xx`: the coordinates of
`x^2` as polynomials in the coordinates of `x`. -/
noncomputable def triangularJordanSquaring (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    Fin (n * (n + 1) / 2) → MvPolynomial (Fin (n * (n + 1) / 2)) F :=
  diagonalPolynomial (JordanAlgebrasUpperTriangularMatrices.basis n F)
    (JordanAlgebrasUpperTriangularMatrices.basis n F)
    (LinearMap.mul F (JordanAlgebrasUpperTriangularMatrices n F))

/-- The associator `(x, y, z) := (x ∘ y) ∘ z - x ∘ (y ∘ z)` of `T_n(F)^+`, a trilinear map. -/
noncomputable def triangularJordanAssociator (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    JordanAlgebrasUpperTriangularMatrices n F →ₗ[F] JordanAlgebrasUpperTriangularMatrices n F →ₗ[F]
      JordanAlgebrasUpperTriangularMatrices n F →ₗ[F] JordanAlgebrasUpperTriangularMatrices n F :=
  associatorMap F (JordanAlgebrasUpperTriangularMatrices n F)

/-- The Jordan triple product `{x, y, z} := (x ∘ y) ∘ z + x ∘ (y ∘ z) - (x ∘ z) ∘ y` of
`T_n(F)^+`, which is `(xyz + zyx) / 2`, a trilinear map. -/
noncomputable def triangularJordanTripleProduct (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    JordanAlgebrasUpperTriangularMatrices n F →ₗ[F] JordanAlgebrasUpperTriangularMatrices n F →ₗ[F]
      JordanAlgebrasUpperTriangularMatrices n F →ₗ[F] JordanAlgebrasUpperTriangularMatrices n F :=
  jordanTripleMap F (JordanAlgebrasUpperTriangularMatrices n F)

/-- The quadratic representation `U_x y := 2x ∘ (x ∘ y) - x^2 ∘ y` of `T_n(F)^+`, which is `xyx`:
the coordinates of `U_x y` as polynomials in the coordinates of `x` and then of `y`. -/
noncomputable def triangularJordanQuadraticRepresentation (n : ℕ) (F : Type*) [Field F]
    [Invertible (2 : F)] :
    Fin (n * (n + 1) / 2) → MvPolynomial (Fin (n * (n + 1) / 2 + n * (n + 1) / 2)) F :=
  quadraticRepresentationPolynomial (JordanAlgebrasUpperTriangularMatrices.basis n F)

end Catalogue
