import OpenTanuki.AlgebraicGroups.ProjectiveLinear

/-! The projective linear groups and their maps: O000852 (Projective linear groups), M002808
(Projective linear group multiplication), and M002809 (Projective linear group inverse).

The projective linear group `PGL_n` over a commutative ring `R` is the automorphism group of the
matrix algebra `M_n`, the closed subgroup of `GL_{n²}` of the matrices whose action on `M_n`
through the row-major flattening preserves the identity and products. A point is stored by the
`n⁴` entries of its `n² × n²` matrix in row-major order, with rows and columns indexed by the
pairs `(i, j)` of the matrix units ordered by rows. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial GroupTheory.Coordinates

universe u v

/-- The projective linear group `PGL_n` over a commutative ring `R`, the automorphism group of the
matrix algebra `M_n`, as an affine algebraic group of `n² × n²` matrices whose points over a
commutative `R`-algebra `S` are the automorphisms of the `S`-algebra `M_n(S)`. -/
noncomputable abbrev ProjectiveLinearGroups (n : ℕ) (R : Type u) [CommRing R] : MatrixAlgGroup.{u, v} R (n * n) :=
  MatrixAlgGroup.projectiveLinear.{u, v} R n

/-- The group law of `PGL_n`, the product of the `n² × n²` matrices of two automorphisms, on their
entries in row-major order. -/
noncomputable def projectiveLinearGroupMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n * (n * n)) → MvPolynomial (Fin (n * n * (n * n) + n * n * (n * n))) R :=
  glMulPoly (n * n) R

/-- The index of the entry of `φ` at row `(b, a)` and column `(j, i)`, for the entry of `φ⁻¹` at
row `(i, j)` and column `(a, b)`, all in the row-major flattening. -/
def projectiveLinearGroupInverseIndex (n : ℕ) (k : Fin (n * n * (n * n))) : Fin (n * n * (n * n)) :=
  let ij := finProdFinEquiv.symm (finProdFinEquiv.symm k).1
  let ab := finProdFinEquiv.symm (finProdFinEquiv.symm k).2
  finProdFinEquiv (finProdFinEquiv (ab.2, ab.1), finProdFinEquiv (ij.2, ij.1))

/-- The inverse in `PGL_n`, the linear map `(φ⁻¹)_{(i,j),(a,b)} := φ_{(b,a),(j,i)}` on the entries
of the `n² × n²` matrix in row-major order. -/
noncomputable def projectiveLinearGroupInverse (n : ℕ) (R : Type*) [CommRing R] :
    (Fin (n * n * (n * n)) → R) →ₗ[R] (Fin (n * n * (n * n)) → R) :=
  LinearMap.funLeft R R (projectiveLinearGroupInverseIndex n)

end Catalogue
