import OpenTanuki.AlgebraicGroups.Classical
import OpenTanuki.AlgebraicGroups.Coordinates

/-! The general linear groups and their maps: O000850 (General linear groups), M002800 (General
linear group multiplication), M002801 (General linear group inverse), M002802 (General linear
group conjugation), M002803 (General linear group adjoint action), and M002804 (Adjoint
representation of the general linear group).

The general linear group `GL_n` over a commutative ring `R` is the affine algebraic group whose
points over a commutative `R`-algebra `S` are the invertible `n × n` matrices over `S`. A point
has the coordinates of its entries in row-major order followed by `δ := (det A)⁻¹`, the
coordinates `MatrixAlgGroup.coordinates`, in which the group law, the inverse, and conjugation are
polynomial maps (`MatrixAlgGroup.mulPoly`, `invPoly`, `conjPoly`, with their evaluation theorems
`aeval_mulPoly`, `aeval_invPoly`, and `aeval_conjPoly`). -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial Matrix GroupTheory.Coordinates

universe u v

/-- The general linear group `GL_n` over a commutative ring `R`, the affine algebraic group whose
points over a commutative `R`-algebra `S` are the invertible `n × n` matrices over `S`, with no
equation besides `δ det A = 1` for the inverse determinant `δ`. -/
abbrev GeneralLinearGroups (n : ℕ) (R : Type u) [CommRing R] : MatrixAlgGroup.{u, v} R n :=
  MatrixAlgGroup.generalLinear.{u, v} R n

/-- The group law of `GL_n`, `(A, δ)(B, δ') := (AB, δδ')`, on the entries of `A` in row-major
order followed by `δ = (det A)⁻¹`, and then those of `B` and `δ'`. -/
noncomputable def generalLinearGroupMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n + 1) → MvPolynomial (Fin ((n * n + 1) + (n * n + 1))) R :=
  MatrixAlgGroup.mulPoly R n

/-- The inverse in `GL_n`, `(A, δ)⁻¹ := (δ adj(A), det A)`, on the entries of `A` in row-major
order followed by `δ = (det A)⁻¹`. -/
noncomputable def generalLinearGroupInverse (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n + 1) → MvPolynomial (Fin (n * n + 1)) R :=
  MatrixAlgGroup.invPoly R n

/-- Conjugation in `GL_n`, `(A, δ)(B, δ')(A, δ)⁻¹ := (δ A B adj(A), δ')`, on the coordinates of the
conjugating point followed by those of the conjugated point. -/
noncomputable def generalLinearGroupConjugation (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n + 1) → MvPolynomial (Fin ((n * n + 1) + (n * n + 1))) R :=
  MatrixAlgGroup.conjPoly R n

/-- The adjoint action of `GL_n` on `gl_n(R)`, `((A, δ), X) ↦ A X A⁻¹ = δ A X adj(A)`, on the
coordinates of the point followed by the entries of `X` in row-major order, the coordinates of
`gl_n(R)` in its basis of matrix units. -/
noncomputable def generalLinearGroupAdjointAction (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n) → MvPolynomial (Fin ((n * n + 1) + n * n)) R :=
  MatrixAlgGroup.adjointPoly R n

/-- The adjoint representation `GL_n → PGL_n`, sending `(A, δ)` to the `n² × n²` matrix of
`X ↦ A X A⁻¹` in the basis of matrix units ordered by rows, with the entry
`A_ia (A⁻¹)_bj = δ A_ia adj(A)_bj` in row `(i, j)` and column `(a, b)`, flattened row-major. -/
noncomputable def generalLinearGroupAdjointRepresentation (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n * (n * n)) → MvPolynomial (Fin (n * n + 1)) R :=
  let A := matrixVariables R (n := n) (Fin.castSucc : Fin (n * n) → Fin (n * n + 1))
  let δ : MvPolynomial (Fin (n * n + 1)) R := X (Fin.last (n * n))
  vecOfMatrix (Matrix.of fun x y : Fin (n * n) =>
    A (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm y).1 *
      (δ * A.adjugate (finProdFinEquiv.symm y).2 (finProdFinEquiv.symm x).2))

end Catalogue
