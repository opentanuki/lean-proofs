import OpenTanuki.AlgebraicGroups.Triangular
import Catalogue.Support.Matrices

/-! The unitriangular groups and their maps: O000874 (Unitriangular groups), M002853 (Unitriangular
group multiplication), M002854 (Unitriangular group inverse), and M002855 (Unitriangular group
conjugation).

The unitriangular group `UT_n` over a commutative ring `R` consists of the matrices `I + N` with `N`
strictly upper triangular (the framework's `MatrixAlgGroup.unipotent R n`). A point is stored by the
entries `N_ij`, `i < j`, in lexicographic order of `(i, j)` (the catalogue's `strictCoord` order). -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial Matrix GroupTheory.Coordinates

universe u v

/-- The unitriangular group `UT_n` over a commutative ring `R`, whose points over a commutative
`R`-algebra `S` are the matrices `I + N` with `N` strictly upper triangular over `S`. -/
noncomputable abbrev UnitriangularGroups (n : ℕ) (R : Type u) [CommRing R] : MatrixAlgGroup.{u, v} R n :=
  MatrixAlgGroup.unipotent.{u, v} R n

/-- The strictly upper triangular matrix with the entries `x` above the diagonal in lexicographic
order. -/
def LieGroups.strictOfCoords {A : Type*} [Zero A] (n : ℕ) (x : Fin (n * (n - 1) / 2) → A) :
    Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => if h : i < j then x (strictCoord n i j h) else 0

/-- The entries above the diagonal of an `n × n` matrix, in lexicographic order of `(i, j)`. -/
def LieGroups.strictEntries {A : Type*} (n : ℕ) (M : Matrix (Fin n) (Fin n) A) :
    Fin (n * (n - 1) / 2) → A :=
  fun o => M ((MatrixShape.skew.positions n n).get (Fin.cast (MatrixShape.dim_skew n).symm o)).1
    ((MatrixShape.skew.positions n n).get (Fin.cast (MatrixShape.dim_skew n).symm o)).2

/-- The group law of `UT_n`, `(I + N)(I + M) = I + (N + M + NM)`, on the coordinates of `N` followed
by those of `M`. -/
noncomputable def unitriangularGroupMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * (n - 1) / 2) → MvPolynomial (Fin (n * (n - 1) / 2 + n * (n - 1) / 2)) R :=
  let N := LieGroups.strictOfCoords n fun a => X (Fin.castAdd (n * (n - 1) / 2) a)
  let M := LieGroups.strictOfCoords n fun a => X (Fin.natAdd (n * (n - 1) / 2) a)
  LieGroups.strictEntries n (N + M + N * M)

/-- The inverse in `UT_n`, `(I + N)⁻¹ - I = ∑_{k=1}^{n-1} (-N)^k`, on the coordinates of `N`. -/
noncomputable def unitriangularGroupInverse (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * (n - 1) / 2) → MvPolynomial (Fin (n * (n - 1) / 2)) R :=
  let N := LieGroups.strictOfCoords n fun a => (X a : MvPolynomial (Fin (n * (n - 1) / 2)) R)
  LieGroups.strictEntries n (∑ k ∈ Finset.Ico 1 n, (-N) ^ k)

/-- Conjugation in `UT_n`, `(I + N)(I + M)(I + N)⁻¹ - I = (I + N) M (I + ∑_{k=1}^{n-1} (-N)^k)`, on
the coordinates of `N` followed by those of `M`. -/
noncomputable def unitriangularGroupConjugation (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * (n - 1) / 2) → MvPolynomial (Fin (n * (n - 1) / 2 + n * (n - 1) / 2)) R :=
  let N := LieGroups.strictOfCoords n fun a => X (Fin.castAdd (n * (n - 1) / 2) a)
  let M := LieGroups.strictOfCoords n fun a => X (Fin.natAdd (n * (n - 1) / 2) a)
  LieGroups.strictEntries n ((1 + N) * M * (1 + ∑ k ∈ Finset.Ico 1 n, (-N) ^ k))

end Catalogue
