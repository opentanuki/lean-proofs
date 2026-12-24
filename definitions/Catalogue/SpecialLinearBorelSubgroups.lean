import OpenTanuki.AlgebraicGroups.TriangularLie
import Catalogue.BorelSubgroups

/-! The Borel subgroups of the special linear groups and their maps: O000873 (Borel subgroups of
special linear groups), M002851 (Multiplication in the Borel subgroup of SL_n), and M002852 (Inverse
in the Borel subgroup of SL_n).

The Borel subgroup of `SL_n` over a commutative ring `R` consists of the upper triangular matrices
of determinant `1` (the framework's `MatrixAlgGroup.borelSpecialLinear`). A point is stored by its
entries `u_ij`, `i ≤ j`, in row-major order, and its inverse is the adjugate. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial Matrix GroupTheory.Coordinates

universe u v

/-- The Borel subgroup of `SL_n` over a commutative ring `R`, whose points over a commutative
`R`-algebra `S` are the upper triangular `n × n` matrices over `S` of determinant `1`. -/
noncomputable abbrev SpecialLinearBorelSubgroups (n : ℕ) (R : Type u) [CommRing R] :
    MatrixAlgGroup.{u, v} R n :=
  MatrixAlgGroup.borelSpecialLinear.{u, v} (R := R) (n := n)

/-- The group law of the Borel subgroup of `SL_n`, `(U, V) ↦ UV`, on the entries on and above the
diagonal of `U` followed by those of `V`, in row-major order. -/
noncomputable def specialLinearBorelSubgroupMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * (n + 1) / 2) → MvPolynomial (Fin (n * (n + 1) / 2 + n * (n + 1) / 2)) R :=
  let U := LieGroups.upperVariables R (Fin.castAdd (n * (n + 1) / 2))
  let V := LieGroups.upperVariables R (Fin.natAdd (n * (n + 1) / 2))
  upperEntries n (U * V)

/-- The inverse in the Borel subgroup of `SL_n`, the adjugate `U ↦ adj(U)`, on the entries on and
above the diagonal in row-major order. -/
noncomputable def specialLinearBorelSubgroupInverse (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * (n + 1) / 2) → MvPolynomial (Fin (n * (n + 1) / 2)) R :=
  upperEntries n (LieGroups.upperVariables R (n := n) id).adjugate

end Catalogue
