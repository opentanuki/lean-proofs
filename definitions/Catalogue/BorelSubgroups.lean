import OpenTanuki.AlgebraicGroups.Triangular
import Catalogue.Support.Matrices

/-! The Borel subgroups and their maps: O000872 (Borel subgroups), M002849 (Borel subgroup
multiplication), and M002850 (Borel subgroup inverse).

The Borel subgroup `B_n` of `GL_n` over a commutative ring `R` consists of the invertible upper
triangular matrices (the framework's `MatrixAlgGroup.borel R n`). A point is stored by its entries
`u_ij`, `i ≤ j`, in row-major order (the catalogue's `upperCoord` order), followed by
`δ = (u_11 ⋯ u_nn)⁻¹`, so that the group law and the inverse are polynomial. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial Matrix GroupTheory.Coordinates

universe u v

/-- The Borel subgroup `B_n` over a commutative ring `R`, whose points over a commutative
`R`-algebra `S` are the invertible upper triangular `n × n` matrices over `S`. -/
noncomputable abbrev BorelSubgroups (n : ℕ) (R : Type u) [CommRing R] : MatrixAlgGroup.{u, v} R n :=
  MatrixAlgGroup.borel.{u, v} R n

/-- The upper triangular matrix of variables whose entries on and above the diagonal are selected
by `label`. -/
noncomputable def LieGroups.upperVariables (R : Type*) [CommRing R] {n N : ℕ}
    (label : Fin (n * (n + 1) / 2) → Fin N) : Matrix (Fin n) (Fin n) (MvPolynomial (Fin N) R) :=
  upperOfCoords n fun a => X (label a)

/-- The group law of `B_n`, `(U, δ)(V, δ') := (UV, δδ')`, on the coordinates of the first point
followed by those of the second. -/
noncomputable def borelSubgroupMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * (n + 1) / 2 + 1) →
      MvPolynomial (Fin ((n * (n + 1) / 2 + 1) + (n * (n + 1) / 2 + 1))) R :=
  let d := n * (n + 1) / 2 + 1
  let U := LieGroups.upperVariables R (Fin.castAdd d ∘ Fin.castSucc)
  let V := LieGroups.upperVariables R (Fin.natAdd d ∘ Fin.castSucc)
  Fin.lastCases (X ((Fin.last _).castAdd d) * X ((Fin.last _).natAdd d)) (upperEntries n (U * V))

/-- The inverse in `B_n`, `(U, δ)⁻¹ := (δ adj(U), u_11 ⋯ u_nn)`, on the coordinates of the point. -/
noncomputable def borelSubgroupInverse (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * (n + 1) / 2 + 1) → MvPolynomial (Fin (n * (n + 1) / 2 + 1)) R :=
  let U := LieGroups.upperVariables R (n := n) Fin.castSucc
  let δ : MvPolynomial (Fin (n * (n + 1) / 2 + 1)) R := X (Fin.last _)
  Fin.lastCases (∏ i, U i i) (upperEntries n (δ • U.adjugate))

end Catalogue
