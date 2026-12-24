import OpenTanuki.AlgebraicGroups.Triangular

/-! The Heisenberg groups and their maps: O000875 (Heisenberg groups), M002856 (Heisenberg group
multiplication), M002857 (Heisenberg group inverse), M002858 (Heisenberg group conjugation), and
M002859 (Heisenberg group adjoint action).

The Heisenberg group `H_{2m+1}` over a commutative ring `R` consists of the matrices
`[[1, xᵀ, z], [0, I, y], [0, 0, 1]]` of degree `m + 2` (the framework's
`MatrixAlgGroup.heisenberg R m`). A point is stored by its coordinates `x_1, …, x_m, y_1, …, y_m, z`,
the coordinate `heisenbergCoords` order of the framework, in which
`(x, y, z)(x', y', z') = (x + x', y + y', z + z' + x ⬝ᵥ y')`. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial Matrix GroupTheory.Coordinates

universe u v

/-- The Heisenberg group `H_{2m+1}` over a commutative ring `R`, whose points over a commutative
`R`-algebra `S` are the matrices `[[1, xᵀ, z], [0, I, y], [0, 0, 1]]` with `x, y ∈ Sᵐ`, `z ∈ S`. -/
noncomputable abbrev HeisenbergGroups (m : ℕ) (R : Type u) [CommRing R] : MatrixAlgGroup.{u, v} R (m + 2) :=
  MatrixAlgGroup.heisenberg.{u, v} R m

/-- The coordinates `x`, `y`, and `z` of a point of `H_{2m+1}` selected by `label`. -/
noncomputable def LieGroups.heisenbergParts (R : Type*) [CommRing R] {m N : ℕ}
    (label : Fin (m + m + 1) → Fin N) :
    (Fin m → MvPolynomial (Fin N) R) × (Fin m → MvPolynomial (Fin N) R) × MvPolynomial (Fin N) R :=
  (fun i => X (label (Fin.castSucc (Fin.castAdd m i))),
    fun i => X (label (Fin.castSucc (Fin.natAdd m i))), X (label (Fin.last _)))

/-- The coordinates `(x, y, z)` of a point of `H_{2m+1}`, the vectors `x` and `y` followed by `z`. -/
def LieGroups.heisenbergVector {A : Type*} {m : ℕ} (x y : Fin m → A) (z : A) : Fin (m + m + 1) → A :=
  Fin.lastCases z (Fin.append x y)

/-- The group law of `H_{2m+1}`, `(x, y, z)(x', y', z') := (x + x', y + y', z + z' + x ⬝ᵥ y')`. -/
noncomputable def heisenbergGroupMultiplication (m : ℕ) (R : Type*) [CommRing R] :
    Fin (m + m + 1) → MvPolynomial (Fin ((m + m + 1) + (m + m + 1))) R :=
  let a := LieGroups.heisenbergParts R (Fin.castAdd (m + m + 1))
  let b := LieGroups.heisenbergParts R (Fin.natAdd (m + m + 1))
  LieGroups.heisenbergVector (a.1 + b.1) (a.2.1 + b.2.1) (a.2.2 + b.2.2 + a.1 ⬝ᵥ b.2.1)

/-- The inverse in `H_{2m+1}`, `(x, y, z)⁻¹ := (-x, -y, -z + x ⬝ᵥ y)`. -/
noncomputable def heisenbergGroupInverse (m : ℕ) (R : Type*) [CommRing R] :
    Fin (m + m + 1) → MvPolynomial (Fin (m + m + 1)) R :=
  let a := LieGroups.heisenbergParts R (m := m) id
  LieGroups.heisenbergVector (-a.1) (-a.2.1) (-a.2.2 + a.1 ⬝ᵥ a.2.1)

/-- Conjugation in `H_{2m+1}`, `(x, y, z)(x', y', z')(x, y, z)⁻¹ := (x', y', z' + x ⬝ᵥ y' - x' ⬝ᵥ y)`,
on the coordinates of the conjugating point followed by those of the conjugated point. -/
noncomputable def heisenbergGroupConjugation (m : ℕ) (R : Type*) [CommRing R] :
    Fin (m + m + 1) → MvPolynomial (Fin ((m + m + 1) + (m + m + 1))) R :=
  let a := LieGroups.heisenbergParts R (Fin.castAdd (m + m + 1))
  let b := LieGroups.heisenbergParts R (Fin.natAdd (m + m + 1))
  LieGroups.heisenbergVector b.1 b.2.1 (b.2.2 + a.1 ⬝ᵥ b.2.1 - b.1 ⬝ᵥ a.2.1)

/-- The adjoint action of `H_{2m+1}` on `h_{2m+1}`,
`((x, y, z), (ξ, υ, ζ)) ↦ (ξ, υ, ζ + x ⬝ᵥ υ - ξ ⬝ᵥ y)`, on the coordinates of the point followed by
those of the Lie algebra element in the basis `x_1, …, x_m, y_1, …, y_m, z`. -/
noncomputable def heisenbergGroupAdjointAction (m : ℕ) (R : Type*) [CommRing R] :
    Fin (m + m + 1) → MvPolynomial (Fin ((m + m + 1) + (m + m + 1))) R :=
  heisenbergGroupConjugation m R

end Catalogue
