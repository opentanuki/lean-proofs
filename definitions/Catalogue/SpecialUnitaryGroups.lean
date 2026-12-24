import Catalogue.UnitaryGroups

/-! The special unitary groups and their group law: O000860 (Special unitary groups) and M002824
(Special unitary group multiplication).

The special unitary group `SU(n)` is the real algebraic group of the points of `U(n)` whose complex
determinant `det(A + iB)` is `1` (the framework's `MatrixAlgGroup.specialUnitary n`). A point is
stored by the entries of `A` followed by those of `B`. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial Matrix GroupTheory.Coordinates

universe v

/-- The special unitary group `SU(n)`, the real algebraic group whose points over a commutative
`ℝ`-algebra `S` are the points `[[A, -B], [B, A]]` of `U(n)` with `det(A + iB) = 1`. -/
noncomputable abbrev SpecialUnitaryGroups (n : ℕ) : MatrixAlgGroup.{0, v} ℝ (n + n) :=
  MatrixAlgGroup.specialUnitary.{v} n

/-- The product `(A + iB)(C + iD) := (AC - BD) + i(AD + BC)` of points of `SU(n)` stored by their
real and imaginary parts. -/
noncomputable def specialUnitaryGroupMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n + n * n) → MvPolynomial (Fin ((n * n + n * n) + (n * n + n * n))) R :=
  unitaryGroupMultiplication n R

end Catalogue
