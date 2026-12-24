import OpenTanuki.AlgebraicGroups.Classical

/-! The special orthogonal groups and their maps: O000854 (Special orthogonal groups), M002813
(Special orthogonal group multiplication), and M002814 (Cayley transform).

The special orthogonal group `SO_n` over a commutative ring `R` is the affine algebraic group whose
points over a commutative `R`-algebra `S` are the `n × n` matrices `A` over `S` with `Aᵀ A = 1` and
`det A = 1`, the intersection of the orthogonal group with the special linear group. The Cayley
transform `X ↦ (1 - X)(1 + X)⁻¹` is the framework's rational map `cayleyRat`, which by
`cayleyRat_spec` evaluates to the Cayley transform wherever `det(1 + X) ≠ 0`. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial GroupTheory.Coordinates

universe u v

/-- The special orthogonal group `SO_n` over a commutative ring `R`, the affine algebraic group whose
points over a commutative `R`-algebra `S` are the `n × n` matrices `A` over `S` with `Aᵀ A = 1` and
`det A = 1`. -/
noncomputable abbrev SpecialOrthogonalGroups (n : ℕ) (R : Type u) [CommRing R] : MatrixAlgGroup.{u, v} R n :=
  MatrixAlgGroup.specialFormIsometry.{u, v} (1 : Matrix (Fin n) (Fin n) R)

/-- The group law of `SO_n`, the matrix product `(A, B) ↦ AB` on the entries of `A` and then of
`B`, each in row-major order. -/
noncomputable def specialOrthogonalGroupMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n) → MvPolynomial (Fin (n * n + n * n)) R :=
  glMulPoly n R

/-- The Cayley transform `X ↦ (1 - X)(1 + X)⁻¹` of `n × n` matrices over a field `F`, with
numerator `(1 - X) adj(1 + X)` and denominator `det(1 + X)`, on the entries of `X` in row-major
order. -/
noncomputable def cayleyTransform (n : ℕ) (F : Type*) [Field F] :
    Fin (n * n) → StraightLine.Division.RatFun (n * n) F :=
  MatrixAlgGroup.cayleyRat n F

end Catalogue
