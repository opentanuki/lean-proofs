import OpenTanuki.AlgebraicGroups.Spin
import Catalogue.CliffordAlgebras
import Catalogue.Maps.CliffordConjugation

/-! The spin groups and their maps: O000865 (Spin groups), M002831 (Spin group multiplication),
M002832 (Spin group inverse), and M002833 (Spin covering map).

For `p, q` and a commutative ring `R` in which `2` is invertible, the spin group `Spin(p, q)` is the
framework's `MatrixAlgGroup.spinGroup ε` for the signature `ε_i = 1` for `i < p` and `ε_i = -1`
otherwise, whose Clifford algebra is the catalogue's `Cl_{p,q}(R)` (`CliffordAlgebras.tensor_eq_blade`):
the matrices of left multiplication by the even elements `x` of the Clifford group with `x x̄ = 1`.
An element is stored by its coordinates `x` in the basis of blades of `Cl_{p,q}(R)`, the first
column of its matrix. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial

universe u v

/-- The signature of `Cl_{p,q}`: `ε_i = 1` for the first `p` generators and `ε_i = -1` for the
others. -/
def LieGroups.signature (p q : ℕ) (R : Type*) [CommRing R] : Fin (p + q) → R :=
  fun i => if p ≤ (i : ℕ) then -1 else 1

theorem LieGroups.isUnit_signature (p q : ℕ) (R : Type*) [CommRing R] (i : Fin (p + q)) :
    IsUnit (LieGroups.signature p q R i) := by
  unfold LieGroups.signature
  split_ifs
  · exact isUnit_one.neg
  · exact isUnit_one

/-- The spin group `Spin(p, q)` over a commutative ring `R` with `2` invertible, the matrices of
left multiplication by the even elements `x` of `Cl_{p,q}` with `x x̄ = 1` whose conjugation
`v ↦ x v x̄` maps vectors to vectors. -/
noncomputable abbrev SpinGroups (p q : ℕ) (R : Type u) [CommRing R] [Invertible (2 : R)] :
    MatrixAlgGroup.{u, v} R (2 ^ (p + q)) :=
  MatrixAlgGroup.spinGroup.{u, v} (LieGroups.signature p q R) (LieGroups.isUnit_signature p q R)

/-- The Clifford product of `Cl_{p,q}(R)` in the basis of blades, as quadratic polynomials in the
coordinates of the first factor followed by those of the second. -/
noncomputable def LieGroups.cliffordProductPoly (p q : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ (p + q)) → MvPolynomial (Fin (2 ^ (p + q) + 2 ^ (p + q))) R :=
  fun k => ∑ i, ∑ j, C (CliffordAlgebras.tensor p q R i j k) * X (Fin.castAdd _ i) * X (Fin.natAdd _ j)

/-- The group law of `Spin(p, q)`, the Clifford product `(x, y) ↦ xy` on the coordinates of `x`
and then of `y` in the basis of blades. -/
noncomputable def spinGroupMultiplication (p q : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ (p + q)) → MvPolynomial (Fin (2 ^ (p + q) + 2 ^ (p + q))) R :=
  LieGroups.cliffordProductPoly p q R

/-- The inverse in `Spin(p, q)`, the Clifford conjugation `x ↦ x̄` of `Cl_{p,q}(R)`, which multiplies
each blade `e_A` by `(-1)^(|A|(|A|+1)/2)`. -/
noncomputable def spinGroupInverse (p q : ℕ) (R : Type*) [CommRing R] :
    CliffordAlgebras p q R →ₗ[R] CliffordAlgebras p q R :=
  cliffordConjugation p q R

/-- The covering map of `Spin(p, q)` onto the special orthogonal group of the signature form, the
matrix of `v ↦ α(x) v x̄` on vectors (which is `v ↦ x v x̄` for the even elements of the group), its
entries in row-major order as quadratic polynomials in the coordinates of `x`. -/
noncomputable def spinCoveringMap (p q : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)] :
    Fin ((p + q) * (p + q)) → MvPolynomial (Fin (2 ^ (p + q))) R :=
  MatrixAlgGroup.twistedPoly (LieGroups.signature p q R)

end Catalogue
