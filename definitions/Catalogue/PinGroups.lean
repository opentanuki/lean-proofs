import Catalogue.SpinGroups

/-! The pin groups and their maps: O000866 (Pin groups), M002834 (Pin group multiplication),
M002835 (Pin group inverse), and M002836 (Pin covering map).

For `p, q` and a commutative ring `R` in which `2` is invertible, the pin group `Pin(p, q)` is the
framework's `MatrixAlgGroup.pinGroup ε` for the signature of `Cl_{p,q}`: the matrices of left
multiplication by the elements `x` for which `x x̄` is a scalar `N(x)` with `N(x)² = 1` and the
twisted conjugation `v ↦ α(x) v x̄` maps vectors to vectors (`MatrixAlgGroup.IsPin`). An element is
stored by its coordinates in the basis of blades. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial

universe u v

/-- The pin group `Pin(p, q)` over a commutative ring `R` with `2` invertible, the matrices of left
multiplication by the elements `x` of `Cl_{p,q}` with `x x̄ = N(x)`, `N(x)² = 1`, whose twisted
conjugation maps vectors to vectors. -/
noncomputable abbrev PinGroups (p q : ℕ) (R : Type u) [CommRing R] [Invertible (2 : R)] :
    MatrixAlgGroup.{u, v} R (2 ^ (p + q)) :=
  MatrixAlgGroup.pinGroup.{u, v} (LieGroups.signature p q R) (LieGroups.isUnit_signature p q R)

/-- The group law of `Pin(p, q)`, the Clifford product `(x, y) ↦ xy` on the coordinates of `x` and
then of `y` in the basis of blades. -/
noncomputable def pinGroupMultiplication (p q : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ (p + q)) → MvPolynomial (Fin (2 ^ (p + q) + 2 ^ (p + q))) R :=
  LieGroups.cliffordProductPoly p q R

/-- The inverse in `Pin(p, q)`, `x ↦ N(x) x̄`, where `N(x)` is the coordinate of `x x̄` at `e_∅`, as
cubic polynomials in the coordinates of `x`. -/
noncomputable def pinGroupInverse (p q : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)] :
    Fin (2 ^ (p + q)) → MvPolynomial (Fin (2 ^ (p + q))) R :=
  fun k => MatrixAlgGroup.pinNormPoly (LieGroups.signature p q R) *
    cliffordConjugation p q (MvPolynomial (Fin (2 ^ (p + q))) R) (fun j => X j) k

/-- The covering map of `Pin(p, q)`, the matrix of the twisted adjoint action
`v ↦ N(x) α(x) v x̄` on vectors, its entries in row-major order as polynomials of degree `4` in the
coordinates of `x`. -/
noncomputable def pinCoveringMap (p q : ℕ) (R : Type*) [CommRing R] [Invertible (2 : R)] :
    Fin ((p + q) * (p + q)) → MvPolynomial (Fin (2 ^ (p + q))) R :=
  fun i => MatrixAlgGroup.pinNormPoly (LieGroups.signature p q R) *
    MatrixAlgGroup.twistedPoly (LieGroups.signature p q R) i

end Catalogue
