import Catalogue.Support.CliffordLie

/-! The commutator of the Clifford algebras `Cl_{p,q}(R)`: M000692 (Clifford commutator). -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The commutator `z := xy - yx` of `Cl_{p,q}(R)`, as a bilinear map. -/
noncomputable def cliffordCommutator (p q : ℕ) (R : Type*) [CommRing R] :
    CliffordAlgebras p q R →ₗ[R] CliffordAlgebras p q R →ₗ[R] CliffordAlgebras p q R :=
  LinearMap.mul R (CliffordAlgebras p q R) - (LinearMap.mul R (CliffordAlgebras p q R)).flip

/-- The commutator map takes `x` and `y` to `xy - yx`. -/
theorem cliffordCommutator_apply {p q : ℕ} {R : Type*} [CommRing R] (x y : CliffordAlgebras p q R) :
    cliffordCommutator p q R x y = x * y - y * x := rfl

end Catalogue
