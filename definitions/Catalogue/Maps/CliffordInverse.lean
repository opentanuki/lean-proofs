import Catalogue.Support.CliffordLie

/-! The inverse in the Clifford algebras `Cl_{p,q}(F)` over a field: M001605 (Clifford inverse). -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The inverse `x⁻¹ := L_x⁻¹ u` in `Cl_{p,q}(F)` over a field `F`, where `L_x` is the matrix of
left multiplication by `x` in the basis of blades and `u` the coordinate vector of `1`: its
coordinates as rational functions of the coordinates of `x`. -/
noncomputable def cliffordInverse (p q : ℕ) (F : Type*) [Field F] :
    Fin (2 ^ (p + q)) → StraightLine.Division.RatFun (2 ^ (p + q)) F :=
  inverseRational (CliffordAlgebras.basis p q F)

end Catalogue
