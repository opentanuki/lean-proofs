import Catalogue.Support.CliffordLie

/-! The grade involution of the Clifford algebras `Cl_{p,q}(R)`: M000694 (Clifford grade
involution). -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The grade involution `x̂ := ∑_S (-1)^|S| x_S e_S` of `Cl_{p,q}(R)`, the linear map that
multiplies each blade `e_S` by `(-1)^|S|`, where `|S|` is the number of binary digits of its index.
-/
noncomputable def cliffordGradeInvolution (p q : ℕ) (R : Type*) [CommRing R] :
    CliffordAlgebras p q R →ₗ[R] CliffordAlgebras p q R :=
  (CliffordAlgebras.basis p q R).constr R fun a =>
    (-1 : R) ^ (univ.filter fun s : Fin (p + q) => (a : ℕ).testBit s).card •
      CliffordAlgebras.basis p q R a

/-- The coordinates of the grade involution of `x`: the coordinate at `e_S` is multiplied by
`(-1)^|S|`. -/
theorem cliffordGradeInvolution_apply {p q : ℕ} {R : Type*} [CommRing R]
    (x : CliffordAlgebras p q R) (a : Fin (2 ^ (p + q))) :
    cliffordGradeInvolution p q R x a =
      (-1) ^ (univ.filter fun s : Fin (p + q) => (a : ℕ).testBit s).card * x a :=
  StructAlg.constr_smul_basis_apply _ x a

end Catalogue
