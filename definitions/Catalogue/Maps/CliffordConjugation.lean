import Catalogue.Support.CliffordLie

/-! The Clifford conjugation of the Clifford algebras `Cl_{p,q}(R)`: M000695 (Clifford
conjugation). -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The Clifford conjugation `x̄ := ∑_S (-1)^(|S|(|S|+1)/2) x_S e_S` of `Cl_{p,q}(R)`, the
reversion of the grade involution: the linear map that multiplies each blade `e_S` by
`(-1)^(|S|(|S|+1)/2)`, where `|S|` is the number of binary digits of its index. -/
noncomputable def cliffordConjugation (p q : ℕ) (R : Type*) [CommRing R] :
    CliffordAlgebras p q R →ₗ[R] CliffordAlgebras p q R :=
  (CliffordAlgebras.basis p q R).constr R fun a =>
    let k := (univ.filter fun s : Fin (p + q) => (a : ℕ).testBit s).card
    (-1 : R) ^ (k * (k + 1) / 2) • CliffordAlgebras.basis p q R a

/-- The coordinates of the Clifford conjugate of `x`: the coordinate at `e_S` is multiplied by
`(-1)^(|S|(|S|+1)/2)`. -/
theorem cliffordConjugation_apply {p q : ℕ} {R : Type*} [CommRing R]
    (x : CliffordAlgebras p q R) (a : Fin (2 ^ (p + q))) :
    cliffordConjugation p q R x a =
      (-1) ^ ((univ.filter fun s : Fin (p + q) => (a : ℕ).testBit s).card *
        ((univ.filter fun s : Fin (p + q) => (a : ℕ).testBit s).card + 1) / 2) * x a :=
  StructAlg.constr_smul_basis_apply _ x a

end Catalogue
