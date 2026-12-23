import Catalogue.PairingQuadraticExtensionFields

/-! The sextic extension fields for pairings and their maps: O000380 (Sextic extension fields for
pairings), M001371 (Fp⁶ multiplication), M001372 (Fp⁶ squaring), and M001373 (Fp⁶ inverse).

With `F := K[u]/(u^2 - β)` the quadratic pairing algebra over `K := ZMod p`, the algebra is
`F[v]/(v^3 - ξ)`, Mathlib's `AdjoinRoot (X ^ 3 - C ξ)` over `F`, viewed over `K` with the basis
`1, u, v, uv, v^2, uv^2`: the element `u^i v^k` has index `2k + i`. The record asks for a prime
`p > 3`, a non-square `β`, and an element `ξ` of `F` that is neither a square nor a cube, which
make the algebra the field with `p^6` elements; the definitions do not use these conditions, except
that the inverse is defined over the field `ZMod p` for a prime `p`. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The sextic pairing field `F[v]/(v^3 - ξ)` over `F := K[u]/(u^2 - β)`, viewed over
`K := ZMod p`, the prime field when `p` is prime. -/
abbrev PairingSexticExtensionFields (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    Type :=
  AdjoinRoot (Polynomial.X ^ 3 - Polynomial.C ξ)

/-- The basis `1, v, v^2` of `F[v]/(v^3 - ξ)` over `F`. -/
noncomputable def PairingSexticExtensionFields.basisOverQuadratic (p : ℕ) (β : ZMod p)
    (ξ : PairingQuadraticExtensionFields p β) :
    Basis (Fin 3) (PairingQuadraticExtensionFields p β) (PairingSexticExtensionFields p β ξ) :=
  monicQuotientBasis _ 3 (by compute_degree!) (by simp)

/-- The basis `1, u, v, uv, v^2, uv^2` of the sextic pairing field over `K := ZMod p`, in which
`u^i v^k` has index `2k + i`. -/
noncomputable def PairingSexticExtensionFields.basis (p : ℕ) (β : ZMod p)
    (ξ : PairingQuadraticExtensionFields p β) :
    Basis (Fin 6) (ZMod p) (PairingSexticExtensionFields p β ξ) :=
  towerBasis (PairingQuadraticExtensionFields.basis p β)
    (PairingSexticExtensionFields.basisOverQuadratic p β ξ)

/-- The element of index `2k + i` of the basis over `K` is `u^i v^k`. -/
theorem PairingSexticExtensionFields.basis_apply (p : ℕ) (β : ZMod p)
    (ξ : PairingQuadraticExtensionFields p β) (i : Fin 2) (k : Fin 3) :
    PairingSexticExtensionFields.basis p β ξ (finProdFinEquiv (k, i)) =
      PairingQuadraticExtensionFields.basis p β i •
        PairingSexticExtensionFields.basisOverQuadratic p β ξ k :=
  towerBasis_apply _ _ i k

/-- `Fp⁶` multiplication, the bilinear map `(a, b) ↦ ab` over `K`, which for
`a = a_0 + a_1v + a_2v^2` and `b = b_0 + b_1v + b_2v^2` with coefficients in `F` is
`(a_0b_0 + ξ(a_1b_2 + a_2b_1)) + (a_0b_1 + a_1b_0 + ξa_2b_2)v + (a_0b_2 + a_1b_1 + a_2b_0)v^2`. -/
noncomputable def fp6Multiplication (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    PairingSexticExtensionFields p β ξ →ₗ[ZMod p] PairingSexticExtensionFields p β ξ →ₗ[ZMod p]
      PairingSexticExtensionFields p β ξ :=
  LinearMap.mul (ZMod p) (PairingSexticExtensionFields p β ξ)

/-- `Fp⁶` squaring `a ↦ a^2`: the coordinates of `a^2` in the basis `1, u, v, uv, v^2, uv^2` as
polynomials in the coordinates of `a`. -/
noncomputable def fp6Squaring (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    Fin 6 → MvPolynomial (Fin 6) (ZMod p) :=
  diagonalPolynomial (PairingSexticExtensionFields.basis p β ξ)
    (PairingSexticExtensionFields.basis p β ξ)
    (LinearMap.mul (ZMod p) (PairingSexticExtensionFields p β ξ))

/-- The `Fp⁶` inverse over the field `ZMod p` for a prime `p`, as rational functions of the
coordinates of `a`: the coordinates of the inverse of the generic element, `adj(M_a) e_0 / det(M_a)`
with `M_a` the matrix of multiplication by `a`. It is the record's `D⁻¹ (A + Bv + Cv^2)`, the
unique `b` with `ab = 1`, wherever `a` is invertible. -/
noncomputable def fp6Inverse (p : ℕ) [Fact p.Prime] (β : ZMod p)
    (ξ : PairingQuadraticExtensionFields p β) : Fin 6 → StraightLine.Division.RatFun 6 (ZMod p) :=
  inverseRational (PairingSexticExtensionFields.basis p β ξ)

end Catalogue
