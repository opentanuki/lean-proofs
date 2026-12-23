import Catalogue.Support.PolynomialCrypto
import Mathlib.Data.ZMod.Basic

/-! The GHASH field and its maps: O000377 (GHASH field), M001358 (GHASH field multiplication),
M001359 (GHASH field squaring), and M001360 (GHASH).

The field is `K[y]/(g)` with `g := y^128 + y^7 + y^2 + y + 1` over the field `K` with two
elements, Mathlib's `AdjoinRoot g`, with the basis `1, y, …, y^127`. Following the
Galois/Counter Mode, the block with bits `x_0 x_1 ⋯ x_127`, read from the left, is
`∑ x_i y^i` (`GhashField.ofBlock`). -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The GHASH field `K[y]/(y^128 + y^7 + y^2 + y + 1)` over the field `K` with two elements. -/
abbrev GhashField : Type :=
  AdjoinRoot (Polynomial.X ^ 128 + Polynomial.X ^ 7 + Polynomial.X ^ 2 + Polynomial.X + 1 :
    Polynomial (ZMod 2))

/-- The basis `1, y, …, y^127` of the GHASH field. -/
noncomputable def GhashField.basis : Basis (Fin 128) (ZMod 2) GhashField :=
  monicQuotientBasis _ 128 (by compute_degree!) (by simp [Polynomial.coeff_X, Polynomial.coeff_one])

/-- The element `∑ x_i y^i` of the block with bits `x_0 x_1 ⋯ x_127` read from the left, where the
block is the binary expansion of `N` with `128` digits, so that `x_i` is the digit of `2^(127-i)`
in `N`. -/
noncomputable def GhashField.ofBlock (N : ℕ) : GhashField :=
  GhashField.basis.equivFun.symm fun i => if N.testBit (127 - i) then 1 else 0

/-- GHASH field multiplication, the bilinear map `(X, Y) ↦ XY`, the remainder of the polynomial
product on division by `y^128 + y^7 + y^2 + y + 1`. -/
noncomputable def ghashFieldMultiplication :
    GhashField →ₗ[ZMod 2] GhashField →ₗ[ZMod 2] GhashField :=
  LinearMap.mul (ZMod 2) GhashField

/-- GHASH field squaring `X ↦ X^2`: the coordinates of `X^2` in the basis `1, y, …, y^127` as
polynomials in the bits of `X`. -/
noncomputable def ghashFieldSquaring : Fin 128 → MvPolynomial (Fin 128) (ZMod 2) :=
  diagonalPolynomial GhashField.basis GhashField.basis (LinearMap.mul (ZMod 2) GhashField)

/-- GHASH with `m` blocks, `(H, X_1, …, X_m) ↦ ∑ 1 ≤ i ≤ m, X_i H^(m-i+1)`, the result `Y_m` of
`Y_0 := 0` and `Y_i := (Y_{i-1} + X_i) H`: its coordinates in the basis `1, y, …, y^127` as
polynomials in the bits of `H` followed by the bits of `X_1, …, X_m`, the bit `j` of `X_{i+1}`
being variable `128 + 128 i + j`. The record asks for `m ≥ 1`; for `m = 0` the definition gives
`Y_0 = 0`. -/
noncomputable def ghash (m : ℕ) : Fin 128 → MvPolynomial (Fin (128 + m * 128)) (ZMod 2) :=
  fun o => ∑ i : Fin m, coordMul GhashField.basis (MvPolynomial (Fin (128 + m * 128)) (ZMod 2))
    (fun j => X (Fin.natAdd 128 (finProdFinEquiv (i, j))))
    (coordPow GhashField.basis _ (fun j => X (Fin.castAdd (m * 128) j)) (m - i)) o

/-- Evaluating GHASH at the bits of `H` followed by the bits of `X_1, …, X_m` gives the coordinates
of `∑ i < m, X_{i+1} H^(m - i)`. -/
theorem aeval_ghash (m : ℕ) (c : Fin (128 + m * 128) → ZMod 2) (H : GhashField)
    (Xs : Fin m → GhashField) (hH : ∀ j, c (Fin.castAdd (m * 128) j) = GhashField.basis.repr H j)
    (hX : ∀ i j, c (Fin.natAdd 128 (finProdFinEquiv (i, j))) = GhashField.basis.repr (Xs i) j)
    (o : Fin 128) :
    aeval c (ghash m o) = GhashField.basis.repr (∑ i, Xs i * H ^ (m - i)) o := by
  have hH' : (fun j => c (Fin.castAdd (m * 128) j)) = GhashField.basis.repr H := funext hH
  have hX' : ∀ i, (fun j => c (Fin.natAdd 128 (finProdFinEquiv (i, j)))) =
      GhashField.basis.repr (Xs i) := fun i => funext (hX i)
  simp only [ghash, map_sum, aeval_coordMul, aeval_X, aeval_coordPow, hH', hX', coordPow_repr,
    coordMul_repr, Finsupp.coe_finsetSum, Finset.sum_apply]

end Catalogue
