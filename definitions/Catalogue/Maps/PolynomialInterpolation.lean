import Catalogue.Basic

/-! Polynomial interpolation: M001453 (Polynomial interpolation). -/

namespace Catalogue

open OpenTanuki.StraightLine.Division

/-- Polynomial interpolation through `n` nodes over a field `F`: the coefficients `c_0, …, c_{n-1}`
of Lagrange's polynomial `c(t) := ∑ i, y_i ∏_{j ≠ i} (t - x_j)/(x_i - x_j)`, as rational functions
of the nodes `x_1, …, x_n` (variables `0, …, n - 1`) and the values `y_1, …, y_n` (variables
`n, …, 2n - 1`). -/
noncomputable def polynomialInterpolation (n : ℕ) (F : Type*) [Field F] :
    Fin n → RatFun (n + n) F :=
  let x : Fin n → RatFun (n + n) F := fun i => vars (n + n) F (Fin.castAdd n i)
  let y : Fin n → RatFun (n + n) F := fun i => vars (n + n) F (Fin.natAdd n i)
  fun k => (∑ i : Fin n, Polynomial.C (y i) * ∏ j ∈ Finset.univ.erase i,
    Polynomial.C (x i - x j)⁻¹ * (Polynomial.X - Polynomial.C (x j))).coeff k

end Catalogue
