import Catalogue.TotalDegreeTruncatedPolynomialAlgebras

/-! Checks of the total-degree truncated polynomial definitions against the records O000113,
M000313, M000665, and M000666, with values computed outside Lean from the records' formulas. For
`r = 2` and `d = 2` the basis is `1, y, x, y^2, xy, x^2` (writing `x = x_1` and `y = x_2`), and the
dimension `binom(r + d, r)` is checked for a few `r` and `d`. For `u = 1 + 2y - x + 3y^2 + xy` and
`v = 2 - y + x + 2xy + x^2`, `uv = 2 + 3y - x + 4y^2 + 7xy` and
`u^2 = 1 + 4y - 2x + 10y^2 - 2xy + x^2`.
For `r = 1`, `d = 2`, and `u = u_0 + u_1x + u_2x^2`, the geometric series gives the inverse
`u_0⁻¹ - (u_1/u_0^2)x + (-u_2/u_0^2 + u_1^2/u_0^3)x^2`; the inverse for `r = 2` and `d = 2` is
checked as well. -/

namespace Catalogue.Tests.TotalDegreeTruncatedPolynomialAlgebras

open Catalogue OpenTanuki MvPolynomial

example : totalDegreeMonomials 2 2 = [![0, 0], ![0, 1], ![1, 0], ![0, 2], ![1, 1], ![2, 0]] := by
  decide

example : (totalDegreeMonomials 2 2).length = Nat.choose 4 2 ∧
    (totalDegreeMonomials 3 2).length = Nat.choose 5 3 ∧
    (totalDegreeMonomials 3 3).length = Nat.choose 6 3 ∧
    (totalDegreeMonomials 1 4).length = Nat.choose 5 1 := by
  decide

/-- The element with coordinates `c`. -/
def el (c : Fin 6 → ℤ) : TotalDegreeTruncatedPolynomialAlgebras 2 2 ℤ := c

/-! Products of basis elements: `y · x = xy`, `x · x = x^2`, and `x · y^2 = 0`. -/

example : (fun c : Fin 6 => TotalDegreeTruncatedPolynomialAlgebras.tensor 2 2 ℤ ⟨1, by decide⟩
      ⟨2, by decide⟩ c) = ![0, 0, 0, 0, 1, 0] ∧
    (fun c : Fin 6 => TotalDegreeTruncatedPolynomialAlgebras.tensor 2 2 ℤ ⟨2, by decide⟩
      ⟨2, by decide⟩ c) = ![0, 0, 0, 0, 0, 1] ∧
    (fun c : Fin 6 => TotalDegreeTruncatedPolynomialAlgebras.tensor 2 2 ℤ ⟨2, by decide⟩
      ⟨3, by decide⟩ c) = 0 := by
  decide

example : totalDegreeTruncatedPolynomialMultiplication 2 2 ℤ (el ![1, 2, -1, 3, 1, 0])
    (el ![2, -1, 1, 0, 2, 1]) = el ![2, 3, -1, 4, 7, 0] := by
  funext k
  fin_cases k <;> rfl

example : (fun k => eval ![1, 2, -1, 3, 1, 0]
      (totalDegreeTruncatedPolynomialSquaring 2 2 ℤ k)) = ![1, 4, -2, 10, -2, 1] := by
  funext k
  have e := eval_diagonalPolynomial (TotalDegreeTruncatedPolynomialAlgebras.basis 2 2 ℤ)
    (TotalDegreeTruncatedPolynomialAlgebras.basis 2 2 ℤ)
    (LinearMap.mul ℤ (TotalDegreeTruncatedPolynomialAlgebras 2 2 ℤ)) (el ![1, 2, -1, 3, 1, 0]) k
  simp only [TotalDegreeTruncatedPolynomialAlgebras.basis, StructAlg.basis_repr] at e
  rw [totalDegreeTruncatedPolynomialSquaring]
  refine e.trans ?_
  fin_cases k <;> rfl

/-! The inverse, as rational functions. -/

section Inverse

open StraightLine.Division

/-- The number `3` of coordinates for `r = 1` and `d = 2`, as the length in the type of the
definition. -/
abbrev N : ℕ := (totalDegreeMonomials 1 2).length

/-- The variables `u_0, u_1, u_2`. -/
noncomputable abbrev u (k : ℕ) (hk : k < 3) : RatFun N ℚ := vars N ℚ ⟨k, hk⟩

theorem sum3 {M : Type*} [AddCommMonoid M] (f : Fin N → M) :
    ∑ i, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ :=
  Fin.sum_univ_three f

theorem u0_ne_zero : u 0 (by decide) ≠ 0 := by
  unfold u StraightLine.Division.vars
  exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin N) ℚ) (RatFun N ℚ))).mpr
    (X_ne_zero _)

/-- For `r = 1` and `d = 2`, with `u = u_0 + u_1x + u_2x^2`, the inverse is
`u_0⁻¹ - (u_1/u_0^2)x + (-u_2/u_0^2 + u_1^2/u_0^3)x^2`. -/
theorem inverse_coords (o : Fin N) :
    totalDegreeTruncatedPolynomialInverse 1 2 ℚ o =
      if (o : ℕ) = 0 then (u 0 (by decide))⁻¹
      else if (o : ℕ) = 1 then -u 1 (by decide) / u 0 (by decide) ^ 2
      else -u 2 (by decide) / u 0 (by decide) ^ 2 + u 1 (by decide) ^ 2 / u 0 (by decide) ^ 3 := by
  have h0 := u0_ne_zero
  simp only [totalDegreeTruncatedPolynomialInverse]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [coordPowFrom, coordMul, TotalDegreeTruncatedPolynomialAlgebras.basis,
    StructAlg.structureTensor_basis, sum3]
  fin_cases o <;>
    simp (config := { decide := true }) [TotalDegreeTruncatedPolynomialAlgebras.tensor, u] <;>
    field_simp

/-- The number `6` of coordinates for `r = 2` and `d = 2`. -/
abbrev N₂ : ℕ := (totalDegreeMonomials 2 2).length

/-- The variables `u_0, …, u_5` for `r = d = 2`. -/
noncomputable abbrev v (k : ℕ) (hk : k < 6) : RatFun N₂ ℚ := vars N₂ ℚ ⟨k, hk⟩

theorem sum6 {M : Type*} [AddCommMonoid M] (f : Fin N₂ → M) :
    ∑ i, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ :=
  Fin.sum_univ_six f

theorem v0_ne_zero : v 0 (by decide) ≠ 0 := by
  unfold v StraightLine.Division.vars
  exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin N₂) ℚ) (RatFun N₂ ℚ))).mpr
    (X_ne_zero _)

/-- The table of products of the basis `1, y, x, y^2, xy, x^2`, computed outside Lean: entry
`(a, b)` is the index of the product, or `6` when it is `0`. -/
def table : List (List ℕ) :=
  [[0, 1, 2, 3, 4, 5], [1, 3, 4, 6, 6, 6], [2, 4, 5, 6, 6, 6], [3, 6, 6, 6, 6, 6],
    [4, 6, 6, 6, 6, 6], [5, 6, 6, 6, 6, 6]]

theorem tensor₂ (a b c : Fin N₂) : TotalDegreeTruncatedPolynomialAlgebras.tensor 2 2 ℚ a b c =
    if (table.getD a []).getD b 6 = (c : ℕ) then 1 else 0 := by
  revert a b c
  decide

set_option maxHeartbeats 1000000 in
/-- For `r = 2`, `d = 2`, and `u = u_0 + u_1y + u_2x + u_3y^2 + u_4xy + u_5x^2`, the geometric
series gives the coordinates `u_0⁻¹`, `-u_1/u_0^2`, `-u_2/u_0^2`, `-u_3/u_0^2 + u_1^2/u_0^3`,
`-u_4/u_0^2 + 2u_1u_2/u_0^3`, and `-u_5/u_0^2 + u_2^2/u_0^3`. -/
theorem inverse_coords₂ (o : Fin N₂) :
    totalDegreeTruncatedPolynomialInverse 2 2 ℚ o =
      if (o : ℕ) = 0 then (v 0 (by decide))⁻¹
      else if (o : ℕ) = 1 then -v 1 (by decide) / v 0 (by decide) ^ 2
      else if (o : ℕ) = 2 then -v 2 (by decide) / v 0 (by decide) ^ 2
      else if (o : ℕ) = 3 then
        -v 3 (by decide) / v 0 (by decide) ^ 2 + v 1 (by decide) ^ 2 / v 0 (by decide) ^ 3
      else if (o : ℕ) = 4 then
        -v 4 (by decide) / v 0 (by decide) ^ 2 +
          2 * v 1 (by decide) * v 2 (by decide) / v 0 (by decide) ^ 3
      else -v 5 (by decide) / v 0 (by decide) ^ 2 + v 2 (by decide) ^ 2 / v 0 (by decide) ^ 3 := by
  have h0 := v0_ne_zero
  simp only [totalDegreeTruncatedPolynomialInverse]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp only [coordPowFrom, coordMul, TotalDegreeTruncatedPolynomialAlgebras.basis,
    StructAlg.structureTensor_basis, sum6, tensor₂]
  fin_cases o <;> simp [v, table, Fin.ext_iff] <;> field_simp
  ring

end Inverse

end Catalogue.Tests.TotalDegreeTruncatedPolynomialAlgebras
