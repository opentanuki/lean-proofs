import Catalogue.MultivariateTruncatedPolynomialAlgebras

/-! Checks of the multivariate truncated polynomial definitions against the records O000112,
M000312, M000664, M001005, and M000043, with values computed outside Lean from the records'
formulas. In `R[x, y]/(x^2, y^3)` the basis is `1, y, y^2, x, xy, xy^2` (lexicographic order of the
exponent vectors); for `u = 1 + 2y - y^2 + 3x + xy^2` and `v = 2 + y + y^2 - x + 2xy`,
`uv = 2 + 5y + y^2 + 5x + 3xy + 10xy^2` and `u^2 = 1 + 4y + 2y^2 + 6x + 12xy - 4xy^2`. In
`F[x, y]/(x^2, y^2)` with the basis `1, y, x, xy` and `u = u_0 + u_1y + u_2x + u_3xy`, the geometric
series gives `u⁻¹ = u_0⁻¹ - u_0⁻²(u_1y + u_2x + u_3xy) + 2u_0⁻³u_1u_2xy`. -/

namespace Catalogue.Tests.MultivariateTruncatedPolynomialAlgebras

open Catalogue OpenTanuki MvPolynomial

/-- The exponent vectors of the basis of `R[x, y]/(x^2, y^3)`. -/
example : (List.finRange 6).map (fun a => (mixedDigit ![2, 3] a 0, mixedDigit ![2, 3] a 1)) =
    [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2)] := by
  decide

/-! Products of basis elements: `(xy) · y = xy^2`, `y^2 · y = 0`, and `x · x = 0`. -/

example : (fun c : Fin 6 => MultivariateTruncatedPolynomialAlgebras.tensor 2 ![2, 3] ℤ
      ⟨4, by decide⟩ ⟨1, by decide⟩ c) = ![0, 0, 0, 0, 0, 1] ∧
    (fun c : Fin 6 => MultivariateTruncatedPolynomialAlgebras.tensor 2 ![2, 3] ℤ
      ⟨2, by decide⟩ ⟨1, by decide⟩ c) = 0 ∧
    (fun c : Fin 6 => MultivariateTruncatedPolynomialAlgebras.tensor 2 ![2, 3] ℤ
      ⟨3, by decide⟩ ⟨3, by decide⟩ c) = 0 := by
  decide

/-- The element with coordinates `c`. -/
def el (c : Fin 6 → ℤ) : MultivariateTruncatedPolynomialAlgebras 2 ![2, 3] ℤ := c

example : multivariateTruncatedPolynomialMultiplication 2 ![2, 3] ℤ (el ![1, 2, -1, 3, 0, 1])
    (el ![2, 1, 1, -1, 2, 0]) = el ![2, 5, 1, 5, 3, 10] := by
  funext k
  fin_cases k <;> rfl

example : bivariateTruncatedPolynomialMultiplication 2 3 ℤ (el ![1, 2, -1, 3, 0, 1])
    (el ![2, 1, 1, -1, 2, 0]) = el ![2, 5, 1, 5, 3, 10] := by
  funext k
  fin_cases k <;> rfl

example : (fun k => eval ![1, 2, -1, 3, 0, 1]
      (multivariateTruncatedPolynomialSquaring 2 ![2, 3] ℤ k)) = ![1, 4, 2, 6, 12, -4] := by
  funext k
  have e := eval_diagonalPolynomial (MultivariateTruncatedPolynomialAlgebras.basis 2 ![2, 3] ℤ)
    (MultivariateTruncatedPolynomialAlgebras.basis 2 ![2, 3] ℤ)
    (LinearMap.mul ℤ (MultivariateTruncatedPolynomialAlgebras 2 ![2, 3] ℤ))
    (el ![1, 2, -1, 3, 0, 1]) k
  simp only [MultivariateTruncatedPolynomialAlgebras.basis, StructAlg.basis_repr] at e
  rw [multivariateTruncatedPolynomialSquaring]
  refine e.trans ?_
  fin_cases k <;> rfl

/-! The inverse in `F[x, y]/(x^2, y^2)`, as rational functions. -/

section Inverse

open StraightLine.Division

/-- The number `2 · 2` of coordinates, as the product in the type of the definition. -/
abbrev N : ℕ := ∏ i, (![2, 2] : Fin 2 → ℕ) i

/-- The variables `u_0, …, u_3`. -/
noncomputable abbrev u (k : ℕ) (hk : k < 4) : RatFun N ℚ := vars N ℚ ⟨k, hk⟩

theorem sum4 {M : Type*} [AddCommMonoid M] (f : Fin N → M) :
    ∑ i, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ :=
  Fin.sum_univ_four f

theorem u0_ne_zero : u 0 (by decide) ≠ 0 := by
  unfold u StraightLine.Division.vars
  exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin N) ℚ) (RatFun N ℚ))).mpr
    (X_ne_zero _)

theorem inverse_coords (o : Fin N) :
    multivariateTruncatedPolynomialInverse 2 ![2, 2] ℚ (by decide) o =
      if (o : ℕ) = 0 then (u 0 (by decide))⁻¹
      else if (o : ℕ) = 1 then -u 1 (by decide) / u 0 (by decide) ^ 2
      else if (o : ℕ) = 2 then -u 2 (by decide) / u 0 (by decide) ^ 2
      else -u 3 (by decide) / u 0 (by decide) ^ 2 +
        2 * u 1 (by decide) * u 2 (by decide) / u 0 (by decide) ^ 3 := by
  have h0 := u0_ne_zero
  simp only [multivariateTruncatedPolynomialInverse]
  rw [show ∑ i, ((![2, 2] : Fin 2 → ℕ) i - 1) + 1 = 3 from rfl, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [coordPowFrom, coordMul, MultivariateTruncatedPolynomialAlgebras.basis,
    StructAlg.structureTensor_basis, sum4]
  fin_cases o <;>
    simp (config := { decide := true }) [MultivariateTruncatedPolynomialAlgebras.tensor, u] <;>
    field_simp
  ring

end Inverse

end Catalogue.Tests.MultivariateTruncatedPolynomialAlgebras
