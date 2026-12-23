import Catalogue.LinearizedPolynomialAlgebras

/-! Checks against the records O000385 (Algebras of linearized polynomials), M001388, M001389, and
M001390 for `K = F_2` (`q = 2`), `m = 2`, and `g = y² + y + 1`, so that `L = F_4`: structure
constants computed outside Lean from the record's rule
`(α z^{q^i}) ∘ (β z^{q^j}) = α σ^i(β) z^{q^{(i+j) mod m}}`, including `z^q ∘ (y z) = (y + 1) z^q`
and `(y z) ∘ z^q = y z^q`, which differ, and `z^q ∘ z^q = z`; the composition of two basis elements;
the values `y · y^q = 1` of `y z^q` at `y`, `(y + 1)^q = y` of `z^q` at `y + 1`, and
`y (y + 1) = 1` of `y z` at `y + 1`; and two codewords of the Gabidulin code with the points
`1, y`, one of a message with a nonzero coefficient of `z^q`. -/

namespace Catalogue.Tests.LinearizedPolynomialAlgebras

open Catalogue OpenTanuki Polynomial Module

/-- The polynomial `y² + y + 1` over the field with two elements, which defines `F_4`. -/
noncomputable abbrev g : (ZMod 2)[X] := X ^ 2 + X + 1

/-- `y² + y + 1` is monic. -/
theorem g_monic : g.Monic := by
  unfold g
  monicity!

/-- `y² + y + 1` has degree `2`. -/
theorem g_degree : g.degree = 2 := by
  unfold g
  compute_degree!

/-- `2 = 0` in `F_2[y]`. -/
theorem two_eq_zero' : (2 : (ZMod 2)[X]) = 0 := by
  simpa using CharP.cast_eq_zero (ZMod 2)[X] 2

/-- `1 mod g = 1`. -/
theorem mod_zero : (1 : (ZMod 2)[X]) %ₘ g = 1 := by
  rw [(modByMonic_eq_self_iff g_monic).mpr]
  rw [degree_one, g_degree]
  norm_num

/-- `y mod g = y`. -/
theorem mod_one : (X : (ZMod 2)[X]) %ₘ g = X := by
  rw [(modByMonic_eq_self_iff g_monic).mpr]
  rw [degree_X, g_degree]
  norm_num

/-- `y² mod g = y + 1`. -/
theorem mod_two : (X ^ 2 : (ZMod 2)[X]) %ₘ g = X + 1 :=
  (div_modByMonic_unique 1 (X + 1) g_monic ⟨by linear_combination (X + 1) * two_eq_zero', by
    rw [g_degree]
    exact (degree_add_le _ _).trans_lt (by rw [degree_X, degree_one]; norm_num)⟩).2

/-- The structure constant of the basis elements `y^a z^{q^i}`, `y^c z^{q^j}`, and `y^e z^{q^k}`,
the arguments being `(i, a)`, `(j, c)`, and `(k, e)`. -/
noncomputable abbrev T (i a j c k e : Fin 2) : ZMod 2 :=
  LinearizedPolynomialAlgebras.tensor 2 (ZMod 2) g (finProdFinEquiv (i, a))
    (finProdFinEquiv (j, c)) (finProdFinEquiv (k, e))

/-- `z^q ∘ (y z) = y^q z^q = (y + 1) z^q`. -/
example : T 1 0 0 1 1 0 = 1 ∧ T 1 0 0 1 1 1 = 1 ∧ T 1 0 0 1 0 0 = 0 ∧ T 1 0 0 1 0 1 = 0 := by
  simp [T, LinearizedPolynomialAlgebras.tensor, mod_two, ZMod.card, Polynomial.coeff_one]

/-- `(y z) ∘ z^q = y z^q`, which differs from `z^q ∘ (y z)`. -/
example : T 0 1 1 0 1 1 = 1 ∧ T 0 1 1 0 1 0 = 0 := by
  simp [T, LinearizedPolynomialAlgebras.tensor, mod_one, ZMod.card]

/-- `z^q ∘ z^q = z^{q²} = z` modulo `z^{q²} - z`. -/
example : T 1 0 1 0 0 0 = 1 ∧ T 1 0 1 0 1 0 = 0 := by
  simp [T, LinearizedPolynomialAlgebras.tensor, mod_zero, ZMod.card]

/-- The composition of the basis elements `z^q` and `y z` has the coordinate `1` at `y z^q`. -/
example : linearizedPolynomialComposition 2 (ZMod 2) g
    (StructAlg.basis (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2))))
    (StructAlg.basis (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2))))
    (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2))) = 1 := by
  rw [linearizedPolynomialComposition, LinearMap.mul_apply', StructAlg.basis_mul_basis_apply]
  simp [LinearizedPolynomialAlgebras.tensor, mod_two, ZMod.card, Polynomial.coeff_one]

/-- `2 = 0` in `F_4`. -/
theorem two_eq_zero'' : (2 : AdjoinRoot g) = 0 := by
  rw [← map_ofNat (AdjoinRoot.mk g), two_eq_zero', map_zero]

/-- `y² = y + 1` in `F_4 = F_2[y]/(y² + y + 1)`. -/
theorem root_sq : AdjoinRoot.root g ^ 2 = AdjoinRoot.root g + 1 := by
  have h : AdjoinRoot.root g ^ 2 + AdjoinRoot.root g + 1 = 0 := by
    rw [← AdjoinRoot.mk_X, ← map_pow, ← map_one (AdjoinRoot.mk g), ← map_add, ← map_add,
      AdjoinRoot.mk_self]
  linear_combination h - (AdjoinRoot.root g + 1) * two_eq_zero''

/-- The linearized polynomial `y z^q` takes the value `y · y^q = y³ = 1` at `y`. -/
example : linearizedPolynomialEvaluation 2 (ZMod 2) g
    (StructAlg.basis (finProdFinEquiv ((1 : Fin 2), (1 : Fin 2)))) (AdjoinRoot.root g) = 1 := by
  simp [linearizedPolynomialEvaluation, LinearizedPolynomialAlgebras.coeff, Fin.sum_univ_two,
    StructAlg.basis_apply, ZMod.card]
  linear_combination (AdjoinRoot.root g + 1) * root_sq + AdjoinRoot.root g * two_eq_zero''

/-- `g` has degree at most `2`. -/
theorem hdeg : g.degree ≤ 2 := g_degree.le

/-- The coefficient of `y²` in `g` is `1`. -/
theorem hcoeff : g.coeff 2 = 1 := by
  simp [g, Polynomial.coeff_one, Polynomial.coeff_X]

/-- `z^q` takes the value `(y + 1)^q = y² + 1 = y` at `y + 1`. -/
example : linearizedPolynomialEvaluation 2 (ZMod 2) g
    (StructAlg.basis (finProdFinEquiv ((1 : Fin 2), (0 : Fin 2)))) (AdjoinRoot.root g + 1) =
      AdjoinRoot.root g := by
  simp [linearizedPolynomialEvaluation, LinearizedPolynomialAlgebras.coeff, Fin.sum_univ_two,
    StructAlg.basis_apply, ZMod.card]
  linear_combination root_sq + (AdjoinRoot.root g + 1) * two_eq_zero''

/-- `y z` takes the value `y (y + 1) = 1` at `y + 1`. -/
example : linearizedPolynomialEvaluation 2 (ZMod 2) g
    (StructAlg.basis (finProdFinEquiv ((0 : Fin 2), (1 : Fin 2)))) (AdjoinRoot.root g + 1) = 1 := by
  simp [linearizedPolynomialEvaluation, LinearizedPolynomialAlgebras.coeff, Fin.sum_univ_two,
    StructAlg.basis_apply, ZMod.card]
  linear_combination root_sq + AdjoinRoot.root g * two_eq_zero''

/-- The coordinates of `1` in the basis `1, y` are `(1, 0)`. -/
theorem repr_one (e : Fin 2) :
    (monicQuotientBasis g 2 hdeg hcoeff).repr 1 e = ![1, 0] e := by
  rw [show (1 : AdjoinRoot g) = AdjoinRoot.mk g 1 by simp, monicQuotientBasis_repr_mk, mod_zero]
  fin_cases e <;> simp [Polynomial.coeff_one]

/-- The coordinates of `y` in the basis `1, y` are `(0, 1)`. -/
theorem repr_root (e : Fin 2) :
    (monicQuotientBasis g 2 hdeg hcoeff).repr (AdjoinRoot.root g) e = ![0, 1] e := by
  rw [← AdjoinRoot.mk_X, monicQuotientBasis_repr_mk, mod_one]
  fin_cases e <;> simp [Polynomial.coeff_X]

/-- The encoding of `f = (1 + y) z`, the message with the coordinates `1, 1, 0, 0`, with the points
`1, y`: `c_1 = 1 + y` and `c_2 = (1 + y) y = y² + y = 1`, with the coordinates `1, 1, 1, 0`. -/
example : gabidulinEncoding 2 2 2 (ZMod 2) g hdeg hcoeff ![1, AdjoinRoot.root g] ![1, 1, 0, 0] =
    ![1, 1, 1, 0] := by
  have hf (i a : Fin 2) : (![1, 1, 0, 0] : Fin (2 * 2) → ZMod 2) (finProdFinEquiv (i, a)) =
      ![![1, 1], ![0, 0]] i a := by
    revert i a
    decide
  have hc (j e : Fin 2) : (![1, 1, 1, 0] : Fin (2 * 2) → ZMod 2) (finProdFinEquiv (j, e)) =
      ![![1, 1], ![1, 0]] j e := by
    revert j e
    decide
  funext o
  obtain ⟨⟨j, e⟩, rfl⟩ := finProdFinEquiv.surjective o
  rw [hc]
  fin_cases j
  · simp [gabidulinEncoding, Fin.sum_univ_two, ZMod.card, hf]
    rw [repr_one, repr_root]
    fin_cases e <;> rfl
  · simp [gabidulinEncoding, Fin.sum_univ_two, ZMod.card, hf]
    rw [show (1 + AdjoinRoot.root g) * AdjoinRoot.root g = 1 by
      linear_combination root_sq + AdjoinRoot.root g * two_eq_zero'', repr_one]

/-- The encoding of `f = z + (1 + y) z^q`, the message with the coordinates `1, 0, 1, 1`, with the
points `1, y`: `c_1 = 1 + (1 + y) = y` and `c_2 = y + (1 + y) y² = 0`, with the coordinates
`0, 1, 0, 0`. -/
example : gabidulinEncoding 2 2 2 (ZMod 2) g hdeg hcoeff ![1, AdjoinRoot.root g] ![1, 0, 1, 1] =
    ![0, 1, 0, 0] := by
  have hf (i a : Fin 2) : (![1, 0, 1, 1] : Fin (2 * 2) → ZMod 2) (finProdFinEquiv (i, a)) =
      ![![1, 0], ![1, 1]] i a := by
    revert i a
    decide
  have hc (j e : Fin 2) : (![0, 1, 0, 0] : Fin (2 * 2) → ZMod 2) (finProdFinEquiv (j, e)) =
      ![![0, 1], ![0, 0]] j e := by
    revert j e
    decide
  funext o
  obtain ⟨⟨j, e⟩, rfl⟩ := finProdFinEquiv.surjective o
  rw [hc]
  fin_cases j
  · simp [gabidulinEncoding, Fin.sum_univ_two, ZMod.card, hf]
    rw [repr_one, repr_root]
    fin_cases e <;> decide
  · simp [gabidulinEncoding, Fin.sum_univ_two, ZMod.card, hf]
    rw [show (1 + AdjoinRoot.root g) * AdjoinRoot.root g ^ 2 = AdjoinRoot.root g by
      linear_combination (2 + AdjoinRoot.root g) * root_sq +
        (AdjoinRoot.root g + 1) * two_eq_zero'', repr_root]
    fin_cases e <;> decide

end Catalogue.Tests.LinearizedPolynomialAlgebras
