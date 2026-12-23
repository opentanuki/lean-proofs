import Catalogue.TruncatedPolynomialAlgebrasOverFieldExtensions

/-! Checks of the truncated polynomial algebras over field extensions against the records O000119,
M000319, M000677, and M000678, for `K = ℚ`, `g = y^2 - 2` (`r = 2`, `L = ℚ(√2)`), and `l = 2`, with
`Y := y` and `T := t`, so that the basis over `ℚ` is `1, Y, T, YT`. The values were computed outside
Lean from the records' formulas `w_k = ∑ i ≤ k, u_i v_{k-i}` with coefficients in `L`: for
`u = (1 + 2√2) + (3 + √2)t` and `v = (2 - √2) + (1 + 2√2)t`, `uv = (-2 + 3√2) + (13 + 3√2)t` and
`u^2 = (9 + 4√2) + (14 + 14√2)t`, and the recurrence `v_0 = u_0⁻¹`, `v_1 = -u_0⁻¹u_1v_0` gives the
inverse `(-1 + √2) + (-6 + 4√2)t` of `(1 + √2) + 2t`. A second section checks `g = y^3 - 2` and
`l = 3`. -/

namespace Catalogue.Tests.TruncatedPolynomialAlgebrasOverFieldExtensions

open Catalogue OpenTanuki MvPolynomial Module

/-- The polynomial `g := y^2 - 2`. -/
noncomputable abbrev g : Polynomial ℚ := Polynomial.X ^ 2 - Polynomial.C 2

theorem hdeg : g.degree ≤ 2 := by
  unfold g
  compute_degree!

theorem hcoeff : g.coeff 2 = 1 := by
  simp [g, Polynomial.coeff_X_pow]

abbrev A : Type := TruncatedPolynomialAlgebrasOverFieldExtensions 2 ℚ g

noncomputable abbrev b : Basis (Fin (2 * 2)) ℚ A :=
  TruncatedPolynomialAlgebrasOverFieldExtensions.basis 2 2 ℚ g hdeg hcoeff

noncomputable abbrev Y : A := algebraMap (AdjoinRoot g) A (AdjoinRoot.root g)

noncomputable abbrev T : A := AdjoinRoot.root _

theorem hY : Y ^ 2 = 2 := by
  have h := AdjoinRoot.eval₂_root g
  simp only [g, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  rw [Y, ← map_pow, sub_eq_zero.mp h]
  exact (congrArg (algebraMap (AdjoinRoot g) A) (map_ofNat _ 2)).trans (map_ofNat _ 2)

theorem hT : T ^ 2 = 0 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 : Polynomial (AdjoinRoot g))
  simpa only [Polynomial.eval₂_X_pow] using h

/-- The basis element of index `2b + a` is `Y^a T^b`. -/
theorem bas (a : Fin 2) (b' : Fin 2) :
    b (finProdFinEquiv (b', a)) = Y ^ (a : ℕ) * T ^ (b' : ℕ) := by
  rw [TruncatedPolynomialAlgebrasOverFieldExtensions.basis_apply, Algebra.smul_def,
    monicQuotientBasis_apply, TruncatedPolynomialAlgebrasOverFieldExtensions.basisOverExtension,
    monicQuotientBasis_apply, map_pow]

/-- The element with coordinates `c b a` at index `2b + a`. -/
noncomputable def el (c : Fin 2 → Fin 2 → ℚ) : A :=
  ∑ b', ∑ a, c b' a • b (finProdFinEquiv (b', a))

theorem repr_el (c : Fin 2 → Fin 2 → ℚ) (b' a : Fin 2) :
    b.repr (el c) (finProdFinEquiv (b', a)) = c b' a := by
  rw [el, ← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv.symm]
  simp only [Prod.mk.eta, Equiv.apply_symm_apply, b.repr_sum_self, Equiv.symm_apply_apply]

theorem el_eq (c₀ c₁ c₂ c₃ : ℤ) :
    el ![![(c₀ : ℚ), c₁], ![c₂, c₃]] = (c₀ : A) + c₁ * Y + c₂ * T + c₃ * Y * T := by
  simp only [el, bas, Fin.sum_univ_two, Algebra.smul_def]
  simp
  ring

/-! The basis is `1, Y, T, YT`, with `Y^2 = 2` and `T^2 = 0`. -/

example : b (finProdFinEquiv (1, 1)) * b (finProdFinEquiv (0, 1)) =
    2 * b (finProdFinEquiv (1, 0)) := by
  rw [bas, bas, bas]
  simp only [Fin.val_one, Fin.val_zero, pow_one, pow_zero, one_mul, mul_one]
  linear_combination T * hY

example : b (finProdFinEquiv (1, 1)) * b (finProdFinEquiv (1, 1)) = 0 := by
  rw [bas]
  simp only [Fin.val_one, pow_one]
  linear_combination Y ^ 2 * hT

/-! Multiplication, squaring, and the inverse. -/

example : truncatedPolynomialMultiplicationOverFieldExtensions 2 ℚ g (el ![![1, 2], ![3, 1]])
    (el ![![2, -1], ![1, 2]]) = el ![![-2, 3], ![13, 3]] := by
  have h1 := el_eq 1 2 3 1
  have h2 := el_eq 2 (-1) 1 2
  have h3 := el_eq (-2) 3 13 3
  push_cast at h1 h2 h3
  rw [truncatedPolynomialMultiplicationOverFieldExtensions, LinearMap.mul_apply', h1, h2, h3]
  linear_combination (2 * Y ^ 2 + 7 * Y + 3) * hT + (3 * T - 2) * hY

theorem sq : el ![![1, 2], ![3, 1]] * el ![![1, 2], ![3, 1]] = el ![![9, 4], ![14, 14]] := by
  have h1 := el_eq 1 2 3 1
  have h2 := el_eq 9 4 14 14
  push_cast at h1 h2
  rw [h1, h2]
  linear_combination (Y ^ 2 + 6 * Y + 9) * hT + (4 * T + 4) * hY

theorem repr_vec (c : Fin 2 → Fin 2 → ℚ) :
    ⇑(b.repr (el c)) = fun o => c (finProdFinEquiv.symm o).1 (finProdFinEquiv.symm o).2 := by
  funext o
  obtain ⟨⟨b', a⟩, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin (2 * 2)).surjective o
  rw [repr_el, Equiv.symm_apply_apply]

example : ∀ b' a, eval (fun o => ![![(1 : ℚ), 2], ![3, 1]] (finProdFinEquiv.symm o).1
    (finProdFinEquiv.symm o).2)
      (truncatedPolynomialSquaringOverFieldExtensions 2 2 ℚ g hdeg hcoeff
        (finProdFinEquiv (b', a))) = ![![9, 4], ![14, 14]] b' a := by
  intro b' a
  have e := eval_diagonalPolynomial b b (LinearMap.mul ℚ A) (el ![![1, 2], ![3, 1]])
    (finProdFinEquiv (b', a))
  rw [repr_vec, LinearMap.mul_apply', sq, repr_el] at e
  exact e

example :
    let P := mulMatrixPolynomial b
    let N := P.adjugate.mulVec fun o => C (b.repr 1 o)
    let pt := fun o => ![![(1 : ℚ), 1], ![2, 0]] (finProdFinEquiv.symm o).1
      (finProdFinEquiv.symm o).2
    (∀ k, truncatedPolynomialInverseOverFieldExtensions 2 2 ℚ g hdeg hcoeff k =
        algebraMap _ (StraightLine.Division.RatFun (2 * 2) ℚ) (N k) / algebraMap _ _ P.det) ∧
      aeval pt P.det ≠ 0 ∧
      ∀ b' a, aeval pt (N (finProdFinEquiv (b', a))) =
        aeval pt P.det * ![![-1, 1], ![-6, 4]] b' a := by
  have hinv : el ![![1, 1], ![2, 0]] * el ![![-1, 1], ![-6, 4]] = 1 := by
    have h1 := el_eq 1 1 2 0
    have h2 := el_eq (-1) 1 (-6) 4
    push_cast at h1 h2
    rw [h1, h2]
    linear_combination (8 * Y - 12) * hT + (4 * T + 1) * hY
  have h := inverseRational_spec b _ _ hinv (by rw [mul_comm]; exact hinv)
  rw [repr_vec] at h
  refine ⟨h.1, h.2.1, fun b' a => ?_⟩
  rw [h.2.2, repr_el]

/-! A second case: `K = ℚ`, `g = y^3 - 2` (`r = 3`, `L = ℚ(∛2)`), and `l = 3`, where the basis over
`ℚ` is `Y^a T^b` at index `3b + a`. The values were computed outside Lean from the records'
formulas: for `u = (-1 + Y) + (2 - Y^2)t + Yt^2` and `v = (2 + Y^2) + t + (3 - Y)t^2`,
`uv = (2Y - Y^2) + (3 - Y)t + (1 + 6Y - 2Y^2)t^2`,
`u^2 = (1 - 2Y + Y^2) + (-8 + 4Y + 2Y^2)t + (4 - 2Y^2)t^2`, and the recurrence gives
`u⁻¹ = (1 + Y + Y^2) + (-2 - 2Y - Y^2)t + (-2 - 3Y - 2Y^2)t^2`. -/

section Cubic

/-- The polynomial `g₃ := y^3 - 2`. -/
noncomputable abbrev g₃ : Polynomial ℚ := Polynomial.X ^ 3 - Polynomial.C 2

theorem hdeg₃ : g₃.degree ≤ 3 := by
  unfold g₃
  compute_degree!

theorem hcoeff₃ : g₃.coeff 3 = 1 := by
  simp [g₃, Polynomial.coeff_X_pow]

abbrev A₃ : Type := TruncatedPolynomialAlgebrasOverFieldExtensions 3 ℚ g₃

noncomputable abbrev b₃ : Basis (Fin (3 * 3)) ℚ A₃ :=
  TruncatedPolynomialAlgebrasOverFieldExtensions.basis 3 3 ℚ g₃ hdeg₃ hcoeff₃

noncomputable abbrev Y₃ : A₃ := algebraMap (AdjoinRoot g₃) A₃ (AdjoinRoot.root g₃)

noncomputable abbrev T₃ : A₃ := AdjoinRoot.root _

theorem hY₃ : Y₃ ^ 3 = 2 := by
  have h := AdjoinRoot.eval₂_root g₃
  simp only [g₃, Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
  rw [Y₃, ← map_pow, sub_eq_zero.mp h]
  exact (congrArg (algebraMap (AdjoinRoot g₃) A₃) (map_ofNat _ 2)).trans (map_ofNat _ 2)

theorem hT₃ : T₃ ^ 3 = 0 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 3 : Polynomial (AdjoinRoot g₃))
  simpa only [Polynomial.eval₂_X_pow] using h

theorem bas₃ (a b' : Fin 3) : b₃ (finProdFinEquiv (b', a)) = Y₃ ^ (a : ℕ) * T₃ ^ (b' : ℕ) := by
  rw [TruncatedPolynomialAlgebrasOverFieldExtensions.basis_apply, Algebra.smul_def,
    monicQuotientBasis_apply, TruncatedPolynomialAlgebrasOverFieldExtensions.basisOverExtension,
    monicQuotientBasis_apply, map_pow]

/-- The element with coordinates `c b a` at index `3b + a`. -/
noncomputable def el₃ (c : Fin 3 → Fin 3 → ℚ) : A₃ :=
  ∑ b', ∑ a, c b' a • b₃ (finProdFinEquiv (b', a))

theorem repr_el₃ (c : Fin 3 → Fin 3 → ℚ) (b' a : Fin 3) :
    b₃.repr (el₃ c) (finProdFinEquiv (b', a)) = c b' a := by
  rw [el₃, ← Fintype.sum_prod_type', ← Equiv.sum_comp finProdFinEquiv.symm]
  simp only [Prod.mk.eta, Equiv.apply_symm_apply, b₃.repr_sum_self, Equiv.symm_apply_apply]

theorem repr_vec₃ (c : Fin 3 → Fin 3 → ℚ) :
    ⇑(b₃.repr (el₃ c)) = fun o => c (finProdFinEquiv.symm o).1 (finProdFinEquiv.symm o).2 := by
  funext o
  obtain ⟨⟨b', a⟩, rfl⟩ := (finProdFinEquiv : Fin 3 × Fin 3 ≃ Fin (3 * 3)).surjective o
  rw [repr_el₃, Equiv.symm_apply_apply]

theorem el₃_eq (c : Fin 3 → Fin 3 → ℚ) :
    el₃ c = ∑ b' : Fin 3, ∑ a : Fin 3, algebraMap ℚ A₃ (c b' a) * Y₃ ^ (a : ℕ) * T₃ ^ (b' : ℕ) := by
  simp only [el₃, bas₃, Algebra.smul_def, mul_assoc]

/-- `simp` does not apply `map_ofNat` to rational numerals here, so the numerals that occur are
listed. -/
theorem num₃ : algebraMap ℚ A₃ 2 = 2 ∧ algebraMap ℚ A₃ 3 = 3 ∧ algebraMap ℚ A₃ 4 = 4 ∧
    algebraMap ℚ A₃ 6 = 6 ∧ algebraMap ℚ A₃ 8 = 8 :=
  ⟨map_ofNat _ 2, map_ofNat _ 3, map_ofNat _ 4, map_ofNat _ 6, map_ofNat _ 8⟩

/-- The elements `u` and `v`. -/
noncomputable abbrev u₃ : A₃ := el₃ ![![-1, 1, 0], ![2, 0, -1], ![0, 1, 0]]

noncomputable abbrev v₃ : A₃ := el₃ ![![2, 0, 1], ![1, 0, 0], ![3, -1, 0]]

theorem u₃_eq : u₃ = (-1 + Y₃) + (2 - Y₃ ^ 2) * T₃ + Y₃ * T₃ ^ 2 := by
  rw [u₃, el₃_eq]
  simp [Fin.sum_univ_three, num₃]
  ring

example : truncatedPolynomialMultiplicationOverFieldExtensions 3 ℚ g₃ u₃ v₃ =
    el₃ ![![0, 2, -1], ![3, -1, 0], ![1, 6, -2]] := by
  rw [truncatedPolynomialMultiplicationOverFieldExtensions, LinearMap.mul_apply', u₃_eq, v₃,
    el₃_eq, el₃_eq]
  simp [Fin.sum_univ_three, num₃]
  linear_combination (T₃ ^ 3 + T₃ ^ 2 - T₃ * Y₃ + 1) * hY₃ +
    (-T₃ * Y₃ ^ 2 + 3 * T₃ * Y₃ - 3 * Y₃ ^ 2 - Y₃ + 8) * hT₃

theorem sq₃ : u₃ * u₃ = el₃ ![![1, -2, 1], ![-8, 4, 2], ![4, 0, -2]] := by
  rw [u₃_eq, el₃_eq]
  simp [Fin.sum_univ_three, num₃]
  linear_combination (-2 * T₃ ^ 3 + T₃ ^ 2 * Y₃ - 2 * T₃) * hY₃ +
    (T₃ * Y₃ ^ 2 + 4 * Y₃ - 4) * hT₃

example (b' a : Fin 3) : eval (fun o => ![![(-1 : ℚ), 1, 0], ![2, 0, -1], ![0, 1, 0]]
    (finProdFinEquiv.symm o).1 (finProdFinEquiv.symm o).2)
      (truncatedPolynomialSquaringOverFieldExtensions 3 3 ℚ g₃ hdeg₃ hcoeff₃
        (finProdFinEquiv (b', a))) = ![![1, -2, 1], ![-8, 4, 2], ![4, 0, -2]] b' a := by
  have e := eval_diagonalPolynomial b₃ b₃ (LinearMap.mul ℚ A₃) u₃ (finProdFinEquiv (b', a))
  rw [repr_vec₃, LinearMap.mul_apply', sq₃, repr_el₃] at e
  exact e

example :
    let P := mulMatrixPolynomial b₃
    let N := P.adjugate.mulVec fun o => C (b₃.repr 1 o)
    let pt := fun o => ![![(-1 : ℚ), 1, 0], ![2, 0, -1], ![0, 1, 0]] (finProdFinEquiv.symm o).1
      (finProdFinEquiv.symm o).2
    (∀ k, truncatedPolynomialInverseOverFieldExtensions 3 3 ℚ g₃ hdeg₃ hcoeff₃ k =
        algebraMap _ (StraightLine.Division.RatFun (3 * 3) ℚ) (N k) / algebraMap _ _ P.det) ∧
      aeval pt P.det ≠ 0 ∧
      ∀ b' a, aeval pt (N (finProdFinEquiv (b', a))) =
        aeval pt P.det * ![![1, 1, 1], ![-2, -2, -1], ![-2, -3, -2]] b' a := by
  have hinv : u₃ * el₃ ![![1, 1, 1], ![-2, -2, -1], ![-2, -3, -2]] = 1 := by
    rw [u₃_eq, el₃_eq]
    simp [Fin.sum_univ_three, num₃]
    linear_combination (-2 * T₃ ^ 4 + 2 * T₃ ^ 3 * Y₃ + 2 * T₃ ^ 3 + T₃ ^ 2 * Y₃ + T₃ ^ 2 -
      T₃ * Y₃ - 2 * T₃ + 1) * hY₃ +
      (-3 * T₃ * Y₃ ^ 2 - 2 * T₃ * Y₃ - 4 * T₃ - 4 * Y₃ ^ 2 - 4 * Y₃) * hT₃
  have h := inverseRational_spec b₃ _ _ hinv (by rw [mul_comm]; exact hinv)
  rw [repr_vec₃] at h
  refine ⟨h.1, h.2.1, fun b' a => ?_⟩
  rw [h.2.2, repr_el₃]

end Cubic

end Catalogue.Tests.TruncatedPolynomialAlgebrasOverFieldExtensions
