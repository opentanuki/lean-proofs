import Catalogue.FiniteFieldExtensions

/-! Checks of the finite field extension definitions against the records O000118, M000318,
M000672, M000673, M000674, M000675, and M000676, for the field with `27` elements
`K[y]/(y^3 + 2y + 1)` over `K := ZMod 3`. The values were computed outside Lean by reducing
products of polynomials over `ℤ` modulo `y^3 + 2y + 1` and `3`: the products of basis elements,
a product and a square, the Frobenius image `a^3 = ∑ a_i (y^3)^i`, the norm `a a^3 a^9` and the
trace `a + a^3 + a^9`, which agree with `det(M_a)` and `tr(M_a)`, and the inverse `a^25`. Each
identity in `K[y]/(g)` is checked as a combination of `y^3 + 2y + 1` and `3` with coefficients
computed outside Lean. -/

namespace Catalogue.Tests.FiniteFieldExtensions

open Catalogue OpenTanuki MvPolynomial Module

/-- The polynomial `g := y^3 + 2y + 1` over `ZMod 3`. -/
noncomputable abbrev g : Polynomial (ZMod 3) :=
  Polynomial.X ^ 3 + Polynomial.C 2 * Polynomial.X + 1

theorem hdeg : g.degree ≤ 3 := by
  unfold g
  compute_degree!

theorem hcoeff : g.coeff 3 = 1 := by
  simp [g, Polynomial.coeff_X_pow, Polynomial.coeff_one]

noncomputable abbrev b : Basis (Fin 3) (ZMod 3) (FiniteFieldExtensions (ZMod 3) g) :=
  FiniteFieldExtensions.basis 3 (ZMod 3) g hdeg hcoeff

/-- The class `y` of the variable. -/
noncomputable abbrev y : FiniteFieldExtensions (ZMod 3) g := AdjoinRoot.root g

theorem hrel : y ^ 3 = -2 * y - 1 := by
  have h := AdjoinRoot.eval₂_root g
  simp only [g, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X_pow,
    Polynomial.eval₂_X, Polynomial.eval₂_C, Polynomial.eval₂_one] at h
  rw [show AdjoinRoot.of g 2 = 2 from map_ofNat _ 2] at h
  linear_combination h

theorem hp : (3 : FiniteFieldExtensions (ZMod 3) g) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 3) (FiniteFieldExtensions (ZMod 3) g)) 3,
    show (OfNat.ofNat 3 : ZMod 3) = 0 from rfl, map_zero]

theorem basis_apply (i : Fin 3) : b i = y ^ (i : ℕ) :=
  monicQuotientBasis_apply _ _ _ _ i

theorem b0 : b 0 = 1 := by rw [basis_apply, Fin.val_zero, pow_zero]

theorem b1 : b 1 = y := by rw [basis_apply, Fin.val_one, pow_one]

theorem b2 : b 2 = y ^ 2 := by rw [basis_apply, Fin.val_two]

/-- The element with integer coordinates `c₀, c₁, c₂` is `c₀ + c₁ y + c₂ y^2`. -/
theorem elem (c₀ c₁ c₂ : ℤ) :
    b.equivFun.symm ![(c₀ : ZMod 3), c₁, c₂] =
      (c₀ : FiniteFieldExtensions (ZMod 3) g) + c₁ * y + c₂ * y ^ 2 := by
  rw [Basis.equivFun_symm_apply, Fin.sum_univ_three, b0, b1, b2]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Algebra.smul_def, mul_one, map_intCast]

theorem repr_elem (v : Fin 3 → ZMod 3) : b.repr (b.equivFun.symm v) = v := by
  funext i
  rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-! Products of basis elements: `y y^2 = 2 + y` and `y^2 y^2 = 2y + y^2`. -/

example : b 1 * b 1 = b 2 := by
  rw [b1, b2]
  ring

example : b 1 * b 2 = 2 * b 0 + b 1 := by
  rw [b0, b1, b2]
  linear_combination (1) * hrel + ((-1) + (-1) * y) * hp

example : b 2 * b 2 = 2 * b 1 + b 2 := by
  rw [b1, b2]
  linear_combination ((1) * y) * hrel + ((-1) * y + (-1) * y ^ 2) * hp

/-- The element `a := 1 + 2y + y^2`. -/
noncomputable abbrev a : FiniteFieldExtensions (ZMod 3) g := b.equivFun.symm ![1, 2, 1]

theorem a_eq : a = 1 + 2 * y + y ^ 2 := by
  have h := elem 1 2 1
  push_cast at h
  rw [a, h]
  ring

/-! Multiplication: `(1 + 2y + y^2)(2 + y^2) = 2y + y^2`. -/

example : finiteFieldMultiplication (ZMod 3) g a (b.equivFun.symm ![2, 0, 1]) =
    b.equivFun.symm ![0, 2, 1] := by
  have h' := elem 2 0 1
  have h'' := elem 0 2 1
  push_cast at h' h''
  rw [finiteFieldMultiplication, LinearMap.mul_apply', a_eq, h', h'']
  linear_combination ((2) + (1) * y) * hrel + ((-1) * y) * hp

/-! Squaring: the coordinates of `a^2` are `(0, 1, 1)`. -/

example : (fun k => eval ![1, 2, 1] (finiteFieldSquaring 3 (ZMod 3) g hdeg hcoeff k)) =
    ![0, 1, 1] := by
  have hsq : a * a = b.equivFun.symm ![0, 1, 1] := by
    have h' := elem 0 1 1
    push_cast at h'
    rw [a_eq, h']
    linear_combination ((4) + (1) * y) * hrel + ((-1) + (-2) * y + (1) * y ^ 2) * hp
  funext k
  have e := eval_diagonalPolynomial b b (LinearMap.mul (ZMod 3) (FiniteFieldExtensions (ZMod 3) g))
    a k
  rw [repr_elem, LinearMap.mul_apply', hsq, repr_elem] at e
  exact e

/-! The Frobenius map: `σ(a) = a^3 = y^2`, which is also `∑ a_i (y^3)^i`. -/

example : finiteFieldFrobenius (ZMod 3) g a = b.equivFun.symm ![0, 0, 1] := by
  have h' := elem 0 0 1
  push_cast at h'
  rw [finiteFieldFrobenius, AlgHom.toLinearMap_apply, FiniteField.frobeniusAlgHom_apply,
    ZMod.card, a_eq, h']
  linear_combination ((7) + (13) * y + (6) * y ^ 2 + (1) * y ^ 3) * hrel +
    ((-2) + (-7) * y + (-6) * y ^ 2) * hp

/-! The columns `a`, `a y`, `a y^2` of the matrix `M_a`, whose trace is `1 + 2 + 2 = 2` and whose
determinant is `1`, the values of `a + a^3 + a^9` and `a a^3 a^9`. -/

theorem col0 : a * b 0 = b.equivFun.symm ![1, 2, 1] := by
  rw [b0, mul_one]

theorem col1 : a * b 1 = b.equivFun.symm ![2, 2, 2] := by
  have h' := elem 2 2 2
  push_cast at h'
  rw [b1, a_eq, h']
  linear_combination (1) * hrel + ((-1) + (-1) * y) * hp

theorem col2 : a * b 2 = b.equivFun.symm ![1, 1, 2] := by
  have h' := elem 1 1 2
  push_cast at h'
  rw [b2, a_eq, h']
  linear_combination ((2) + (1) * y) * hrel + ((-1) + (-2) * y + (-1) * y ^ 2) * hp

example : finiteFieldTrace 3 (ZMod 3) g hdeg hcoeff a 0 = 2 := by
  rw [finiteFieldTrace, traceForm_apply, Fin.sum_univ_three, col0, col1, col2]
  simp only [repr_elem]
  decide

example : aeval (![1, 2, 1] : Fin 3 → ZMod 3) (finiteFieldNorm 3 (ZMod 3) g hdeg hcoeff 0) = 1 := by
  have e := aeval_normPolynomial b a 0
  rw [repr_elem] at e
  rw [finiteFieldNorm]
  refine e.trans ?_
  rw [Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, col0, col1, col2, repr_elem]
  decide

/-! The inverse of `a` is `a^25 = 2 + 2y^2`. -/

example :
    let P := mulMatrixPolynomial b
    let N := P.adjugate.mulVec fun o => C (b.repr 1 o)
    (∀ k, finiteFieldInverse 3 (ZMod 3) g hdeg hcoeff k =
        algebraMap _ (StraightLine.Division.RatFun 3 (ZMod 3)) (N k) / algebraMap _ _ P.det) ∧
      aeval (![1, 2, 1] : Fin 3 → ZMod 3) P.det ≠ 0 ∧
      ∀ k, aeval (![1, 2, 1] : Fin 3 → ZMod 3) (N k) =
        aeval (![1, 2, 1] : Fin 3 → ZMod 3) P.det * ![2, 0, 2] k := by
  have hinv : a * b.equivFun.symm ![2, 0, 2] = 1 := by
    have h' := elem 2 0 2
    push_cast at h'
    rw [a_eq, h']
    linear_combination ((4) + (2) * y) * hrel + ((-1) + (-2) * y) * hp
  have h := inverseRational_spec b _ _ hinv (by rw [mul_comm]; exact hinv)
  rw [repr_elem, repr_elem] at h
  exact h

/-! A base field that is not a prime field: `K := GF(4) = ZMod 2[z]/(z^2 + z + 1)` with `ω := z`,
and `L := K[y]/(y^2 + y + ω)`, the field with `16` elements, where `q = 4`. The values, computed
outside Lean, are `σ(y) = y^4 = y + 1` (while `y^2 = y + ω`), `Tr(y) = y + y^4 = 1`,
`N(y) = y · y^4 = ω`, `(1 + y)(ω + y) = ωy`, and `y⁻¹ = (1 + ω) + (1 + ω)y`. -/

section GF4

/-- The polynomial `z^2 + z + 1` over `ZMod 2`. -/
noncomputable abbrev f₄ : Polynomial (ZMod 2) := Polynomial.X ^ 2 + Polynomial.X + 1

theorem f₄_irreducible : Irreducible f₄ := by
  have hm : f₄.Monic := by unfold f₄; monicity!
  have hd : f₄.natDegree = 2 := by unfold f₄; compute_degree!
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hd]) (by rw [hd]; norm_num)]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  rw [Polynomial.mem_roots hm.ne_zero, Polynomial.IsRoot, f₄] at hx
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hx
  revert x
  decide

instance : Fact (Irreducible f₄) := ⟨f₄_irreducible⟩

/-- The field `GF(4)`. -/
abbrev K₄ : Type := AdjoinRoot f₄

noncomputable abbrev b₄ : Basis (Fin 2) (ZMod 2) K₄ :=
  monicQuotientBasis f₄ 2 (by unfold f₄; compute_degree!)
    (by simp [f₄, Polynomial.coeff_X, Polynomial.coeff_one])

noncomputable instance : Fintype K₄ := Fintype.ofEquiv (Fin 2 → ZMod 2) b₄.equivFun.symm.toEquiv

theorem card_K₄ : Fintype.card K₄ = 4 := by
  rw [Fintype.card_congr b₄.equivFun.toEquiv]
  simp

/-- The element `ω` of `GF(4)`. -/
noncomputable abbrev ω : K₄ := AdjoinRoot.root f₄

/-- The polynomial `g := y^2 + y + ω` over `GF(4)`. -/
noncomputable abbrev g₄ : Polynomial K₄ := Polynomial.X ^ 2 + Polynomial.X + Polynomial.C ω

theorem g₄_deg : g₄.degree ≤ 2 := by
  unfold g₄
  compute_degree!

theorem g₄_coeff : g₄.coeff 2 = 1 := by
  simp [g₄, Polynomial.coeff_X]

abbrev L : Type := FiniteFieldExtensions K₄ g₄

noncomputable abbrev bL : Basis (Fin 2) K₄ L := FiniteFieldExtensions.basis 2 K₄ g₄ g₄_deg g₄_coeff

/-- The class `y` and the image `Ω` of `ω` in `L`. -/
noncomputable abbrev Y : L := AdjoinRoot.root g₄

noncomputable abbrev Ω : L := algebraMap K₄ L ω

theorem two_L : (2 : L) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) L) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]

theorem hω : Ω ^ 2 = Ω + 1 := by
  have h := AdjoinRoot.eval₂_root f₄
  simp only [f₄, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one] at h
  have h' := congrArg (algebraMap K₄ L) h
  simp only [map_add, map_pow, map_one, map_zero] at h'
  linear_combination h' - (Ω + 1) * two_L

theorem hY : Y ^ 2 = Y + Ω := by
  have h := AdjoinRoot.eval₂_root g₄
  simp only [g₄, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_C] at h
  rw [← AdjoinRoot.algebraMap_eq] at h
  linear_combination h - (Y + Ω) * two_L

theorem bL0 : bL 0 = 1 :=
  (monicQuotientBasis_apply _ _ _ _ 0).trans (by rw [Fin.val_zero, pow_zero])

theorem bL1 : bL 1 = Y :=
  (monicQuotientBasis_apply _ _ _ _ 1).trans (by rw [Fin.val_one, pow_one])

theorem elemL (c₀ c₁ : K₄) :
    bL.equivFun.symm ![c₀, c₁] = algebraMap K₄ L c₀ + algebraMap K₄ L c₁ * Y := by
  rw [Basis.equivFun_symm_apply, Fin.sum_univ_two, bL0, bL1]
  simp [Algebra.smul_def]

theorem repr_elemL (v : Fin 2 → K₄) : bL.repr (bL.equivFun.symm v) = v := by
  funext i
  rw [← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-- The Frobenius map is `a ↦ a^4`: `σ(y) = y + 1`, while `y^2 = y + ω`. -/
example : finiteFieldFrobenius K₄ g₄ Y = Y + 1 ∧ Y ^ 2 ≠ Y + 1 := by
  constructor
  · rw [finiteFieldFrobenius, AlgHom.toLinearMap_apply, FiniteField.frobeniusAlgHom_apply,
      card_K₄]
    linear_combination (Y ^ 2 + Y + Ω + 1) * hY + hω + (Y * Ω + Ω) * two_L
  · intro h
    have h1 : Ω = 1 := by linear_combination h - hY
    have e1 : Ω = bL.equivFun.symm ![ω, 0] := by rw [elemL]; simp [Ω]
    have e2 : (1 : L) = bL.equivFun.symm ![1, 0] := by rw [elemL]; simp
    have h3 := congrArg (fun z => bL.repr z 0) (e1.symm.trans (h1.trans e2))
    simp only [repr_elemL, Matrix.cons_val_zero] at h3
    have hb : b₄ 1 ≠ b₄ 0 := b₄.injective.ne (by decide)
    rw [monicQuotientBasis_apply, monicQuotientBasis_apply, Fin.val_one, Fin.val_zero, pow_one,
      pow_zero] at hb
    exact hb h3

/-- Multiplication: `(1 + y)(ω + y) = ωy`. -/
example : finiteFieldMultiplication K₄ g₄ (1 + Y) (Ω + Y) = Ω * Y := by
  rw [finiteFieldMultiplication, LinearMap.mul_apply']
  linear_combination hY + (Y + Ω) * two_L

theorem colY0 : Y * bL 0 = bL.equivFun.symm ![0, 1] := by
  rw [bL0, mul_one, elemL]
  simp

theorem colY1 : Y * bL 1 = bL.equivFun.symm ![ω, 1] := by
  rw [bL1, elemL]
  simp only [map_one, one_mul]
  linear_combination hY

/-- The trace `Tr(y) = 1`. -/
example : finiteFieldTrace 2 K₄ g₄ g₄_deg g₄_coeff Y 0 = 1 := by
  rw [finiteFieldTrace, traceForm_apply, Fin.sum_univ_two, colY0, colY1, repr_elemL,
    repr_elemL]
  simp

/-- The norm `N(y) = ω`. -/
example : aeval (bL.repr Y) (finiteFieldNorm 2 K₄ g₄ g₄_deg g₄_coeff 0) = ω := by
  rw [finiteFieldNorm, aeval_normPolynomial, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, LinearMap.mulLeft_apply, colY0, colY1, repr_elemL]
  have h2 : (2 : K₄) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 2) K₄) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl,
      map_zero]
  simp
  linear_combination -ω * h2

/-- The inverse `y⁻¹ = (1 + ω) + (1 + ω)y`, from `y((1 + ω) + (1 + ω)y) = 1`. -/
example :
    let P := mulMatrixPolynomial bL
    let N := P.adjugate.mulVec fun o => C (bL.repr 1 o)
    (∀ k, finiteFieldInverse 2 K₄ g₄ g₄_deg g₄_coeff k =
        algebraMap _ (StraightLine.Division.RatFun 2 K₄) (N k) / algebraMap _ _ P.det) ∧
      aeval (bL.repr Y) P.det ≠ 0 ∧
      ∀ k, aeval (bL.repr Y) (N k) = aeval (bL.repr Y) P.det * ![1 + ω, 1 + ω] k := by
  have hinv : Y * bL.equivFun.symm ![1 + ω, 1 + ω] = 1 := by
    rw [elemL]
    simp only [map_add, map_one]
    linear_combination (Ω + 1) * hY + hω + (Y + Ω + Y * Ω) * two_L
  have h := inverseRational_spec bL _ _ hinv (by rw [mul_comm]; exact hinv)
  rw [repr_elemL] at h
  exact h

end GF4

end Catalogue.Tests.FiniteFieldExtensions
