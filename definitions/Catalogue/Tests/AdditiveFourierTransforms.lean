import Catalogue.Maps.AdditiveFourierTransformInTheLinChungHanBasis
import Mathlib.Algebra.Field.ZMod

/-! Checks of the additive Fourier transforms against the records M001285 and M001286, with values
computed outside Lean from the records' formulas. The definitions accept every field; the checks
use `ZMod 7`, where the arithmetic is computable, with `k = 2`, `v = (1, 3)`, and `β = 2`, so that
`ω = (0, 1, 3, 4)` and the points are `β + ω_l = 2, 3, 5, 6`. The polynomial `1 + 2x + x^3` takes
the values `(6, 6, 3, 5)` there. With `W_0(x) = x`, `W_1(x) = x(x - 1)`, `W_0(v_0) = 1`, and
`W_1(v_1) = 6`, the basis polynomials are `X_0 = 1`, `X_1 = x`, `X_2 = x(x - 1)/6`, and
`X_3 = x^2(x - 1)/6`, and `[d]` for `d = (3, 1, 4, 2)` takes the values `(3, 2, 1, 5)`. A second
section checks both transforms over `GF(8)`, in characteristic `2`. -/

namespace Catalogue.Tests.AdditiveFourierTransforms

open Catalogue

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

example : additiveFourierTransform 2 (ZMod 7) ![1, 3] 2 ![1, 2, 0, 1] = ![6, 6, 3, 5] := by
  decide

example : (fun l : Fin 4 => subspacePoint (![1, 3] : Fin 2 → ZMod 7) l) = ![0, 1, 3, 4] := by
  decide

theorem w1 : subspaceVanishing (![1, 3] : Fin 2 → ZMod 7) 1 3 = 6 := by decide

theorem w0 : subspaceVanishing (![1, 3] : Fin 2 → ZMod 7) 0 1 = 1 := by decide

example : additiveFourierTransformInTheLinChungHanBasis 2 (ZMod 7) ![1, 3] 2 ![3, 1, 4, 2] =
    ![3, 2, 1, 5] := by
  have hinv : (6 : ZMod 7)⁻¹ = 6 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  have h0 : subspaceVanishing (![1, 3] : Fin 2 → ZMod 7) ((0 : Fin 2) : ℕ) (![1, 3] 0) = 1 := w0
  have h1 : subspaceVanishing (![1, 3] : Fin 2 → ZMod 7) ((1 : Fin 2) : ℕ) (![1, 3] 1) = 6 := w1
  funext l
  simp only [additiveFourierTransformInTheLinChungHanBasis, Matrix.mulVecLin_apply,
    Matrix.mulVec, dotProduct, Matrix.of_apply, linChungHanPoly, Fin.prod_univ_two, h0, h1,
    div_eq_mul_inv, inv_one, hinv]
  revert l
  decide

/-! Characteristic `2`: `F = GF(8) = ZMod 2[y]/(y^3 + y + 1)`, `k = 2`, `v = (1, y)`, and `β = y`,
so that `ω = (0, 1, y, 1 + y)` and the points are `β + ω_l = y, 1 + y, 0, 1`. -/

section CharacteristicTwo

/-- The polynomial `y^3 + y + 1` over `ZMod 2`. -/
noncomputable abbrev h₈ : Polynomial (ZMod 2) := Polynomial.X ^ 3 + Polynomial.X + 1

theorem h₈_irreducible : Irreducible h₈ := by
  have hm : h₈.Monic := by unfold h₈; monicity!
  have hd : h₈.natDegree = 3 := by unfold h₈; compute_degree!
  rw [hm.irreducible_iff_roots_eq_zero_of_degree_le_three (by rw [hd]; norm_num) hd.le]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  rw [Polynomial.mem_roots hm.ne_zero, Polynomial.IsRoot, h₈] at hx
  simp only [Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_one] at hx
  revert x
  decide

instance : Fact (Irreducible h₈) := ⟨h₈_irreducible⟩

/-- The field `GF(8)`. -/
abbrev F₈ : Type := AdjoinRoot h₈

/-- The class `y` of the variable. -/
noncomputable abbrev y : F₈ := AdjoinRoot.root h₈

theorem two₈ : (2 : F₈) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) F₈) 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl,
    map_zero]

theorem hy : y ^ 3 = y + 1 := by
  have e := AdjoinRoot.eval₂_root h₈
  simp only [h₈, Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one] at e
  linear_combination e - (y + 1) * two₈

theorem tb : Nat.testBit 0 0 = false ∧ Nat.testBit 0 1 = false ∧ Nat.testBit 1 0 = true ∧
    Nat.testBit 1 1 = false ∧ Nat.testBit 2 0 = false ∧ Nat.testBit 2 1 = true ∧
    Nat.testBit 3 0 = true ∧ Nat.testBit 3 1 = true := by
  decide

theorem sum4 {M : Type*} [AddCommMonoid M] (g : Fin (2 ^ 2) → M) :
    ∑ i, g i = g ⟨0, by decide⟩ + g ⟨1, by decide⟩ + g ⟨2, by decide⟩ + g ⟨3, by decide⟩ :=
  Fin.sum_univ_four g

/-- The polynomial `1 + x + x^3` takes the values `(0, y + y^2, 1, 1)` at the points. -/
example (l : Fin 4) :
    additiveFourierTransform 2 F₈ ![1, y] y ![1, 1, 0, 1] l = ![0, y + y ^ 2, 1, 1] l := by
  simp only [additiveFourierTransform, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, sum4, subspacePoint, Fin.sum_univ_two]
  fin_cases l
  · simp
    linear_combination hy + (y + 1) * two₈
  · simp [tb]
    linear_combination hy + (y ^ 2 + 2 * y + 2) * two₈
  · simp [tb]
    linear_combination 8 * hy + (5 * y + 4) * two₈
  · simp [tb]
    linear_combination 8 * hy + (6 * y ^ 2 + 8 * y + 5) * two₈

/-- `W_1(v_1) = y(y - 1)`, whose inverse is `1 + y`. -/
theorem w1₈ : subspaceVanishing (![1, y] : Fin 2 → F₈) ((1 : Fin 2) : ℕ) (![1, y] 1) =
    y * (y - 1) := by
  simp [subspaceVanishing, Finset.prod_range_succ, subspacePoint, tb]

theorem w0₈ : subspaceVanishing (![1, y] : Fin 2 → F₈) ((0 : Fin 2) : ℕ) (![1, y] 0) = 1 := by
  simp [subspaceVanishing, subspacePoint]

theorem inv₈ : (y * (y - 1))⁻¹ = y + 1 :=
  inv_eq_of_mul_eq_one_right (by linear_combination hy)

/-- With `X_0 = 1`, `X_1 = x`, `X_2 = x(x - 1)(1 + y)`, and `X_3 = x^2(x - 1)(1 + y)`, `[d]` for
`d = (1, 0, 1, 1)` takes the values `(y, 1 + y, 1, 1)` at the points. -/
example (l : Fin 4) :
    additiveFourierTransformInTheLinChungHanBasis 2 F₈ ![1, y] y ![1, 0, 1, 1] l =
      ![y, 1 + y, 1, 1] l := by
  simp only [additiveFourierTransformInTheLinChungHanBasis, Matrix.mulVecLin_apply, Matrix.mulVec,
    dotProduct, Matrix.of_apply, sum4, linChungHanPoly, Fin.prod_univ_two, w0₈, w1₈,
    div_eq_mul_inv, inv_one, inv₈]
  fin_cases l
  · simp [tb, subspaceVanishing, Finset.prod_range_succ, subspacePoint]
    linear_combination (y + 1) * hy + two₈
  · simp [tb, subspaceVanishing, Finset.prod_range_succ, subspacePoint]
    linear_combination (y + 4) * hy + (3 * y ^ 2 + 3 * y + 2) * two₈
  · simp [tb, subspaceVanishing, Finset.prod_range_succ, subspacePoint]
    linear_combination (8 * y + 8) * hy + (3 * y ^ 2 + 7 * y + 4) * two₈
  · simp [tb, subspaceVanishing, Finset.prod_range_succ, subspacePoint]
    linear_combination (8 * y + 20) * hy + (12 * y ^ 2 + 16 * y + 10) * two₈

end CharacteristicTwo

end Catalogue.Tests.AdditiveFourierTransforms
