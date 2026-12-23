import OpenTanuki.Catalogue.LeibnizZinbiel
import OpenTanuki.Border.Degeneration
import Mathlib.Basic.Complex.Basic

/-! Two small algebras whose border rank is below their tensor rank. The Leibniz algebra
`L³₄(0)` has products `e_2 e_3 = e_2`, `e_3 e_2 = -e_2`, `e_3 e_3 = e_1`, and the null-filiform
Zinbiel algebra `Z³₁` has products `e_1 e_1 = e_2`, `e_1 e_2 = e_3`, `e_2 e_1 = 2 e_3`. Each has
a polynomial degeneration of length two over the complex numbers, and its first flattening has
rank two, so each has border rank two. -/

namespace OpenTanuki

open Polynomial

namespace SmallDegenerations

/-- The variable `t` in the field of rational functions over the complex numbers. -/
noncomputable def tC : FractionRing ℂ[X] := algebraMap ℂ[X] _ X

theorem algebraMap_X_eq : algebraMap ℂ[X] (FractionRing ℂ[X]) X = tC := rfl

theorem algebraMap_C_eq (c : ℂ) :
    algebraMap ℂ[X] (FractionRing ℂ[X]) (C c) = algebraMap ℂ (FractionRing ℂ[X]) c := by
  rw [IsScalarTower.algebraMap_apply ℂ ℂ[X] (FractionRing ℂ[X]), Polynomial.algebraMap_eq]

theorem tC_ne_zero : tC ≠ 0 := by
  intro h
  exact X_ne_zero (IsFractionRing.injective ℂ[X] (FractionRing ℂ[X]) (h.trans (map_zero _).symm))

end SmallDegenerations

open SmallDegenerations

namespace Tensor

/-- The null-filiform Zinbiel algebra of dimension `d`, with products
`e_i e_j = binom(i + j - 1, j) e_{i+j}` when `i + j ≤ d` and zero otherwise. -/
def nullFiliformZinbiel {R : Type*} [CommRing R] (d : ℕ) : Tensor d d d R := fun i j o =>
  if o.val = i.val + j.val + 1 then ((i.val + j.val + 1).choose (j.val + 1) : R) else 0

/-- The Leibniz algebra `L³₄(0)` has border rank two over the complex numbers. -/
theorem borderRank_leibnizL34_zero : borderRank (leibnizL34 (R := ℂ) 0) = 2 := by
  apply le_antisymm
  · refine HasPolynomialDegeneration.borderRank_le
      ⟨fun i j o => C (leibnizL34 (R := ℂ) 0 i j o) +
          X * C (if i = 1 ∧ j = 2 ∧ o = 0 then 1 else if i = 2 ∧ j = 1 ∧ o = 0 then -1
            else if i = 1 ∧ j = 1 ∧ o = 1 then -1 else 0) -
          X ^ 2 * C (if i = 1 ∧ j = 1 ∧ o = 0 then 1 else 0),
        fun i j o => by simp [apply_ite (Polynomial.eval (0 : ℂ))], ⟨
        { a := ![![0, tC, 1], ![0, 0, 1]]
          b := ![![0, -tC, 1], ![0, 0, 1]]
          c := ![![1, 1 / tC, 0], ![0, -1 / tC, 0]]
          coefficients := fun i j o => ?_ }⟩⟩
    have hX := tC_ne_zero
    fin_cases i <;> fin_cases j <;> fin_cases o <;>
      simp [leibnizL34, Fin.sum_univ_two, algebraMap_X_eq] <;> field_simp
    all_goals ring
  · have e : leibnizL34 (R := ℂ) 0 = fun i j o => ((leibnizL34 (R := ℤ) 0 i j o : ℤ) : ℂ) := by
      rw [leibnizL34_cast]
      simp
    rw [e]
    exact le_borderRank_of_int_first ℂ (leibnizL34 (R := ℤ) 0) ![1, 2] ![(2, 1), (2, 0)]
      ![![1, 0], ![0, 1]] 1 (by decide) (by norm_num)

/-- The null-filiform Zinbiel algebra `Z³₁` has border rank two over the complex numbers. -/
theorem borderRank_nullFiliformZinbiel_three : borderRank (nullFiliformZinbiel (R := ℂ) 3) = 2 := by
  apply le_antisymm
  · refine HasPolynomialDegeneration.borderRank_le
      ⟨fun i j o => C (nullFiliformZinbiel (R := ℂ) 3 i j o) +
          X * C (if i = 0 ∧ j = 1 ∧ o = 1 then 1 else if i = 1 ∧ j = 0 ∧ o = 1 then 2
            else if i = 1 ∧ j = 1 ∧ o = 2 then 2 else 0) +
          X ^ 2 * C (if i = 1 ∧ j = 1 ∧ o = 1 then 2 else 0),
        fun i j o => by simp, ⟨
        { a := ![![1, 2 * tC, 0], ![1, 0, 0]]
          b := ![![1, tC, 0], ![1, 0, 0]]
          c := ![![0, 1, 1 / tC], ![0, 0, -1 / tC]]
          coefficients := fun i j o => ?_ }⟩⟩
    have hX := tC_ne_zero
    fin_cases i <;> fin_cases j <;> fin_cases o <;>
      simp [nullFiliformZinbiel, Fin.sum_univ_two, algebraMap_X_eq, Nat.choose, map_ofNat] <;>
      field_simp
    all_goals ring
  · have e : nullFiliformZinbiel (R := ℂ) 3 =
        fun i j o => ((nullFiliformZinbiel (R := ℤ) 3 i j o : ℤ) : ℂ) := by
      funext i j o
      simp only [nullFiliformZinbiel]
      split_ifs <;> simp
    rw [e]
    exact le_borderRank_of_int_first ℂ (nullFiliformZinbiel (R := ℤ) 3) ![0, 1] ![(0, 1), (0, 2)]
      ![![2, 0], ![0, 1]] 2 (by decide) (by norm_num)

end Tensor

end OpenTanuki
