import Catalogue.JordanSuperalgebrasDt
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Border.Degeneration
import OpenTanuki.Bilinear.Quantities
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Basic.Complex.Basic

namespace JordanSuperalgebrasDt.R004203
open OpenTanuki Catalogue Polynomial

/-- The variable `t` in the field of rational functions over `F`. -/
noncomputable def tF (F : Type*) [Field F] : FractionRing F[X] := algebraMap F[X] _ X

theorem tF_ne_zero (F : Type*) [Field F] : tF F ≠ 0 := by
  intro h
  exact X_ne_zero (IsFractionRing.injective F[X] (FractionRing F[X]) (h.trans (map_zero _).symm))

theorem algebraMap_C_eq (F : Type*) [Field F] (c : F) :
    algebraMap F[X] (FractionRing F[X]) (Polynomial.C c) = algebraMap F (FractionRing F[X]) c := by
  rw [IsScalarTower.algebraMap_apply F F[X] (FractionRing F[X]), Polynomial.algebraMap_eq]

/-- The error term `(ε/2)(z ⊗ z ⊗ z + w ⊗ w ⊗ w)` of the degeneration. -/
noncomputable def errT (F : Type*) [Field F] [Invertible (2 : F)] : Tensor 4 4 4 F :=
  fun i j o => if ((i : ℕ) = 2 ∧ (j : ℕ) = 2 ∧ (o : ℕ) = 2) ∨ ((i : ℕ) = 3 ∧ (j : ℕ) = 3 ∧ (o : ℕ) = 3)
    then ⅟2 else 0

/-- The degeneration of `D_t`: with `α := x_1 + x_2` and `β := y_1 + y_2`, the three products
`(α + ε z)(β + ε z) z / (2ε)`, `(α + ε w)(β + ε w) w / (2ε)` and `-αβ (z + w) / (2ε)` give the
products with the unit `e_1 + e_2` up to `O(ε)`, and `x_1 y_1 e_1`, `x_2 y_2 e_2`,
`x_z y_w (e_1 + t e_2)`, `-x_w y_z (e_1 + t e_2)` give the rest. -/
noncomputable def degen (t : ℂ) [Invertible (2 : ℂ)] :
    Decomposition (fun i j o => algebraMap ℂ[X] (FractionRing ℂ[X])
      (Polynomial.C (JordanSuperalgebrasDt.tensor ℂ t i j o) + X * Polynomial.C (errT ℂ i j o))) 7 where
  a := ![![1, 1, tF ℂ, 0], ![1, 1, 0, tF ℂ], ![1, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0],
    ![0, 0, 1, 0], ![0, 0, 0, 1]]
  b := ![![1, 1, tF ℂ, 0], ![1, 1, 0, tF ℂ], ![1, 1, 0, 0], ![1, 0, 0, 0], ![0, 1, 0, 0],
    ![0, 0, 0, 1], ![0, 0, 1, 0]]
  c := ![![0, 0, algebraMap ℂ _ (⅟2) / tF ℂ, 0], ![0, 0, 0, algebraMap ℂ _ (⅟2) / tF ℂ],
    ![0, 0, -(algebraMap ℂ _ (⅟2) / tF ℂ), -(algebraMap ℂ _ (⅟2) / tF ℂ)], ![1, 0, 0, 0],
    ![0, 1, 0, 0], ![1, algebraMap ℂ _ t, 0, 0], ![-1, -(algebraMap ℂ _ t), 0, 0]]
  coefficients := by
    have hτ := tF_ne_zero ℂ
    intro i j o
    simp only [map_add, map_mul, algebraMap_C_eq]
    change _ + tF ℂ * _ = _
    fin_cases i <;> fin_cases j <;> fin_cases o <;>
      simp [Fin.sum_univ_succ, JordanSuperalgebrasDt.tensor, errT] <;> field_simp

theorem main [Invertible (2 : ℂ)] (t : ℂ) :
    OpenTanuki.bilinearBorderRank (Catalogue.jordanSuperalgebraDtMultiplication ℂ t) ≤ 7 := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).le.trans ?_
  refine HasPolynomialDegeneration.borderRank_le
    ⟨fun i j o => Polynomial.C (JordanSuperalgebrasDt.tensor ℂ t i j o) + X * Polynomial.C (errT ℂ i j o),
      fun i j o => by simp, ⟨degen t⟩⟩

end JordanSuperalgebrasDt.R004203