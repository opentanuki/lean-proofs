import OpenTanuki.Catalogue.SelectionFlattening
import OpenTanuki.Border.Degeneration
import OpenTanuki.Standard.Convolution
import Mathlib.Algebra.Field.ZMod

/-! Dyadic convolution of length `2 ^ n` over the field with two elements has border rank
`2 ^ n` for `n = 1, 2, 4`. Over that field the group algebra of `ℤ/2` is isomorphic to
`F[x]/(x²)`, and the classical degeneration of length two of `F[x]/(x²)` gives a polynomial
degeneration of length two of dyadic convolution of length two. Dyadic convolution of length
`2 ^ (a + b)` is the Kronecker product of those of lengths `2 ^ a` and `2 ^ b`, and degenerations
multiply under Kronecker products. The first flattening has an identity submatrix of size
`2 ^ n`, which gives the matching lower bound. -/

namespace OpenTanuki

open Polynomial

namespace DyadicDegeneration

/-- The family over `F₂[t]` whose value at zero is dyadic convolution of length two. -/
noncomputable def family : Tensor 2 2 2 (ZMod 2)[X] := fun i j o =>
  C ((if o = 0 then 1 else 0) + (if i = 1 then 1 else 0) + (if j = 1 then 1 else 0)) +
    X * C (if i = 1 ∧ j = 1 then 1 else 0)

theorem family_eval (i j o : Fin 2) :
    (family i j o).eval 0 = (Tensor.dyadicConvolution (R := ZMod 2) 1) i j o := by
  fin_cases i <;> fin_cases j <;> fin_cases o <;> simp [family, Tensor.dyadicConvolution] <;> decide

end DyadicDegeneration

open DyadicDegeneration

/-- The variable `t` in the field of rational functions over `F₂`. -/
private noncomputable def tL : FractionRing (ZMod 2)[X] := algebraMap (ZMod 2)[X] _ X

private theorem algebraMap_X_eq : algebraMap (ZMod 2)[X] (FractionRing (ZMod 2)[X]) X = tL := rfl

private theorem tL_ne_zero : tL ≠ 0 := by
  intro h
  exact X_ne_zero (IsFractionRing.injective (ZMod 2)[X] (FractionRing (ZMod 2)[X])
    (h.trans (map_zero _).symm))

/-- Dyadic convolution of length two over `F₂` has a polynomial degeneration of length two. -/
theorem dyadicConvolution_one_hasPolynomialDegeneration :
    HasPolynomialDegeneration (Tensor.dyadicConvolution (R := ZMod 2) 1) 2 := by
  have hX := tL_ne_zero
  refine ⟨family, family_eval, ⟨
    { a := ![![1, 1 + tL], ![1, 1]]
      b := ![![1, 1 + tL], ![1, 1]]
      c := ![![1 / tL, 1 / tL], ![(tL - 1) / tL, -1 / tL]]
      coefficients := fun i j o => ?_ }⟩⟩
  fin_cases i <;> fin_cases j <;> fin_cases o <;> simp [family, Fin.sum_univ_two, algebraMap_X_eq]
  all_goals (field_simp; ring1)

/-- Dyadic convolution of length `2 ^ (a + b)` is the Kronecker product of those of lengths
`2 ^ a` and `2 ^ b`, after identifying `2 ^ (a + b)` with `2 ^ a * 2 ^ b`. -/
theorem dyadicConvolution_two_eq_kron :
    ((Tensor.dyadicConvolution (R := ZMod 2) 1).kron (Tensor.dyadicConvolution 1) :
      Tensor (2 ^ 1 * 2 ^ 1) (2 ^ 1 * 2 ^ 1) (2 ^ 1 * 2 ^ 1) (ZMod 2)) =
      Tensor.dyadicConvolution 2 := by
  decide

theorem dyadicConvolution_four_eq_kron :
    ((Tensor.dyadicConvolution (R := ZMod 2) 2).kron (Tensor.dyadicConvolution 2) :
      Tensor (2 ^ 2 * 2 ^ 2) (2 ^ 2 * 2 ^ 2) (2 ^ 2 * 2 ^ 2) (ZMod 2)) =
      Tensor.dyadicConvolution 4 := by
  decide +kernel

/-- Over every field, dyadic convolution of length `2 ^ n` has border rank at least `2 ^ n`. -/
theorem le_borderRank_dyadicConvolution {F : Type*} [Field F] (n : ℕ) :
    2 ^ n ≤ borderRank (Tensor.dyadicConvolution (R := F) n) := by
  apply le_borderRank_of_selection_first _ fun i => (⟨0, Nat.two_pow_pos n⟩, i)
  intro i i'
  simp [Tensor.dyadicConvolution, Fin.ext_iff]

/-- Over `F₂`, dyadic convolution of length four has border rank four. -/
theorem borderRank_dyadicConvolution_two :
    borderRank (Tensor.dyadicConvolution (R := ZMod 2) 2) = 4 := by
  have h := dyadicConvolution_one_hasPolynomialDegeneration.kron
    dyadicConvolution_one_hasPolynomialDegeneration
  rw [dyadicConvolution_two_eq_kron] at h
  exact le_antisymm h.borderRank_le (le_borderRank_dyadicConvolution 2)

/-- Over `F₂`, dyadic convolution of length sixteen has border rank sixteen. -/
theorem borderRank_dyadicConvolution_four :
    borderRank (Tensor.dyadicConvolution (R := ZMod 2) 4) = 16 := by
  have h1 := dyadicConvolution_one_hasPolynomialDegeneration.kron
    dyadicConvolution_one_hasPolynomialDegeneration
  rw [dyadicConvolution_two_eq_kron] at h1
  have h := h1.kron h1
  rw [dyadicConvolution_four_eq_kron] at h
  exact le_antisymm h.borderRank_le (le_borderRank_dyadicConvolution 4)

end OpenTanuki
