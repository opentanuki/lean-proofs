import Catalogue.TruncatedDirichletConvolutionAlgebras

/-! Checks of the truncated Dirichlet convolution definitions against the records O000115,
M000315, M000668, and M000044 for `n = 6`, where every rule of the product matters: the full
table of structure constants, computed outside Lean from `e_a e_b = e_{ab}` for `ab ≤ 6`; the
identity `e_1`; the squares `z_m = ∑_{ab = m} x_a x_b`; and the inverse, computed outside Lean by
solving `xy = e_1` for `y`. -/

namespace Catalogue.Tests.TruncatedDirichletConvolutionAlgebras

open Catalogue OpenTanuki MvPolynomial Module HopfQuiverLocal

/-! The structure constants of `D_6`, over the integers. -/

example : TruncatedDirichletConvolutionAlgebras.tensor 6 ℤ = fun a b c => (![![![1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0]]] : Fin 6 → Fin 6 → Fin 6 → ℤ) a b c := by
  decide

/-! The identity is `e_1`, and the structure tensor in the basis is the tensor of the
definition. -/

example (R : Type*) [CommRing R] :
    (1 : TruncatedDirichletConvolutionAlgebras 6 R) = TruncatedDirichletConvolutionAlgebras.basis 6 R 0 := by
  refine StructAlg.ext fun k => ?_
  rw [TruncatedDirichletConvolutionAlgebras.basis, StructAlg.basis_apply]
  fin_cases k <;> rfl

example (n : ℕ) (R : Type*) [CommRing R] :
    structureTensor (TruncatedDirichletConvolutionAlgebras.basis n R) =
      TruncatedDirichletConvolutionAlgebras.tensor n R :=
  StructAlg.structureTensor_basis

/-! A product: `(e_1 + e_2)(e_2 + 3 e_3) = e_2 + 3 e_3 + e_4 + 3 e_6` in `D_6(ℤ)`. -/

example : ∀ k, ((show TruncatedDirichletConvolutionAlgebras 6 ℤ from ![1, 1, 0, 0, 0, 0]) *
    (show TruncatedDirichletConvolutionAlgebras 6 ℤ from ![0, 1, 3, 0, 0, 0])) k =
      (![0, 1, 3, 1, 0, 3] : Fin 6 → ℤ) k := by
  decide

/-! Squaring in `D_6`: `z_4 = x_2^2 + 2 x_1 x_4` and `z_6 = 2 x_1 x_6 + 2 x_2 x_3`. -/

example (R : Type*) [CommRing R] :
    truncatedDirichletConvolutionSquaring 6 R = ![X 0 ^ 2, 2 * X 0 * X 1, 2 * X 0 * X 2,
      2 * X 0 * X 3 + X 1 ^ 2, 2 * X 0 * X 4, 2 * X 0 * X 5 + 2 * X 1 * X 2] := by
  funext o
  simp only [truncatedDirichletConvolutionSquaring, TruncatedDirichletConvolutionAlgebras.basis,
    diagonalPolynomial_structAlg, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases o <;> simp [TruncatedDirichletConvolutionAlgebras.tensor] <;> ring

/-! The inverse in `D_6` over a field: `y_4 = (x_2^2 - x_1 x_4) / x_1^3` and
`y_6 = (2 x_2 x_3 - x_1 x_6) / x_1^3`. -/

section Inverse

open TruncatedDirichletConvolutionAlgebras

variable (F : Type*) [Field F]

private theorem vars_ne_zero (i : Fin 6) : StraightLine.Division.vars 6 F i ≠ 0 :=
  (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr (X_ne_zero i)

private theorem inv_unfold (x : ℕ → StraightLine.Division.RatFun 6 F) (m : ℕ) (hm : 1 < m) :
    inverseCoeff x m = -(x 1)⁻¹ * ∑ a ∈ (Nat.divisors m).filter (1 < ·), x a * inverseCoeff x (m / a) := by
  rw [inverseCoeff]
  simp only [show ¬ m ≤ 1 by omega, ↓reduceIte]
  rw [Finset.sum_attach _ (fun a => x a * inverseCoeff x (m / a))]

private theorem inv_one (x : ℕ → StraightLine.Division.RatFun 6 F) : inverseCoeff x 1 = (x 1)⁻¹ := by
  rw [inverseCoeff]
  simp

example : truncatedDirichletConvolutionInverse 6 F 0 = (StraightLine.Division.vars 6 F 0)⁻¹ := by
  simp only [truncatedDirichletConvolutionInverse, Fin.val_zero, zero_add, inv_one]
  simp

example : truncatedDirichletConvolutionInverse 6 F 1 =
    -StraightLine.Division.vars 6 F 1 / StraightLine.Division.vars 6 F 0 ^ 2 := by
  have h0 := vars_ne_zero F 0
  have hd : (Nat.divisors 2).filter (1 < ·) = {2} := by decide
  simp only [truncatedDirichletConvolutionInverse]
  rw [show ((1 : Fin 6) : ℕ) + 1 = 2 from rfl, inv_unfold F _ _ (by norm_num), hd]
  simp [inv_one]
  field_simp

example : truncatedDirichletConvolutionInverse 6 F 3 =
    (StraightLine.Division.vars 6 F 1 ^ 2 - StraightLine.Division.vars 6 F 0 * StraightLine.Division.vars 6 F 3) /
      StraightLine.Division.vars 6 F 0 ^ 3 := by
  have h0 := vars_ne_zero F 0
  have hd4 : (Nat.divisors 4).filter (1 < ·) = {2, 4} := by decide
  have hd2 : (Nat.divisors 2).filter (1 < ·) = {2} := by decide
  simp only [truncatedDirichletConvolutionInverse]
  rw [show ((3 : Fin 6) : ℕ) + 1 = 4 from rfl, inv_unfold F _ _ (by norm_num), hd4, Finset.sum_pair (by norm_num)]
  rw [show (4 : ℕ) / 2 = 2 from rfl, show (4 : ℕ) / 4 = 1 from rfl, inv_unfold F _ 2 (by norm_num), hd2]
  simp [inv_one]
  field_simp
  ring

example : truncatedDirichletConvolutionInverse 6 F 5 =
    (2 * StraightLine.Division.vars 6 F 1 * StraightLine.Division.vars 6 F 2 -
      StraightLine.Division.vars 6 F 0 * StraightLine.Division.vars 6 F 5) /
      StraightLine.Division.vars 6 F 0 ^ 3 := by
  have h0 := vars_ne_zero F 0
  have hd6 : (Nat.divisors 6).filter (1 < ·) = {2, 3, 6} := by decide
  have hd3 : (Nat.divisors 3).filter (1 < ·) = {3} := by decide
  have hd2 : (Nat.divisors 2).filter (1 < ·) = {2} := by decide
  simp only [truncatedDirichletConvolutionInverse]
  rw [show ((5 : Fin 6) : ℕ) + 1 = 6 from rfl, inv_unfold F _ _ (by norm_num), hd6, Finset.sum_insert (by decide), Finset.sum_pair (by norm_num)]
  rw [show (6 : ℕ) / 2 = 3 from rfl, show (6 : ℕ) / 3 = 2 from rfl, show (6 : ℕ) / 6 = 1 from rfl,
    inv_unfold F _ 3 (by norm_num), inv_unfold F _ 2 (by norm_num), hd3, hd2]
  simp [inv_one]
  field_simp
  ring

end Inverse

end Catalogue.Tests.TruncatedDirichletConvolutionAlgebras
