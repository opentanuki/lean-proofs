import Catalogue.VerlindeFusionAlgebrasA1
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-! Checks of the Verlinde fusion algebra definitions against the records O000299, M000549,
M000897, and M000917. The tables for `k = 2` and `k = 3` were computed outside Lean from the
record's rule, which was checked there against Verlinde's formula with the modular `S`-matrix for
`k ≤ 6`; for `k = 2`, `V_1 V_1 = V_0 + V_2`, `V_1 V_2 = V_1`, and `V_2 V_2 = V_0`. The Fourier
transform for `k = 1` is `(x_0 + (q + q^{-1}) x_1, x_0 + (q^2 + q^{-2}) x_1)`; outside Lean it was
also checked to be multiplicative over the complex numbers for `k ≤ 5`. -/

namespace Catalogue.Tests.VerlindeFusionAlgebrasA1

open Catalogue OpenTanuki MvPolynomial Module HopfQuiverLocal

private instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

example : ∀ i j l : Fin 3, VerlindeFusionAlgebrasA1.tensor 2 (ZMod 3) i j l =
    (![![![1, 0, 0], ![0, 1, 0], ![0, 0, 1]], ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]], ![![0, 0, 1], ![0, 1, 0], ![1, 0, 0]]] : Fin 3 → Fin 3 → Fin 3 → ZMod 3) i j l := by
  decide

example : ∀ i j l : Fin 4, VerlindeFusionAlgebrasA1.tensor 3 (ZMod 3) i j l =
    (![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, 0], ![1, 0, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 0]], ![![0, 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 1, 0], ![0, 1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 0, 0], ![1, 0, 0, 0]]] : Fin 4 → Fin 4 → Fin 4 → ZMod 3) i j l := by
  decide

/-! Squaring for `k = 2`: `(x_0 + x_1 V_1 + x_2 V_2)^2 = (x_0^2 + x_1^2 + x_2^2) V_0 +
(2 x_0 x_1 + 2 x_1 x_2) V_1 + (2 x_0 x_2 + x_1^2) V_2`. -/

example (F : Type*) [Field F] :
    verlindeA1FusionSquaring 2 F = ![X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2, 2 * X 0 * X 1 + 2 * X 1 * X 2,
      2 * X 0 * X 2 + X 1 ^ 2] := by
  funext o
  simp only [verlindeA1FusionSquaring, VerlindeFusionAlgebrasA1.basis, diagonalPolynomial_structAlg,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases o <;> simp (config := { decide := true }) [VerlindeFusionAlgebrasA1.tensor] <;> ring

/-! The Fourier transform for `k = 1`. -/

example (F : Type*) [Field F] (q : F) (hq : IsPrimitiveRoot q (2 * (1 + 2)))
    (x : VerlindeFusionAlgebrasA1 1 F) :
    verlindeA1FusionFourierTransform 1 F q hq x =
      ![x 0 + (q + q⁻¹) * x 1, x 0 + (q ^ 2 + (q ^ 2)⁻¹) * x 1] := by
  funext l
  fin_cases l <;>
    simp [verlindeA1FusionFourierTransform, Matrix.mulVec, dotProduct, Fin.sum_univ_succ,
      VerlindeFusionAlgebrasA1.qInt, VerlindeFusionAlgebrasA1.basis, Finset.sum_range_succ,
      zpow_neg]

/-! The Fourier transform for `k = 2` over `ZMod 17`, with the primitive `8`-th root of unity `q = 2`, where
`[3]_t = t^2 + 1 + t^(-2)` enters: its matrix `[i + 1]_(q^(l+1))`, computed outside Lean, and the
multiplicativity `[i + 1]_t [j + 1]_t = ∑_l N_ij^l [l + 1]_t` stated in the record, for every `t = q^(l+1)`. -/

private instance : Fact (Nat.Prime 17) := ⟨by norm_num⟩

private theorem hq : IsPrimitiveRoot (2 : ZMod 17) (2 * (2 + 2)) :=
  IsPrimitiveRoot.mk_of_lt 2 (by norm_num) (by decide) (fun l hl hl8 => by interval_cases l <;> decide)

/-- The matrix of the Fourier transform for `k = 2` and `q = 2`, computed outside Lean. -/
private def fourier2 : List (List ℕ) := [[1, 11, 1], [1, 0, 16], [1, 6, 1]]

example : ∀ l i : Fin 3, verlindeA1FusionFourierTransform 2 (ZMod 17) 2 hq
    (show VerlindeFusionAlgebrasA1 2 (ZMod 17) from fun k => if i = k then 1 else 0) l =
      ((fourier2.getD l []).getD i 0 : ZMod 17) := by
  intro l i
  simp only [verlindeA1FusionFourierTransform, LinearMap.coe_comp, LinearEquiv.coe_coe,
    VerlindeFusionAlgebrasA1.basis, StructAlg.basis, Basis.equivFun_ofEquivFun]
  revert l i
  decide +kernel

example : ∀ l i j : Fin 3, ∑ m, VerlindeFusionAlgebrasA1.tensor 2 (ZMod 17) i j m *
    VerlindeFusionAlgebrasA1.qInt ((2 : ZMod 17) ^ ((l : ℕ) + 1)) ((m : ℕ) + 1) =
      VerlindeFusionAlgebrasA1.qInt ((2 : ZMod 17) ^ ((l : ℕ) + 1)) ((i : ℕ) + 1) *
        VerlindeFusionAlgebrasA1.qInt ((2 : ZMod 17) ^ ((l : ℕ) + 1)) ((j : ℕ) + 1) := by
  decide +kernel

end Catalogue.Tests.VerlindeFusionAlgebrasA1
