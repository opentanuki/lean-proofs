import Catalogue.Maps.MlKemInverseNtt

/-! Checks of the ML-KEM inverse transform against the record M001381: `128⁻¹ = 3303`, the image
of the vector `(1, 0, …, 0)` (coefficients `128⁻¹ γ_0^(-j)` at `X^(2j)` and `0` at the odd powers),
the image of `(0, 1, 0, …, 0)`, which exercises the odd branch (coefficients `128⁻¹ γ_0^(-j)` at
`X^(2j+1)` and `0` at the even powers), and the coefficients of `X^0, …, X^3` in the inverse
transform of the transform of `X^2`, which are those of `X^2`. The values were computed outside
Lean, where the record's inverse was also checked against NTT⁻¹ of FIPS 203 and shown to invert
the transform on random inputs. -/

namespace Catalogue.Tests.MlKemInverseNtt

open Catalogue OpenTanuki Module

theorem inv128 : (128 : ZMod 3329)⁻¹ = 3303 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)

/-- Coefficient `m` of the inverse transform of `(1, 0, …, 0)` is entry `(m, 0)` of its matrix. -/
theorem repr_inverse_single (m : Fin 256) :
    MlKemPolynomialRing.basis.repr (mlKemInverseNtt (Pi.single 0 1)) m =
      if (m : ℕ) % 2 = 0 then 3303 * 1175 ^ ((m : ℕ) / 2) else 0 := by
  have h0 : (MlKemPolynomialRing.gamma 0)⁻¹ = 1175 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  rw [mlKemInverseNtt, LinearMap.comp_apply, LinearEquiv.coe_coe, ← Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, Matrix.of_apply, Fin.val_zero, Nat.zero_mod, Nat.zero_div, inv128,
    h0]

/-- The even coefficients `128⁻¹ γ_0^(-j)` of the inverse transform of `(1, 0, …, 0)`. -/
def evens : List (ZMod 3329) :=
  [3303, 2740, 357, 21, 1372, 864, 3184, 2733, 2119, 3062, 2530, 3282, 1368, 2822, 166, 1968,
   2074, 122, 203, 2166, 1694, 3037, 3116, 2729, 748, 44, 1765, 3237, 1757, 495, 2379, 2294, 2289,
   3072, 964, 840, 1616, 1270, 858, 2792, 1535, 2636, 1330, 1449, 1456, 3023, 3311, 2153, 3064,
   1551, 1462, 86, 1180, 1636, 1467, 2632, 3288, 1760, 691, 2978, 371, 3155, 1948, 1877, 1677,
   3036, 1941, 310, 1389, 865, 1030, 1823, 1478, 2241, 3265, 1367, 1647, 1076, 2609, 2895, 2716,
   2118, 1887, 111, 594, 2189, 2087, 2081, 1689, 491, 1008, 2605, 1524, 3027, 1353, 1842, 500,
   1596, 1073, 2413, 2296, 1310, 1252, 3011, 2527, 3086, 769, 1416, 2629, 3092, 1161, 2614, 2112,
   1495, 2242, 1111, 457, 1006, 255, 15, 980, 2995, 372, 1001, 1038, 1236, 856, 442]

example : ⇑(MlKemPolynomialRing.basis.repr (mlKemInverseNtt (Pi.single 0 1))) =
    fun m : Fin 256 => if (m : ℕ) % 2 = 0 then evens.getD (m / 2) 0 else 0 := by
  funext m
  rw [repr_inverse_single]
  revert m
  decide +kernel

/-- Coefficient `m` of the inverse transform of `(0, 1, 0, …, 0)` is entry `(m, 1)` of its
matrix. -/
theorem repr_inverse_single₁ (m : Fin 256) :
    MlKemPolynomialRing.basis.repr (mlKemInverseNtt (Pi.single 1 1)) m =
      if (m : ℕ) % 2 = 1 then 3303 * 1175 ^ ((m : ℕ) / 2) else 0 := by
  have h0 : (MlKemPolynomialRing.gamma 0)⁻¹ = 1175 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  rw [mlKemInverseNtt, LinearMap.comp_apply, LinearEquiv.coe_coe, ← Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, Matrix.of_apply, Fin.val_one, Nat.one_mod, inv128, h0]

/-- The odd branch: the odd coefficients of the inverse transform of `(0, 1, 0, …, 0)` are the
values `128⁻¹ γ_0^(-j)` of `evens`. -/
example : ⇑(MlKemPolynomialRing.basis.repr (mlKemInverseNtt (Pi.single 1 1))) =
    fun m : Fin 256 => if (m : ℕ) % 2 = 1 then evens.getD (m / 2) 0 else 0 := by
  funext m
  rw [repr_inverse_single₁]
  revert m
  decide +kernel

/-- The transform of `X^2`, `(γ_0, 0, γ_1, 0, …)`. -/
def nttX2 (o : Fin 256) : ZMod 3329 :=
  if (o : ℕ) % 2 = 0 then MlKemPolynomialRing.gamma (o / 2) else 0

example : mlKemNtt (MlKemPolynomialRing.basis 2) = nttX2 := by
  funext o
  simp [mlKemNtt, Matrix.mulVec, dotProduct, Finsupp.single_apply, nttX2]
  split_ifs <;> simp_all

theorem gamma_unit (i : Fin 128) :
    MlKemPolynomialRing.gamma i * MlKemPolynomialRing.gamma i ^ 255 = 1 := by
  revert i
  decide +kernel

/-- The coefficients of `X^1` and `X^3` in the inverse transform of the transform of `X^2` are `0`,
since its odd entries are `0`. -/
example : MlKemPolynomialRing.basis.repr (mlKemInverseNtt nttX2) 1 = 0 ∧
    MlKemPolynomialRing.basis.repr (mlKemInverseNtt nttX2) 3 = 0 := by
  simp only [mlKemInverseNtt, LinearMap.comp_apply, LinearEquiv.coe_coe, ← Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, nttX2, show ((1 : Fin 256) : ℕ) = 1 from rfl,
    show ((3 : Fin 256) : ℕ) = 3 from rfl]
  constructor <;>
  · refine Finset.sum_eq_zero fun o _ => ?_
    split_ifs <;> first | omega | simp

/-- The coefficients of `X^0` and `X^2` in the inverse transform of the transform of `X^2` are
`128⁻¹ ∑ γ_i = 0` and `128⁻¹ ∑ γ_i⁻¹ γ_i = 1`. -/
example : MlKemPolynomialRing.basis.repr (mlKemInverseNtt nttX2) 0 = 0 ∧
    MlKemPolynomialRing.basis.repr (mlKemInverseNtt nttX2) 2 = 1 := by
  simp only [mlKemInverseNtt, LinearMap.comp_apply, LinearEquiv.coe_coe, ← Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, nttX2]
  constructor
  · have : ∀ o : Fin 256, ((if ((0 : Fin 256) : ℕ) % 2 = (o : ℕ) % 2 then
        (128 : ZMod 3329)⁻¹ * (MlKemPolynomialRing.gamma (o / 2))⁻¹ ^ (((0 : Fin 256) : ℕ) / 2)
        else 0) * if (o : ℕ) % 2 = 0 then MlKemPolynomialRing.gamma (o / 2) else 0) =
        if (o : ℕ) % 2 = 0 then 3303 * MlKemPolynomialRing.gamma (o / 2) else 0 := fun o => by
      rw [inv128]
      split_ifs <;> simp_all
    rw [Finset.sum_congr rfl fun o _ => this o]
    decide +kernel
  · have : ∀ o : Fin 256, ((if ((2 : Fin 256) : ℕ) % 2 = (o : ℕ) % 2 then
        (128 : ZMod 3329)⁻¹ * (MlKemPolynomialRing.gamma (o / 2))⁻¹ ^ (((2 : Fin 256) : ℕ) / 2)
        else 0) * if (o : ℕ) % 2 = 0 then MlKemPolynomialRing.gamma (o / 2) else 0) =
        if (o : ℕ) % 2 = 0 then 3303 else 0 := fun o => by
      rw [inv128]
      split_ifs with h1 h2
      · have hu : MlKemPolynomialRing.gamma (o / 2) * MlKemPolynomialRing.gamma (o / 2) ^ 255 =
            1 := gamma_unit ⟨o / 2, by omega⟩
        rw [ZMod.inv_eq_of_mul_eq_one _ _ _ hu]
        simp only [show ((2 : Fin 256) : ℕ) / 2 = 1 from rfl, pow_one]
        rw [mul_assoc, mul_comm (_ ^ 255), hu, mul_one]
      · omega
      · omega
      · rfl
    rw [Finset.sum_congr rfl fun o _ => this o]
    decide +kernel

end Catalogue.Tests.MlKemInverseNtt
