import Catalogue.Maps.MlDsaInverseNtt

/-! Checks of the ML-DSA definitions against the records O000383, M001383, M001384, and M001385.
The roots `r_i = 1753^(2 BitRev_8(i) + 1)` and the values below were computed outside Lean, where
the records' closed forms were also checked against the NTT of FIPS 204 (whose table of
`ζ^BitRev_8(k)` begins `4808194, 3765607, 3761513, 5178923` at `k = 1, …, 4`) and shown to be
inverse to each other on random inputs. In the ring `X^255 · X = -1`. The transform of `X` is
`(r_0, …, r_255)`, and since it is evaluation at the `r_i`, the transform of `X^2` is the pointwise
square of that of `X`, and the pointwise product of the transforms of `X^255` and `X` is that of
`-1`. The inverse transform of `(1, 0, …, 0)` has coefficients `256⁻¹ r_0^(-j)`, with
`256⁻¹ = 8347681`, and the inverse transform of the transform of `X` has the coefficients
`256⁻¹ ∑ r_i = 0` and `256⁻¹ ∑ r_i⁻¹ r_i = 1` at `X^0` and `X^1`. -/

namespace Catalogue.Tests.MlDsaPolynomialRing

open Catalogue OpenTanuki Module

/-- The roots `r_0, …, r_255`, computed outside Lean. -/
def roots : List (ZMod 8380417) :=
  [1753, 8378664, 6444997, 1935420, 5720892, 2659525, 6924527, 1455890, 2660408, 5720009, 6600190,
   1780227, 8321269, 59148, 2772600, 5607817, 1182243, 7198174, 87208, 8293209, 636927, 7743490,
   4415111, 3965306, 4423672, 3956745, 6084020, 2296397, 5095502, 3284915, 4663471, 3716946,
   8352605, 27812, 822541, 7557876, 1009365, 7371052, 5926272, 2454145, 6400920, 1979497, 1596822,
   6783595, 4423473, 3956944, 4620952, 3759465, 6695264, 1685153, 4969849, 3410568, 2678278,
   5702139, 4611469, 3768948, 4829411, 3551006, 635956, 7744461, 8129971, 250446, 5925040,
   2455377, 4234153, 4146264, 6607829, 1772588, 2192938, 6187479, 6653329, 1727088, 2387513,
   5992904, 4768667, 3611750, 8111961, 268456, 5199961, 3180456, 3747250, 4633167, 2296099,
   6084318, 1239911, 7140506, 4541938, 3838479, 3195676, 5184741, 2642980, 5737437, 1254190,
   7126227, 8368000, 12417, 2998219, 5382198, 141835, 8238582, 8291116, 89301, 2513018, 5867399,
   7025525, 1354892, 613238, 7767179, 7070156, 1310261, 6161950, 2218467, 7921677, 458740,
   6458423, 1921994, 4040196, 4340221, 4908348, 3472069, 2039144, 6341273, 6500539, 1879878,
   7561656, 818761, 6201452, 2178965, 6757063, 1623354, 2105286, 6275131, 6006015, 2374402,
   6346610, 2033807, 586241, 7794176, 7200804, 1179613, 527981, 7852436, 5637006, 2743411,
   6903432, 1476985, 1994046, 6386371, 2491325, 5889092, 6987258, 1393159, 507927, 7872490,
   7192532, 1187885, 7655613, 724804, 6545891, 1834526, 5346675, 3033742, 8041997, 338420,
   2647994, 5732423, 3009748, 5370669, 5767564, 2612853, 4148469, 4231948, 749577, 7630840,
   4357667, 4022750, 3980599, 4399818, 2569011, 5811406, 6764887, 1615530, 1723229, 6657188,
   1665318, 6715099, 2028038, 6352379, 1163598, 7216819, 5011144, 3369273, 3994671, 4385746,
   8368538, 11879, 7009900, 1370517, 3020393, 5360024, 3363542, 5016875, 214880, 8165537, 545376,
   7835041, 7609976, 770441, 3105558, 5274859, 7277073, 1103344, 508145, 7872272, 7826699, 553718,
   860144, 7520273, 3430436, 4949981, 140244, 8240173, 6866265, 1514152, 6195333, 2185084,
   3123762, 5256655, 2358373, 6022044, 6187330, 2193087, 5365997, 3014420, 6663603, 1716814,
   2926054, 5454363, 7987710, 392707, 8077412, 303005, 3531229, 4849188, 4405932, 3974485,
   4606686, 3773731, 1900052, 6480365, 7598542, 781875, 1054478, 7325939, 7648983, 731434]

example : ∀ i : Fin 256, MlDsaPolynomialRing.root i = roots.getD i 0 := by
  decide +kernel

noncomputable abbrev b : Basis (Fin 256) (ZMod 8380417) MlDsaPolynomialRing :=
  MlDsaPolynomialRing.basis

/-- The class `X` of the variable. -/
noncomputable abbrev x : MlDsaPolynomialRing := AdjoinRoot.root _

theorem x_rel : x ^ 256 = -1 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 256 + 1 : Polynomial (ZMod 8380417))
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h
  linear_combination h

theorem basis_apply (i : Fin 256) : b i = x ^ (i : ℕ) :=
  monicQuotientBasis_apply _ _ _ _ i

example : mlDsaRingMultiplication (b 255) (b 1) = -b 0 := by
  rw [mlDsaRingMultiplication, LinearMap.mul_apply', basis_apply, basis_apply, basis_apply,
    ← pow_add]
  exact x_rel.trans (by simp)

example : mlDsaRingMultiplication (1 + 2 * x + 3 * x ^ 255) (4 + 5 * x ^ 255) =
    -6 + 8 * x - 15 * x ^ 254 + 17 * x ^ 255 := by
  rw [mlDsaRingMultiplication, LinearMap.mul_apply']
  linear_combination (10 + 15 * x ^ 254) * x_rel

/-- The transform of `X^k` is column `k` of the matrix of the transform. -/
theorem ntt_basis (k : Fin 256) :
    mlDsaNtt (b k) = fun i : Fin 256 => MlDsaPolynomialRing.root i ^ (k : ℕ) := by
  funext i
  simp [mlDsaNtt, Matrix.mulVec, dotProduct, Finsupp.single_apply]

example : mlDsaNtt (b 1) = fun i : Fin 256 => roots.getD i 0 := by
  rw [ntt_basis]
  decide +kernel

example : mlDsaNtt (b 2) = fun i => mlDsaNtt (b 1) i * mlDsaNtt (b 1) i := by
  rw [ntt_basis, ntt_basis]
  decide +kernel

example : (fun i => mlDsaNtt (b 255) i * mlDsaNtt (b 1) i) = -mlDsaNtt (b 0) := by
  rw [ntt_basis, ntt_basis, ntt_basis]
  decide +kernel

/-! The inverse transform. -/

theorem inv256 : (256 : ZMod 8380417)⁻¹ = 8347681 := ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)

/-- The coefficients `256⁻¹ r_0^(-j)` of the inverse transform of `(1, 0, …, 0)`. -/
def evens : List (ZMod 8380417) :=
  [8347681, 7008362, 4019714, 3511264, 3659173, 6527626, 2900776, 5738392, 6963848, 2886683,
   5551940, 4157521, 580826, 7405503, 4435854, 5710584, 6519235, 8283743, 3308130, 958010, 899302,
   1128738, 569537, 4957822, 4195427, 3898594, 1613291, 2893192, 6378990, 4626493, 3798447,
   3917490, 3482522, 7249398, 7112909, 1944987, 3553106, 3037717, 6297802, 4597763, 7785463,
   329523, 3533062, 7904371, 1715969, 8156707, 6922202, 4402114, 7455489, 2136407, 3022567,
   3983976, 2043595, 6928276, 5511220, 4167059, 4491374, 3425482, 3969864, 4720731, 3745914,
   3707113, 7808858, 7796856, 3422587, 6713935, 1677045, 6096240, 3593719, 188494, 4680329,
   1699788, 5971957, 1165096, 2983768, 1168172, 6922996, 6911937, 5085736, 5868715, 2393655,
   5833715, 4377590, 3860453, 2397290, 8004116, 7070314, 4904163, 1671232, 3141817, 4108340,
   5055453, 5295024, 1150368, 7640078, 8289163, 3743169, 7220863, 2882049, 1775252, 1100554,
   1659501, 4236571, 3941643, 3888888, 528086, 6635794, 1136791, 7754805, 2021843, 2807374,
   5499308, 6958931, 1624598, 1745851, 359542, 3757768, 394154, 2911619, 422355, 5875616, 5008655,
   1269720, 6946957, 969647, 6473505, 6051170, 6423817, 46690, 454185, 6621410, 5993887, 1394578,
   2548863, 732888, 5827987, 4932138, 6939485, 8107100, 1500957, 7974921, 6157200, 7991919,
   2533504, 4777279, 7517851, 1213784, 6650527, 137651, 291696, 7716078, 1586785, 7788526,
   3140526, 6814167, 2881817, 8071321, 3566162, 7345058, 7987816, 1649088, 5613382, 748978,
   115162, 1831041, 2821607, 7521516, 185954, 7290543, 7887392, 2476077, 3366965, 1436105,
   6177373, 5295664, 8345193, 5751059, 3297124, 4376143, 1407997, 4193402, 6078553, 6084409,
   6968826, 6864157, 3508106, 6785693, 1366346, 2051663, 8324220, 1548887, 1941813, 3357099,
   647298, 4106917, 3396579, 7125053, 1237463, 3954274, 7412208, 6156879, 7853281, 1032312,
   904125, 679363, 750944, 5063099, 8101249, 4273710, 7737472, 3647242, 3802669, 8038382, 4560511,
   5141762, 4950869, 5447944, 6992366, 3063582, 1856626, 3089336, 30446, 2471595, 1822824,
   1387418, 3242048, 4581678, 394624, 3088502, 1784931, 7578292, 3116503, 929217, 708061, 6879708,
   5812371, 5367165, 4425130, 5882680, 1141142, 5665679, 4329688, 5232462, 6633697, 936004,
   3743755, 59503, 3011821, 4825358, 1522988, 6655484, 5515845, 1360841, 6488070, 7877373,
   7103706]

example : ⇑(MlDsaPolynomialRing.basis.repr (mlDsaInverseNtt (Pi.single 0 1))) =
    fun j : Fin 256 => evens.getD j 0 := by
  have h0 : (MlDsaPolynomialRing.root 0)⁻¹ = 731434 :=
    ZMod.inv_eq_of_mul_eq_one _ _ _ (by decide)
  funext j
  rw [mlDsaInverseNtt, LinearMap.comp_apply, LinearEquiv.coe_coe, ← Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply, Matrix.mulVec_single_one]
  simp only [Matrix.col_apply, Matrix.of_apply, Fin.val_zero, inv256, h0]
  revert j
  decide +kernel

theorem root_unit (i : Fin 256) :
    MlDsaPolynomialRing.root i * MlDsaPolynomialRing.root i ^ 511 = 1 := by
  revert i
  decide +kernel

example : MlDsaPolynomialRing.basis.repr (mlDsaInverseNtt (mlDsaNtt (b 1))) 0 = 0 ∧
    MlDsaPolynomialRing.basis.repr (mlDsaInverseNtt (mlDsaNtt (b 1))) 1 = 1 := by
  simp only [mlDsaInverseNtt, LinearMap.comp_apply, LinearEquiv.coe_coe, ← Basis.equivFun_apply,
    LinearEquiv.apply_symm_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
    Matrix.of_apply, ntt_basis, inv256]
  constructor
  · simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_one, pow_one]
    decide +kernel
  · have : ∀ i : Fin 256, 8347681 * (MlDsaPolynomialRing.root i)⁻¹ ^ ((1 : Fin 256) : ℕ) *
        MlDsaPolynomialRing.root i ^ ((1 : Fin 256) : ℕ) = 8347681 := fun i => by
      rw [ZMod.inv_eq_of_mul_eq_one _ _ _ (root_unit i), Fin.val_one, pow_one, pow_one, mul_assoc,
        mul_comm (_ ^ 511), root_unit i, mul_one]
    rw [Finset.sum_congr rfl fun i _ => this i]
    decide +kernel

end Catalogue.Tests.MlDsaPolynomialRing
