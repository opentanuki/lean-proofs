import Catalogue.MlKemPolynomialRing

/-! Checks of the ML-KEM definitions against the records O000382, M001379, M001380, and M001382.
The values `γ_i = 17^(2 BitRev_7(i) + 1)` agree with the table of FIPS 203 (Appendix A), which
begins `17, -17, 2761, -2761, 583, -583, 2649, -2649`; they and the products below were computed
outside Lean, where the records' closed forms were also checked against the algorithms of
FIPS 203 (NTT, MultiplyNTTs, and NTT⁻¹) on random inputs. In the ring, `X^255 · X = -1` and
`(1 + 2X + 3X^255)(4 + 5X^255) = -6 + 8X - 15X^254 + 17X^255`; the transform of `X^2` is
`(γ_0, 0, γ_1, 0, …)`, and the NTT-domain product turns the transforms of `X^2` and `X^3` into that
of `X^5`, and those of `X^255` and `X` into that of `-1`. -/

namespace Catalogue.Tests.MlKemPolynomialRing

open Catalogue OpenTanuki Module

/-- The values `γ_0, …, γ_127`, computed outside Lean. -/
def gammas : List (ZMod 3329) :=
  [17, 3312, 2761, 568, 583, 2746, 2649, 680, 1637, 1692, 723, 2606, 2288, 1041, 1100, 2229, 1409,
   1920, 2662, 667, 3281, 48, 233, 3096, 756, 2573, 2156, 1173, 3015, 314, 3050, 279, 1703, 1626,
   1651, 1678, 2789, 540, 1789, 1540, 1847, 1482, 952, 2377, 1461, 1868, 2687, 642, 939, 2390,
   2308, 1021, 2437, 892, 2388, 941, 733, 2596, 2337, 992, 268, 3061, 641, 2688, 1584, 1745, 2298,
   1031, 2037, 1292, 3220, 109, 375, 2954, 2549, 780, 2090, 1239, 1645, 1684, 1063, 2266, 319,
   3010, 2773, 556, 757, 2572, 2099, 1230, 561, 2768, 2466, 863, 2594, 735, 2804, 525, 1092, 2237,
   403, 2926, 1026, 2303, 1143, 2186, 2150, 1179, 2775, 554, 886, 2443, 1722, 1607, 1212, 2117,
   1874, 1455, 1029, 2300, 2110, 1219, 2935, 394, 885, 2444, 2154, 1175]

example : ∀ i : Fin 128, MlKemPolynomialRing.gamma i = gammas.getD i 0 := by
  decide +kernel

noncomputable abbrev b : Basis (Fin 256) (ZMod 3329) MlKemPolynomialRing :=
  MlKemPolynomialRing.basis

/-- The class `X` of the variable. -/
noncomputable abbrev x : MlKemPolynomialRing := AdjoinRoot.root _

theorem x_rel : x ^ 256 = -1 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 256 + 1 : Polynomial (ZMod 3329))
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h
  linear_combination h

theorem basis_apply (i : Fin 256) : b i = x ^ (i : ℕ) :=
  monicQuotientBasis_apply _ _ _ _ i

/-! The ring: `X^255 · X = -1` and a product of sparse polynomials. -/

example : mlKemRingMultiplication (b 255) (b 1) = -b 0 := by
  rw [mlKemRingMultiplication, LinearMap.mul_apply', basis_apply, basis_apply, basis_apply,
    ← pow_add]
  exact x_rel.trans (by simp)

example : mlKemRingMultiplication (1 + 2 * x + 3 * x ^ 255) (4 + 5 * x ^ 255) =
    -6 + 8 * x - 15 * x ^ 254 + 17 * x ^ 255 := by
  rw [mlKemRingMultiplication, LinearMap.mul_apply']
  linear_combination (10 + 15 * x ^ 254) * x_rel

/-! The transform and the NTT-domain product. -/

/-- The transform of `X^k` is column `k` of the matrix of the transform. -/
theorem ntt_basis (k : Fin 256) :
    mlKemNtt (b k) = fun o : Fin 256 =>
      if (k : ℕ) % 2 = (o : ℕ) % 2 then MlKemPolynomialRing.gamma (o / 2) ^ ((k : ℕ) / 2)
      else 0 := by
  funext o
  simp [mlKemNtt, Matrix.mulVec, dotProduct, Finsupp.single_apply]

example : mlKemNtt (b 2) = fun o : Fin 256 =>
    if (o : ℕ) % 2 = 0 then gammas.getD (o / 2) 0 else 0 := by
  rw [ntt_basis]
  decide +kernel

example : mlKemNttDomainMultiplication (mlKemNtt (b 2)) (mlKemNtt (b 3)) = mlKemNtt (b 5) := by
  rw [ntt_basis, ntt_basis, ntt_basis]
  decide +kernel

example : mlKemNttDomainMultiplication (mlKemNtt (b 255)) (mlKemNtt (b 1)) = -mlKemNtt (b 0) := by
  rw [ntt_basis, ntt_basis, ntt_basis]
  decide +kernel

end Catalogue.Tests.MlKemPolynomialRing
