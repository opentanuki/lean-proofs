import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.RankHelpers.MlKemPolynomialRing
/-! The multiplication of two NTT representations of ML-KEM, over the field `K` with `3329`
elements, has tensor rank at least `256`. It multiplies residues modulo the `128` quadratic factors
`X^2 - γ_i`, and the representation of `1`, with coordinate `1` at the even indices and `0` at the
odd ones, is a left unit, so its values span `K^(256)`. -/

namespace MlKemPolynomialRing.R010080

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over `ZMod 3329`, the ML-KEM multiplication in the NTT domain has tensor rank at least `256`:
the vector with `1` at the even indices and `0` at the odd ones is a left unit. -/
theorem main : 256 ≤ bilinearRank mlKemNttDomainMultiplication := by
  have h := finrank_le_bilinearRank_of_left_unit mlKemNttDomainMultiplication
    (fun o : Fin 256 => if (o : ℕ) % 2 = 0 then (1 : ZMod 3329) else 0) fun y => by
      funext o
      have hadd : ∀ o : Fin 256, (o : ℕ) % 2 = 0 → ((o + 1 : Fin 256) : ℕ) % 2 ≠ 0 := by
        intro o h
        have h1 : ((o + 1 : Fin 256) : ℕ) = ((o : ℕ) + 1) % 256 := by simp [Fin.val_add]
        have := o.isLt
        omega
      have hsub : ∀ o : Fin 256, (o : ℕ) % 2 ≠ 0 → ((o - 1 : Fin 256) : ℕ) % 2 = 0 := by
        intro o h
        have h1 : ((o - 1 : Fin 256) : ℕ) = (255 + (o : ℕ)) % 256 := by simp [Fin.sub_def]
        have := o.isLt
        omega
      simp only [mlKemNttDomainMultiplication, LinearMap.mk₂_apply]
      by_cases h0 : (o : ℕ) % 2 = 0
      · simp [h0, hadd o h0]
      · simp [h0, hsub o h0]
  rwa [Module.finrank_fin_fun] at h

end MlKemPolynomialRing.R010080
