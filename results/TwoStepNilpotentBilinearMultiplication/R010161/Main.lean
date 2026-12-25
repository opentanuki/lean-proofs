import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.TwoStepNilpotentBilinearMultiplication

/-! Over every commutative ring with the strong rank condition, the multiplication of the two-step
nilpotent algebra `R^r \oplus R^s` of a bilinear map `\beta \colon R^r × R^r \to R^s` has tensor
rank at most `r^2`: only the products of two coordinates in `R^r` are nonzero, one for each pair of
them. -/

namespace TwoStepNilpotentBilinearMultiplication.R010161

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, the multiplication of the
two-step nilpotent algebra of the structure constants `b` has tensor rank at most `r ^ 2`. -/
theorem main (r s : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] (b : Fin r → Fin r → Fin s → R) :
    bilinearRank (twoStepNilpotentBilinearMultiplication r s R b) ≤ r ^ 2 := by
  rw [twoStepNilpotentBilinearMultiplication, bilinearRank_tensorBilin]
  refine (tensorRank_le_card_of_support _
    (fun ij : Fin r × Fin r => (Fin.castAdd s ij.1, Fin.castAdd s ij.2)) fun i j k h => ?_).trans_eq
    (by simp [sq])
  simp only [twoStepNilpotentBilinearTensor] at h
  split_ifs at h with hc
  · exact ⟨(⟨i, hc.1⟩, ⟨j, hc.2.1⟩), rfl⟩
  · exact absurd rfl h

end TwoStepNilpotentBilinearMultiplication.R010161
