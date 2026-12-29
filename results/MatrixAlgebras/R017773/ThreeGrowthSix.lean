import MatrixAlgebras.R017773.ThreeGrowthLoss
import MatrixAlgebras.R017773.ThreeGrowthCut

/-! A six-label complement must accommodate at least twelve independent
columns on both standard flattenings. Compare the reverse losses. -/
namespace MatrixAlgebras.R017773.ThreeGrowth
open OpenTanuki Matrix Finset MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Incidence MatrixAlgebras.R017773.Small
noncomputable section
variable {I : Type} [Fintype I] [DecidableEq I]

lemma six_bound (M N K : Labels I) (sz : Fintype.card I = 6)
    (h₁ : 12 ≤ dim (tr M) N) (h₂ : 12 ≤ dim M K)
    (h₃ : dim M N + dim (tr M) K + 22 ≤ rowdim M + 18 + amount N + amount K) :
    False := by
  have lk := block_nullity M
  change nullity M + rowdim M = _ at lk
  rw [sz] at lk
  have h₄ := h₂.trans (dim_le M K)
  have du := dim_formula M N
  have dv := dim_formula M K
  have dt := dim_formula (tr M) N
  have dw := dim_formula (tr M) K
  have dl := drop_le M N
  have dr := drop_le (tr M) K
  rw [tr_nullity] at dr
  have n : 4 ≤ amount N := by omega
  have k : 4 ≤ amount K := by omega
  have c : nullity M ≤ 6 := by omega
  by_cases x : amount N = 4
  · have z : drop (tr M) N = 0 := by omega
    have a := compare_loss M N K z
    rw [sz] at a
    by_cases y : amount K = 4
    · have b := compare_loss (tr M) K N (by rw [tr_tr]; omega)
      rw [sz,x,tr_nullity] at b
      rw [y] at a
      omega
    · have yl : 6 - amount K ≤ 1 := by omega
      have a' := a.trans (Nat.add_le_add_right
        (Nat.mul_le_mul_right (nullity M - drop M N) yl) _)
      by_cases five : amount K = 5
      · omega
      have zero := full_loss (tr M) K (by rw [tr_nullity]; omega)
      rw [tr_tr,tr_nullity] at zero
      have all := full_loss M N (by omega)
      omega
  · by_cases y : amount K = 4
    · have a := compare_loss (tr M) K N (by rw [tr_tr]; omega)
      rw [sz,tr_nullity] at a
      have xl : 6 - amount N ≤ 1 := by omega
      have a' := a.trans (Nat.add_le_add_right
        (Nat.mul_le_mul_right (nullity M - drop (tr M) K) xl) _)
      by_cases five : amount N = 5
      · omega
      have all := full_loss (tr M) K (by rw [tr_nullity]; omega)
      rw [tr_tr,tr_nullity] at all
      omega
    · have all := full_loss M N (by omega)
      omega

abbrev room (J : Finset Idx) (M N : Labels Idx) :=
  Module.finrank ℂ ((mixed M N).mulVecLin.range ⊓ (project J).ker : Submodule ℂ (Box Idx))

def paid (J : Finset Idx) (M N : Labels Idx) : Prop :=
  11 ≤ room J M N + amount (sub J N)

theorem six (d : SquareAlgorithm ℂ 21) (J : Finset Idx) (sz : J.card = 6)
    (low : ∀ i ∈ Jᶜ, (U d i).rank ≤ 1)
    (first : paid J (tr (U d)) (W d)) (second : paid J (U d) (V d)) : False := by
  have cut := small_sub Jᶜ (U d) low
  rw [card_compl,sz,Fintype.card_fin] at cut
  have a := (direct d).trans (cut_rank J _ _)
  rw [sub_tr,sub_tr,rowdim_tr] at a
  have b := (other_direct d).trans (cut_rank J _ _)
  refine six_bound (sub J (U d)) (sub J (V d)) (sub J (W d))
    ((Fintype.card_coe J).trans sz) (by omega) (by omega) ?_
  have rev := reverse_bound d
  change _ ≤ rowdim (U d) + 3 at rev
  rw [total_sub J,← sub_rank J (U d) (V d),← sub_rank J (tr (U d)) (W d),sub_tr] at rev
  unfold paid room at first second
  omega

end
end MatrixAlgebras.R017773.ThreeGrowth
