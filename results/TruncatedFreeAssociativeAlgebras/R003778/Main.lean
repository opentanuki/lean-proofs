import Catalogue.TruncatedFreeAssociativeAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import Catalogue.RankHelpers.NonassociativeBounds
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Bilinear.NaiveBounds
import Catalogue.Properties.TruncatedFreeAssociativeAlgebras

namespace TruncatedFreeAssociativeAlgebras.R003778
open OpenTanuki Catalogue

/-! In the basis of words of `F⟨x_1, …, x_r⟩_{≤ d}` the product of two words vanishes unless
their lengths add up to at most `d`, so one product for each such pair of words suffices: there
are `∑_{l + l' ≤ d} r^l r^l' = ∑_{j ≤ d} (j + 1) r^j` of them. -/

open TruncatedFreeAssociativeAlgebras in
theorem tensor_eq_zero {r d : ℕ} {R : Type*} [CommRing R] (a b c)
    (h : ¬ (((wordEquiv r d a).1 : ℕ) + (wordEquiv r d b).1 ≤ d)) :
    TruncatedFreeAssociativeAlgebras.tensor r d R a b c = 0 := by
  rw [tensor_apply, ite_eq_right_iff]
  intro hc
  exfalso
  revert hc
  rintro ⟨h1, _⟩
  exact h (h1 ▸ Nat.lt_succ_iff.mp (wordEquiv r d c).1.isLt)

/-- The double geometric sum `∑_{l + l' ≤ d} r^l r^l'`. -/
theorem double_sum (r : ℚ) (hr : r ≠ 1) (d : ℕ) :
    (∑ l ∈ Finset.range (d + 1), ∑ l' ∈ Finset.range (d + 1),
        if l + l' ≤ d then r ^ l * r ^ l' else 0) =
      (((d : ℚ) + 1) * r ^ (d + 2) - ((d : ℚ) + 2) * r ^ (d + 1) + 1) / (r - 1) ^ 2 := by
  have hr' : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have inner : ∀ l ∈ Finset.range (d + 1), (∑ l' ∈ Finset.range (d + 1),
      if l + l' ≤ d then r ^ l * r ^ l' else 0) * (r - 1) = r ^ (d + 1) - r ^ l := by
    intro l hl
    rw [Finset.mem_range] at hl
    rw [← Finset.sum_filter, show (Finset.range (d + 1)).filter (fun l' => l + l' ≤ d) =
      Finset.range (d + 1 - l) by ext; simp only [Finset.mem_filter, Finset.mem_range]; omega]
    rw [← Finset.mul_sum, mul_assoc, geom_sum_mul, mul_sub, ← pow_add,
      show l + (d + 1 - l) = d + 1 by omega, mul_one]
  rw [eq_div_iff (pow_ne_zero 2 hr'), sq, ← mul_assoc, Finset.sum_mul,
    Finset.sum_congr rfl inner, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, sub_mul, geom_sum_mul]
  push_cast
  ring

open TruncatedFreeAssociativeAlgebras in
/-- A sum over pairs of words of a function of their lengths. -/
theorem sum_words (r d : ℕ) (g : ℕ → ℕ → ℚ) :
    ∑ u : Word r d, ∑ v : Word r d, g u.1 v.1 =
      ∑ l ∈ Finset.range (d + 1), ∑ l' ∈ Finset.range (d + 1), (r : ℚ) ^ l * (r : ℚ) ^ l' * g l l' := by
  rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun l => ∑ l' ∈ Finset.range (d + 1),
    (r : ℚ) ^ l * (r : ℚ) ^ l' * g l l') (d + 1)]
  refine Finset.sum_congr rfl fun l _ => ?_
  have h1 : ∀ N : Fin (r ^ (l : ℕ)), ∑ v : Word r d, g (⟨l, N⟩ : Word r d).1 v.1 =
      ∑ l' ∈ Finset.range (d + 1), (r : ℚ) ^ l' * g l l' := by
    intro N
    rw [Fintype.sum_sigma, ← Fin.sum_univ_eq_sum_range (fun l' => (r : ℚ) ^ l' * g l l') (d + 1)]
    refine Finset.sum_congr rfl fun l' _ => ?_
    dsimp only
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  rw [Finset.sum_congr rfl fun N _ => h1 N, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l' _ => ?_
  push_cast
  ring

open TruncatedFreeAssociativeAlgebras in
/-- The pairs of words whose lengths add up to at most `d`. -/
theorem card_pairs (r d : ℕ) (hr : 2 ≤ r) :
    (((Finset.univ : Finset (Fin (∑ l : Fin (d + 1), r ^ (l : ℕ)) ×
        Fin (∑ l : Fin (d + 1), r ^ (l : ℕ)))).filter
      (fun p => ((wordEquiv r d p.1).1 : ℕ) + (wordEquiv r d p.2).1 ≤ d)).card : ℚ) =
      ((((d : ℚ) + 1) * ((r : ℚ) ^ (d + 2)) - (((d : ℚ) + 2) * ((r : ℚ) ^ (d + 1)))) + 1) /
        (((r : ℚ) - 1) ^ 2) := by
  rw [Finset.natCast_card_filter, ← double_sum (r : ℚ) (by norm_cast; omega) d]
  rw [← (Equiv.prodCongr (wordEquiv r d) (wordEquiv r d)).symm.sum_comp]
  simp only [Equiv.prodCongr_symm, Equiv.prodCongr_apply, Prod.map, Equiv.apply_symm_apply]
  rw [Fintype.sum_prod_type]
  rw [sum_words r d (fun l l' => if l + l' ≤ d then 1 else 0)]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  split_ifs <;> ring

theorem main (r d : ℕ) (h_r : 2 ≤ r) (h_d : 3 ≤ d) :
    ((OpenTanuki.bilinearBorderRank (Catalogue.truncatedFreeAssociativeMultiplication r d ℂ) : ℕ) : ℚ) ≤ ((((((d : ℚ) + (1 : ℚ)) * ((r : ℚ) ^ (d + 2))) - (((d : ℚ) + (2 : ℚ)) * ((r : ℚ) ^ (d + 1)))) + (1 : ℚ)) / (((r : ℚ) - (1 : ℚ)) ^ 2)) := by
  classical
  have _ := h_d
  have h := tensorRank_le_card_support_pairs (TruncatedFreeAssociativeAlgebras.tensor r d ℂ)
    ((Finset.univ : Finset (Fin (∑ l : Fin (d + 1), r ^ (l : ℕ)) ×
        Fin (∑ l : Fin (d + 1), r ^ (l : ℕ)))).filter
      (fun p => ((TruncatedFreeAssociativeAlgebras.wordEquiv r d p.1).1 : ℕ) +
        (TruncatedFreeAssociativeAlgebras.wordEquiv r d p.2).1 ≤ d))
    (fun a b hab c => tensor_eq_zero a b c
      (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hab))
  have h2 := borderRank_le_tensorRank (TruncatedFreeAssociativeAlgebras.tensor r d ℂ)
  change ((bilinearBorderRank (LinearMap.mul ℂ (TruncatedFreeAssociativeAlgebras r d ℂ)) : ℕ) : ℚ) ≤ _
  rw [OpenTanuki.Phase1.bilinearBorderRank_structAlg, ← card_pairs r d h_r]
  exact_mod_cast h2.trans h

end TruncatedFreeAssociativeAlgebras.R003778