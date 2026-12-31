import Catalogue.DifferentiationNovikovAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Rat.Floor
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Bilinear.NaiveBounds

namespace DifferentiationNovikovAlgebras.R004376
open OpenTanuki Catalogue

/-! In the basis `1, x, …, x^(p-1)` the product `x^a ∘ x^b = b x^(a+b-1)` vanishes unless
`b ≥ 1` and `a + b ≤ p`, so one product for each of the `p(p+1)/2 - 1` such pairs suffices. -/

theorem sum_sub_id (n : ℕ) (c : ℚ) :
    ∑ i ∈ Finset.range n, (c - (i : ℚ)) = n * c - n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem card_pairs (p : ℕ) (hp : 1 ≤ p) :
    (((Finset.univ : Finset (Fin p × Fin p)).filter
      (fun q => (q.1 : ℕ) + q.2 ≤ p ∧ 1 ≤ (q.2 : ℕ))).card : ℚ) =
      (p : ℚ) * ((p : ℚ) + 1) / 2 - 1 := by
  rw [Finset.natCast_card_filter, Fintype.sum_prod_type_right]
  have h1 : ∀ b : Fin p, (∑ a : Fin p, if (a : ℕ) + b ≤ p ∧ 1 ≤ (b : ℕ) then (1 : ℚ) else 0) =
      if 1 ≤ (b : ℕ) then (p : ℚ) + 1 - (b : ℕ) else 0 := by
    intro b
    have hb := b.isLt
    split_ifs with hb1
    · rw [Fin.sum_univ_eq_sum_range (fun a => if a + (b : ℕ) ≤ p ∧ 1 ≤ (b : ℕ) then (1 : ℚ) else 0) p,
        ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [show (Finset.range p).filter (fun a => a + (b : ℕ) ≤ p ∧ 1 ≤ (b : ℕ)) =
        Finset.range (p + 1 - b) by ext a; simp only [Finset.mem_filter, Finset.mem_range]; omega]
      rw [Finset.card_range, Nat.cast_sub (by omega)]
      push_cast
      ring
    · exact Finset.sum_eq_zero fun a _ => by rw [ite_eq_right_iff]; intro h; omega
  rw [Finset.sum_congr rfl fun b _ => h1 b,
    Fin.sum_univ_eq_sum_range (fun b => if 1 ≤ b then (p : ℚ) + 1 - (b : ℕ) else 0) p]
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by omega⟩
  rw [Finset.sum_range_succ']
  simp only [Nat.le_add_left, ite_true, Nat.one_le_iff_ne_zero, ne_eq, not_true_eq_false,
    ite_false, add_zero]
  rw [Finset.sum_congr rfl fun i _ => show ((q + 1 : ℕ) : ℚ) + 1 - ((i + 1 : ℕ) : ℚ) =
    ((q : ℚ) + 1) - (i : ℚ) by push_cast; ring, sum_sub_id]
  push_cast
  ring

theorem main (p : ℕ) [Fact p.Prime] (F : Type) [Field F] [CharP F p] (h_p : 3 ≤ p) :
    ((OpenTanuki.bilinearRank (Catalogue.differentiationNovikovProduct p F) : ℕ) : ℚ) ≤ ((((p : ℚ) * ((p : ℚ) + (1 : ℚ))) / (2 : ℚ)) - (1 : ℚ)) := by
  classical
  have _ := h_p
  have h := tensorRank_le_card_support_pairs (DifferentiationNovikovAlgebras.tensor p F)
    ((Finset.univ : Finset (Fin p × Fin p)).filter
      (fun q => (q.1 : ℕ) + q.2 ≤ p ∧ 1 ≤ (q.2 : ℕ)))
    (fun a b hab c => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hab
      simp only [DifferentiationNovikovAlgebras.tensor]
      split_ifs with hc
      · rcases hab with h1 | h1
        · have := c.isLt; omega
        · have : (b : ℕ) = 0 := by omega
          simp [this]
      · rfl)
  change ((algebraRank F (DifferentiationNovikovAlgebras p F) : ℕ) : ℚ) ≤ _
  rw [OpenTanuki.Phase1.algebraRank_structAlg, ← card_pairs p (by omega)]
  exact_mod_cast h

end DifferentiationNovikovAlgebras.R004376