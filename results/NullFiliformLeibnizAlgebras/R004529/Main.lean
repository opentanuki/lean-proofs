import Catalogue.NullFiliformLeibnizAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.DiagonalMinor
import Mathlib.Basic.Complex.Basic

/-! The null-filiform Leibniz algebra `NF_n`, `n ≥ 2`, has border rank `n - 1` over `ℂ`: its only
nonzero products of basis elements are the `n - 1` products `e_i e_1 = e_{i+1}`, one term each,
and they give a diagonal minor of size `n - 1` in the first flattening. -/

namespace NullFiliformLeibnizAlgebras.R004529
open OpenTanuki Catalogue

/-- The `n - 1` products `e_i e_1 = e_{i+1}`, one term each. -/
def decomp (k : ℕ) : Decomposition (NullFiliformLeibnizAlgebras.tensor (k + 2) ℂ) (k + 1) where
  a t i := if i = t.castSucc then 1 else 0
  b _ j := if (j : ℕ) = 0 then 1 else 0
  c t o := if o = t.succ then 1 else 0
  coefficients i j o := by
    simp only [NullFiliformLeibnizAlgebras.tensor]
    by_cases hi : (i : ℕ) < k + 1
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp only [Fin.ext_iff, Fin.val_castSucc, Fin.val_succ, mul_ite, mul_one,
          mul_zero]
        split_ifs <;> first | rfl | (exfalso; omega)
      · intro t _ ht
        have : i ≠ t.castSucc := fun h => ht (Fin.ext (by simp [h]))
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · rw [ite_eq_right_iff]
        intro h
        omega
      · intro t _
        have : i ≠ t.castSucc := fun h => hi (by rw [h]; simpa using t.isLt)
        simp [this]

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    OpenTanuki.bilinearBorderRank (Catalogue.nullFiliformLeibnizMultiplication n ℂ) = (n - 1) := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  rw [show k + 2 - 1 = k + 1 by omega]
  apply le_antisymm (borderRank_le_of_decomposition (decomp k))
  refine le_borderRank_of_diagonal_first _ (fun t => t.castSucc) (fun t => (0, t.succ)) (fun _ => 1)
    (fun _ => one_ne_zero) fun t t' => ?_
  have := t.isLt
  have := t'.isLt
  simp only [NullFiliformLeibnizAlgebras.tensor, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ,
    Fin.val_zero, true_and]
  split_ifs <;> first | rfl | (exfalso; omega)

end NullFiliformLeibnizAlgebras.R004529