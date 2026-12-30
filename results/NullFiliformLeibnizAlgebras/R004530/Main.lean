import Catalogue.NullFiliformLeibnizAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import Mathlib.Basic.Complex.Basic

namespace NullFiliformLeibnizAlgebras.R004530
open OpenTanuki Catalogue

/-- Multiplication in `NF_{k+1}` over the complex numbers needs exactly `k` products: the `k`
products `e_i e_1 = e_{i+1}` give a decomposition, and the `k` outputs `x_i y_1` are linearly
independent. -/
theorem quadraticComplexity_nullFiliform (k : ℕ) :
    StraightLine.quadraticComplexity
      (bilinearPolynomials (nullFiliformLeibnizMultiplication (k + 1) ℂ)) = k := by
  have hb : StraightLine.quadraticComplexity
      (bilinearPolynomials (nullFiliformLeibnizMultiplication (k + 1) ℂ)) =
      StraightLine.quadraticComplexity
        (Tensor.nullFiliformLeibniz (R := ℂ) (k + 1)).bilinearPolynomial := by
    rw [← NullFiliformLeibnizAlgebras.tensor_eq_nullFiliformLeibniz]
    exact Phase1.quadraticComplexity_bilinearPolynomials_structAlg _
  rw [hb]
  apply le_antisymm
  · exact (Tensor.quadraticComplexity_le_tensorRank _).trans (Tensor.rank_nullFiliformLeibniz k).1.le
  · refine le_trans ?_ (Tensor.multiplicativeComplexity_le_quadraticComplexity _)
    refine Tensor.le_multiplicativeComplexity_of_linearIndependent _ Fin.succ
      (Tensor.linearIndependent_bilinearPolynomial _ Fin.succ Fin.castSucc (fun _ => 0)
        (fun a b hab => ?_) (fun a => ?_))
    · simp only [Tensor.nullFiliformLeibniz, Fin.val_castSucc, Fin.val_succ, Fin.val_zero, true_and]
      split_ifs with h
      · exact absurd (Fin.ext (by omega)).symm hab
      · rfl
    · simp [Tensor.nullFiliformLeibniz]

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.nullFiliformLeibnizMultiplication n ℂ)) = (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [quadraticComplexity_nullFiliform, Nat.add_sub_cancel]

end NullFiliformLeibnizAlgebras.R004530