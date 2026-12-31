import Mathlib.Basic.Real.Basic
import Catalogue.JordanSpinFactors
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.IntTables

namespace JordanSpinFactors.R004543
open OpenTanuki Catalogue

theorem main (m : ℕ) (h_m : 2 ≤ m) :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.JordanSpinFactors.basis m ℝ) (Catalogue.JordanSpinFactors.basis m ℝ) (Catalogue.JordanSpinFactors.basis m ℝ) (Catalogue.jordanSpinFactorProduct m ℝ)) ≤ (5 * m + 1) := by
  have _hm := h_m
  rw [Catalogue.jordanSpinFactorProduct, JordanSpinFactors.basis, coordinatePolynomialsIn_mul,
    StructAlg.structureTensor_basis]
  refine (Tensor.totalComplexity_le_schoolbook (Tensor.spinFactor ℤ m) _
    (Tensor.spinFactor_eq_cast ℝ m) (Tensor.spinFactor_zero_or_one m)).trans ?_
  rw [Fin.sum_univ_succ]
  have h0 : (Finset.univ.filter fun ij : Fin (m + 1) × Fin (m + 1) =>
      Tensor.spinFactor ℤ m ij.1 ij.2 0 = 1).card ≤ m + 1 := by
    calc _ ≤ (Finset.univ : Finset (Fin (m + 1))).card := by
          refine Finset.card_le_card_of_injOn Prod.fst (fun q _ => Finset.mem_coe.mpr
            (Finset.mem_univ _)) (fun q hq q' hq' hqq => ?_)
          rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
          simp only [Tensor.spinFactor, Fin.val_zero, ↓reduceIte] at hq hq'
          refine Prod.ext hqq ?_
          split_ifs at hq hq' with h1 h2 <;> simp_all
      _ = m + 1 := by simp
  have hs : ∀ o : Fin m, (Finset.univ.filter fun ij : Fin (m + 1) × Fin (m + 1) =>
      Tensor.spinFactor ℤ m ij.1 ij.2 o.succ = 1).card ≤ 2 := by
    intro o
    calc _ ≤ ({((0 : Fin (m + 1)), o.succ), (o.succ, (0 : Fin (m + 1)))} :
          Finset (Fin (m + 1) × Fin (m + 1))).card := by
          refine Finset.card_le_card fun q hq => ?_
          rw [Finset.mem_filter] at hq
          have hq2 := hq.2
          simp only [Tensor.spinFactor, Fin.val_succ, Nat.add_one_ne_zero, ↓reduceIte] at hq2
          simp only [Finset.mem_insert, Finset.mem_singleton]
          split_ifs at hq2 with h2
          · rcases h2 with ⟨h3, h4⟩ | ⟨h3, h4⟩
            · left; exact Prod.ext (Fin.ext h3) h4
            · right; exact Prod.ext h4 (Fin.ext h3)
          · simp at hq2
      _ ≤ 2 := Finset.card_le_two
  have hsum : ∑ o : Fin m, (2 * (Finset.univ.filter fun ij : Fin (m + 1) × Fin (m + 1) =>
      Tensor.spinFactor ℤ m ij.1 ij.2 o.succ = 1).card - 1) ≤ ∑ _o : Fin m, 3 :=
    Finset.sum_le_sum fun o _ => by have := hs o; omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  omega

end JordanSpinFactors.R004543