import Mathlib.Basic.Complex.Basic
import Catalogue.NullFiliformLeibnizAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.IntTables

namespace NullFiliformLeibnizAlgebras.R004532
open OpenTanuki Catalogue

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.NullFiliformLeibnizAlgebras.basis n ℂ) (Catalogue.NullFiliformLeibnizAlgebras.basis n ℂ) (Catalogue.NullFiliformLeibnizAlgebras.basis n ℂ) (Catalogue.nullFiliformLeibnizMultiplication n ℂ)) ≤ (n - 1) := by
  have _hn := h_n
  rw [Catalogue.nullFiliformLeibnizMultiplication, NullFiliformLeibnizAlgebras.basis,
    coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis,
    NullFiliformLeibnizAlgebras.tensor_eq_nullFiliform]
  refine (Tensor.totalComplexity_le_schoolbook (Tensor.nullFiliform ℤ n) _
    (Tensor.nullFiliform_eq_cast ℂ n) (Tensor.nullFiliform_zero_or_one n)).trans ?_
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  have hc : ∀ o : Fin (k + 1), (Finset.univ.filter fun ij : Fin (k + 1) × Fin (k + 1) =>
      Tensor.nullFiliform ℤ (k + 1) ij.1 ij.2 o = 1).card ≤ 1 := by
    intro o
    refine Finset.card_le_one.mpr fun x hx y hy => ?_
    simp [Tensor.nullFiliform] at hx hy
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  have h0 : (Finset.univ.filter fun ij : Fin (k + 1) × Fin (k + 1) =>
      Tensor.nullFiliform ℤ (k + 1) ij.1 ij.2 0 = 1) = ∅ := by
    refine Finset.filter_false_of_mem fun x _ => ?_
    simp [Tensor.nullFiliform]
  rw [Fin.sum_univ_succ, h0, Finset.card_empty]
  have hs : ∑ o : Fin k, (2 * (Finset.univ.filter fun ij : Fin (k + 1) × Fin (k + 1) =>
      Tensor.nullFiliform ℤ (k + 1) ij.1 ij.2 o.succ = 1).card - 1) ≤ ∑ _o : Fin k, 1 :=
    Finset.sum_le_sum fun o _ => by have := hc o.succ; omega
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hs
  omega

end NullFiliformLeibnizAlgebras.R004532