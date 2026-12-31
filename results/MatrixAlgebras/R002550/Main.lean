import Mathlib.Basic.Complex.Basic
import Catalogue.Maps.MatrixProductsWithARowSwappedFactor
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.Schoolbook

namespace MatrixAlgebras.R002550
open OpenTanuki Catalogue

theorem rs_entry (m : ℕ) (r r' j' j'' kk : Fin 2) (c c' : Fin m) :
    Catalogue.matrixProductsWithARowSwappedFactor ℂ m (Pi.single (finProdFinEquiv (r', j')) 1)
      (Pi.single (finProdFinEquiv (j'', c')) 1) (finProdFinEquiv (kk, finProdFinEquiv (r, c))) =
      if r' = r ∧ c' = c ∧ (j'' : ℕ) = (if kk = 0 then (j' : ℕ) else 1 - j') then 1 else 0 := by
  fin_cases kk <;> simp [-finProdFinEquiv_symm_apply, Catalogue.matrixProductsWithARowSwappedFactor,
    vecOfMatrix, Matrix.mul_apply, denseOfCoords, Pi.single_apply, Fin.sum_univ_two]
  all_goals (fin_cases j' <;> fin_cases j'' <;> by_cases hr : r = r' <;> by_cases hc : c = c' <;>
    simp_all [eq_comm])

/-- The integer coefficients of the two products with a row-swapped factor. -/
def rsZ (m : ℕ) : Tensor (2 * 2) (2 * m) (2 * (2 * m)) ℤ := fun i j o =>
  if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm (finProdFinEquiv.symm o).2).1 ∧
      (finProdFinEquiv.symm j).2 = (finProdFinEquiv.symm (finProdFinEquiv.symm o).2).2 ∧
      ((finProdFinEquiv.symm j).1 : ℕ) = (if (finProdFinEquiv.symm o).1 = 0 then
        ((finProdFinEquiv.symm i).2 : ℕ) else 1 - (finProdFinEquiv.symm i).2) then 1 else 0

theorem main (m : ℕ) :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials (Catalogue.matrixProductsWithARowSwappedFactor ℂ m)) ≤ (12 * m) := by
  have hT : ∀ i j o, bilinearTensor (Pi.basisFun ℂ (Fin (2 * 2))) (Pi.basisFun ℂ (Fin (2 * m)))
      (Pi.basisFun ℂ (Fin (2 * (2 * m)))) (Catalogue.matrixProductsWithARowSwappedFactor ℂ m) i j o =
      (rsZ m i j o : ℂ) := by
    intro i j o
    obtain ⟨⟨r', j'⟩, rfl⟩ := finProdFinEquiv.surjective i
    obtain ⟨⟨j'', c'⟩, rfl⟩ := finProdFinEquiv.surjective j
    obtain ⟨⟨kk, e⟩, rfl⟩ := finProdFinEquiv.surjective o
    obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective e
    simp only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr, rsZ, Equiv.symm_apply_apply]
    rw [rs_entry]
    split_ifs <;> simp_all
  rw [coordinatePolynomials_eq_bilinearPolynomial]
  refine (Tensor.totalComplexity_le_schoolbook (rsZ m) _ hT
    (fun i j o => by simp only [rsZ]; split_ifs <;> simp)).trans ?_
  have hc : ∀ o, (Finset.univ.filter fun ij : Fin (2 * 2) × Fin (2 * m) =>
      rsZ m ij.1 ij.2 o = 1).card ≤ 2 := by
    intro o
    calc _ ≤ (Finset.univ : Finset (Fin 2)).card := by
          refine Finset.card_le_card_of_injOn (fun q => (finProdFinEquiv.symm q.1).2)
            (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun q hq q' hq' h => ?_)
          rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
          have key : ∀ i j, rsZ m i j o = 1 →
              (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm (finProdFinEquiv.symm o).2).1 ∧
              (finProdFinEquiv.symm j).2 = (finProdFinEquiv.symm (finProdFinEquiv.symm o).2).2 ∧
              ((finProdFinEquiv.symm j).1 : ℕ) = (if (finProdFinEquiv.symm o).1 = 0 then
                ((finProdFinEquiv.symm i).2 : ℕ) else 1 - (finProdFinEquiv.symm i).2) := by
            intro i j hij
            by_contra hc
            simp only [rsZ] at hij
            rw [ite_eq_right hc] at hij
            exact absurd hij (by norm_num)
          obtain ⟨a1, a2, a3⟩ := key q.1 q.2 hq.2
          obtain ⟨b1, b2, b3⟩ := key q'.1 q'.2 hq'.2
          simp only at h
          refine Prod.ext (finProdFinEquiv.symm.injective (Prod.ext (a1.trans b1.symm) h))
            (finProdFinEquiv.symm.injective (Prod.ext (Fin.ext ?_) (a2.trans b2.symm)))
          rw [a3, b3, h]
      _ = 2 := by simp
  calc _ ≤ ∑ _o : Fin (2 * (2 * m)), 3 := Finset.sum_le_sum fun o _ => by have := hc o; omega
    _ = 12 * m := by simp; ring

end MatrixAlgebras.R002550