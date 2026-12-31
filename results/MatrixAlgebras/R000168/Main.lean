import Catalogue.Maps.SymmetricMatrixVectorProduct
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.Schoolbook

namespace MatrixAlgebras.R000168
open OpenTanuki Catalogue

theorem sym_entry (R : Type) [Field R] (n : ℕ) (i : Fin (n * (n + 1) / 2)) (j o : Fin n) :
    Catalogue.symmetricMatrixVectorProduct R n (Pi.single i 1) (Pi.single j 1) o =
      if upperCoord n (min o j) (max o j) min_le_max = i then 1 else 0 := by
  simp only [Catalogue.symmetricMatrixVectorProduct, LinearMap.mk₂_apply]
  rw [Finset.sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp [Pi.single_apply]

/-- The integer coefficients of the symmetric matrix-vector product. -/
def symZ (n : ℕ) : Tensor (n * (n + 1) / 2) n n ℤ := fun i j o =>
  if upperCoord n (min o j) (max o j) min_le_max = i then 1 else 0

theorem main (R : Type) [Field R] (n : ℕ) :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials (Catalogue.symmetricMatrixVectorProduct R n)) ≤ (2 * n ^ 2 - n) := by
  have hT : ∀ i j o, bilinearTensor (Pi.basisFun R (Fin (n * (n + 1) / 2))) (Pi.basisFun R (Fin n))
      (Pi.basisFun R (Fin n)) (Catalogue.symmetricMatrixVectorProduct R n) i j o =
      (symZ n i j o : R) := by
    intro i j o
    simp only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr, symZ]
    rw [sym_entry]
    split_ifs <;> simp
  rw [coordinatePolynomials_eq_bilinearPolynomial]
  refine (Tensor.totalComplexity_le_schoolbook (symZ n) _ hT
    (fun i j o => by simp only [symZ]; split_ifs <;> simp)).trans ?_
  have hc : ∀ o, (Finset.univ.filter fun ij : Fin (n * (n + 1) / 2) × Fin n =>
      symZ n ij.1 ij.2 o = 1).card ≤ n := by
    intro o
    calc _ ≤ (Finset.univ : Finset (Fin n)).card := by
          refine Finset.card_le_card_of_injOn (fun q => q.2)
            (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)) (fun q hq q' hq' h => ?_)
          have key : ∀ i j, symZ n i j o = 1 → upperCoord n (min o j) (max o j) min_le_max = i := by
            intro i j hij
            by_contra hc
            simp only [symZ] at hij
            rw [ite_eq_right hc] at hij
            exact absurd hij (by norm_num)
          rw [Finset.mem_coe, Finset.mem_filter] at hq hq'
          have h1 := key q.1 q.2 hq.2
          have h2 := key q'.1 q'.2 hq'.2
          simp only at h
          refine Prod.ext ?_ h
          rw [← h1, ← h2]
          simp only [h]
      _ = n := by simp
  calc _ ≤ ∑ _o : Fin n, (2 * n - 1) := Finset.sum_le_sum fun o _ => by have := hc o; omega
    _ = 2 * n ^ 2 - n := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · rw [Nat.mul_sub, sq]
        ring_nf

end MatrixAlgebras.R000168