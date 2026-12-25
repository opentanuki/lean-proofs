import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.ToeplitzMatrixVectorProduct

/-! Over every field, the product of an `m × n` Toeplitz matrix `T = (t_{i-j})` and a vector has
tensor rank at least `m + n - 1`. The map `t ↦ (v ↦ Tv)` is injective, since every diagonal value
`t_d` is the entry of `T e_j` in some row `i` with `i - j = d`. -/

namespace MatrixAlgebras.R010082

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, for positive `m` and `n`, the product of an `m × n` Toeplitz matrix over
`F`, given by its `m + n - 1` diagonal values, and a vector has tensor rank at least `m + n - 1`. -/
theorem main (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (F : Type*) [Field F] :
    m + n - 1 ≤ bilinearRank (toeplitzMatrixVectorProduct F m n) := by
  have h := card_le_bilinearRank_of_triangular (Pi.basisFun F (Fin (m + n - 1)))
    (toeplitzMatrixVectorProduct F m n)
    (fun a => Pi.single (if (a : ℕ) < n then (⟨n - 1 - a, by omega⟩ : Fin n) else ⟨0, hn⟩) 1)
    (fun a => LinearMap.proj (if (a : ℕ) < n then (⟨0, hm⟩ : Fin m) else ⟨a - (n - 1), by omega⟩))
    (fun _ => 0) (fun a => ?_) (fun a a' hne hz => ?_)
  · rwa [Fintype.card_fin] at h
  · simp only [toeplitzMatrixVectorProduct, LinearMap.mk₂_apply, LinearMap.coe_proj,
      Function.eval, Pi.basisFun_apply]
    split_ifs with ha
    · rw [Finset.sum_eq_single ⟨n - 1 - a, by omega⟩]
      · simp [Pi.single_apply, Fin.ext_iff]; omega
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp
    · rw [Finset.sum_eq_single ⟨0, hn⟩]
      · simp [Pi.single_apply, Fin.ext_iff]; omega
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp
  · exfalso
    simp only [toeplitzMatrixVectorProduct, LinearMap.mk₂_apply, LinearMap.coe_proj,
      Function.eval, Pi.basisFun_apply] at hz
    split_ifs at hz with ha
    · rw [Finset.sum_eq_single ⟨n - 1 - a, by omega⟩] at hz
      · simp [Pi.single_apply, Fin.ext_iff] at hz; omega
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp
    · rw [Finset.sum_eq_single ⟨0, hn⟩] at hz
      · simp [Pi.single_apply, Fin.ext_iff] at hz; omega
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp

end MatrixAlgebras.R010082
