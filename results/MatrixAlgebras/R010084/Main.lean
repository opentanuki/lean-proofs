import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.HankelMatrixVectorProduct

/-! Over every field, the product of an `m × n` Hankel matrix `H = (h_{i+j})` and a vector has
tensor rank at least `m + n - 1`. The map `h ↦ (v ↦ Hv)` is injective, since every antidiagonal
value is the entry of `H e_j` in some row `i`. -/

namespace MatrixAlgebras.R010084

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, for positive `m` and `n`, the product of an `m × n` Hankel matrix over
`F`, given by its `m + n - 1` antidiagonal values, and a vector has tensor rank at least
`m + n - 1`. -/
theorem main (m n : ℕ) (hm : 0 < m) (hn : 0 < n) (F : Type*) [Field F] :
    m + n - 1 ≤ bilinearRank (hankelMatrixVectorProduct F m n) := by
  have h := card_le_bilinearRank_of_triangular (Pi.basisFun F (Fin (m + n - 1)))
    (hankelMatrixVectorProduct F m n)
    (fun a => Pi.single (if h : (a : ℕ) < n then (⟨a, h⟩ : Fin n) else ⟨n - 1, by omega⟩) 1)
    (fun a => LinearMap.proj (if (a : ℕ) < n then (⟨0, hm⟩ : Fin m) else ⟨a - (n - 1), by omega⟩))
    (fun _ => 0) (fun a => ?_) (fun a a' hne hz => ?_)
  · rwa [Fintype.card_fin] at h
  · simp only [hankelMatrixVectorProduct, LinearMap.mk₂_apply, LinearMap.coe_proj,
      Function.eval, Pi.basisFun_apply]
    split_ifs with ha
    · rw [Finset.sum_eq_single ⟨a, by omega⟩]
      · simp
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp
    · rw [Finset.sum_eq_single ⟨n - 1, by omega⟩]
      · simp [Pi.single_apply, Fin.ext_iff]; omega
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp
  · exfalso
    simp only [hankelMatrixVectorProduct, LinearMap.mk₂_apply, LinearMap.coe_proj,
      Function.eval, Pi.basisFun_apply] at hz
    split_ifs at hz with ha
    · rw [Finset.sum_eq_single ⟨a, by omega⟩] at hz
      · simp [Pi.single_apply, Fin.ext_iff] at hz; omega
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp
    · rw [Finset.sum_eq_single ⟨n - 1, by omega⟩] at hz
      · simp [Pi.single_apply, Fin.ext_iff] at hz; omega
      · intro j _ hj; simp [Pi.single_apply, hj]
      · simp

end MatrixAlgebras.R010084
