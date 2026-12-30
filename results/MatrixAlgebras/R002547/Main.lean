import Catalogue.Maps.MatrixProductsWithARowSwappedFactor
import OpenTanuki.Bilinear.NaiveBounds
import OpenTanuki.Bilinear.Substitution
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the pair of products `(AB, AB')` of a `2 × 2` matrix `A` and a
`2 × m` matrix `B`, where `B'` is `B` with its rows exchanged, has tensor rank `4m`. Every
standard basis vector of the output is a value, `E_{ik} E_{0c}`, which bounds the rank from below.
The sum and the difference of the two products are `(A_{i0} ± A_{i1})(B_{0c} ± B_{1c})`, which
gives `4m` products. -/

namespace MatrixAlgebras.R002547
open OpenTanuki Catalogue

theorem apply_zero (m : ℕ) (x : Fin (2 * 2) → ℂ) (y : Fin (2 * m) → ℂ) (i : Fin 2) (c : Fin m) :
    matrixProductsWithARowSwappedFactor ℂ m x y (finProdFinEquiv (0, finProdFinEquiv (i, c))) =
      x (finProdFinEquiv (i, 0)) * y (finProdFinEquiv (0, c)) +
        x (finProdFinEquiv (i, 1)) * y (finProdFinEquiv (1, c)) := by
  simp [-finProdFinEquiv_symm_apply, matrixProductsWithARowSwappedFactor, vecOfMatrix,
    denseOfCoords, Matrix.mul_apply, Fin.sum_univ_two]

theorem apply_one (m : ℕ) (x : Fin (2 * 2) → ℂ) (y : Fin (2 * m) → ℂ) (i : Fin 2) (c : Fin m) :
    matrixProductsWithARowSwappedFactor ℂ m x y (finProdFinEquiv (1, finProdFinEquiv (i, c))) =
      x (finProdFinEquiv (i, 0)) * y (finProdFinEquiv (1, c)) +
        x (finProdFinEquiv (i, 1)) * y (finProdFinEquiv (0, c)) := by
  simp [-finProdFinEquiv_symm_apply, matrixProductsWithARowSwappedFactor, vecOfMatrix,
    denseOfCoords, Matrix.mul_apply, Fin.sum_univ_two]

theorem main (m : ℕ) :
    OpenTanuki.bilinearRank (Catalogue.matrixProductsWithARowSwappedFactor ℂ m) = (4 * m) := by
  apply le_antisymm
  · let σ : Fin 2 → ℂ := fun s => if s = 0 then 1 else -1
    have h := bilinearRank_le_of_sum (Finset.univ : Finset (Fin 2 × Fin 2 × Fin m))
      (f := matrixProductsWithARowSwappedFactor ℂ m)
      (fun t => LinearMap.proj (finProdFinEquiv (t.2.1, 0)) +
        σ t.1 • LinearMap.proj (finProdFinEquiv (t.2.1, 1)))
      (fun t => LinearMap.proj (finProdFinEquiv (0, t.2.2)) +
        σ t.1 • LinearMap.proj (finProdFinEquiv (1, t.2.2)))
      (fun t => (1 / 2 : ℂ) • (Pi.single (finProdFinEquiv (0, finProdFinEquiv (t.2.1, t.2.2))) 1 +
        σ t.1 • Pi.single (finProdFinEquiv (1, finProdFinEquiv (t.2.1, t.2.2))) 1)) (by
      intro x y
      funext o
      obtain ⟨⟨k, e⟩, rfl⟩ := finProdFinEquiv.surjective o
      obtain ⟨⟨i, c⟩, rfl⟩ := finProdFinEquiv.surjective e
      rw [Finset.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
      fin_cases k
      · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, apply_zero]
        simp [σ, Pi.single_apply, Finset.sum_ite_eq]
        ring
      · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, apply_one]
        simp [σ, Pi.single_apply, Finset.sum_ite_eq]
        ring)
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
    omega
  · have h := card_le_bilinearRank_of_basis_values (Pi.basisFun ℂ (Fin (2 * (2 * m))))
      (matrixProductsWithARowSwappedFactor ℂ m) Finset.univ (fun o _ => by
        obtain ⟨⟨k, e⟩, rfl⟩ := finProdFinEquiv.surjective o
        obtain ⟨⟨i, c⟩, rfl⟩ := finProdFinEquiv.surjective e
        refine ⟨Pi.single (finProdFinEquiv (i, k)) 1, Pi.single (finProdFinEquiv (0, c)) 1, ?_⟩
        funext o'
        obtain ⟨⟨k', e'⟩, rfl⟩ := finProdFinEquiv.surjective o'
        obtain ⟨⟨i', c'⟩, rfl⟩ := finProdFinEquiv.surjective e'
        fin_cases k' <;> fin_cases k
        · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, apply_zero]
          simp [Pi.single_apply, Pi.basisFun_apply]
          try (split_ifs <;> simp_all)
        · rw [show ((⟨0, by decide⟩ : Fin 2)) = 0 from rfl, apply_zero]
          simp [Pi.single_apply, Pi.basisFun_apply]
        · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, apply_one]
          simp [Pi.single_apply, Pi.basisFun_apply]
        · rw [show ((⟨1, by decide⟩ : Fin 2)) = 1 from rfl, apply_one]
          simp [Pi.single_apply, Pi.basisFun_apply]
          try (split_ifs <;> simp_all))
    simp only [Finset.card_univ, Fintype.card_fin] at h
    omega

end MatrixAlgebras.R002547