import Catalogue.Maps.MatrixProductsWithARowSwappedFactor
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.SelectionFlattening
import Mathlib.Basic.Complex.Basic

/-! The pair of products `(AB, AB')` of a `2 × 2` matrix `A` and a `2 × m` matrix `B`, with `B'` the
matrix `B` with its rows exchanged, has border rank `4m` over `ℂ`. For each row `i` of `A` and
column `k` of `B`, the sums and differences of the two entries `(AB)_ik` and `(AB')_ik` are the
products `(a_i0 ± a_i1)(b_0k ± b_1k)`, which gives `4m` products. The `4m` outputs are independent
coordinates of the product, so the third flattening has full rank `4m`. -/

namespace MatrixAlgebras.R002548
open OpenTanuki Catalogue

/-- The coefficient tensor: `a_ij b_j'k` enters the entry `(i, k)` of `AB` when `j' = j` and of
`AB'` when `j' = 1 - j`. -/
def T0 (m : ℕ) : Tensor (2 * 2) (2 * m) (2 * (2 * m)) ℂ := fun a b o =>
  if (finProdFinEquiv.symm a).1 = (finProdFinEquiv.symm (finProdFinEquiv.symm o).2).1 ∧
      (finProdFinEquiv.symm b).2 = (finProdFinEquiv.symm (finProdFinEquiv.symm o).2).2 ∧
      (finProdFinEquiv.symm b).1 = (if (finProdFinEquiv.symm o).1 = 0 then (finProdFinEquiv.symm a).2
        else Fin.rev (finProdFinEquiv.symm a).2) then 1 else 0

theorem tensor_eq (m : ℕ) : bilinearTensor (Pi.basisFun ℂ (Fin (2 * 2))) (Pi.basisFun ℂ (Fin (2 * m)))
    (Pi.basisFun ℂ (Fin (2 * (2 * m)))) (matrixProductsWithARowSwappedFactor ℂ m) = T0 m := by
  funext a b o
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨j', k⟩, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨⟨s, e⟩, rfl⟩ := finProdFinEquiv.surjective o
  obtain ⟨⟨i', k'⟩, rfl⟩ := finProdFinEquiv.surjective e
  simp only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr, matrixProductsWithARowSwappedFactor,
    LinearMap.mk₂_apply, T0, Equiv.symm_apply_apply]
  fin_cases s <;>
    simp [vecOfMatrix, denseOfCoords, Matrix.mul_apply, Fin.sum_univ_two, Pi.single_apply] <;>
    fin_cases i <;> fin_cases j <;> fin_cases j' <;> fin_cases i' <;> simp [eq_comm]

/-- The sign `+1` or `-1` of the index `σ`. -/
def sg (σ : Fin 2) : ℂ := if σ = 0 then 1 else -1

/-- Four products per column: `(a_i0 ± a_i1)(b_0k ± b_1k)` for each row `i` and sign. -/
noncomputable def decomp (m : ℕ) : Decomposition (T0 m) (2 * (m * 2)) where
  a t x := if (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm t).1 then
    sg ((finProdFinEquiv.symm (finProdFinEquiv.symm t).2).2) ^ ((finProdFinEquiv.symm x).2 : ℕ) else 0
  b t y := if (finProdFinEquiv.symm y).2 = (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).1 then
    sg ((finProdFinEquiv.symm (finProdFinEquiv.symm t).2).2) ^ ((finProdFinEquiv.symm y).1 : ℕ) else 0
  c t o := if (finProdFinEquiv.symm (finProdFinEquiv.symm o).2).1 = (finProdFinEquiv.symm t).1 ∧
      (finProdFinEquiv.symm (finProdFinEquiv.symm o).2).2 =
        (finProdFinEquiv.symm (finProdFinEquiv.symm t).2).1 then
    sg ((finProdFinEquiv.symm (finProdFinEquiv.symm t).2).2) ^ ((finProdFinEquiv.symm o).1 : ℕ) / 2 else 0
  coefficients x y o := by
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨j', k⟩, rfl⟩ := finProdFinEquiv.surjective y
    obtain ⟨⟨s, e⟩, rfl⟩ := finProdFinEquiv.surjective o
    obtain ⟨⟨i', k'⟩, rfl⟩ := finProdFinEquiv.surjective e
    rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type]
    simp_rw [← finProdFinEquiv.sum_comp]
    simp only [Equiv.symm_apply_apply, Fintype.sum_prod_type, Fin.sum_univ_two, T0]
    fin_cases i <;> fin_cases i' <;> fin_cases s <;> fin_cases j <;> fin_cases j' <;>
      simp [sg, ite_mul, mul_ite, Finset.sum_add_distrib, Finset.sum_ite_eq,
        eq_comm] <;> split_ifs <;> norm_num

theorem main (m : ℕ) :
    OpenTanuki.bilinearBorderRank (Catalogue.matrixProductsWithARowSwappedFactor ℂ m) = (4 * m) := by
  rw [bilinearBorderRank_eq (Pi.basisFun ℂ (Fin (2 * 2))) (Pi.basisFun ℂ (Fin (2 * m)))
    (Pi.basisFun ℂ (Fin (2 * (2 * m)))), tensor_eq]
  apply le_antisymm
  · exact (borderRank_le_of_decomposition (decomp m)).trans (by ring_nf; rfl)
  · have h := le_borderRank_of_selection_third (T0 m)
      (fun o => (finProdFinEquiv ((finProdFinEquiv.symm (finProdFinEquiv.symm o).2).1, 0),
        finProdFinEquiv ((finProdFinEquiv.symm o).1, (finProdFinEquiv.symm (finProdFinEquiv.symm o).2).2)))
      (fun o o' => by
        obtain ⟨⟨s, e⟩, rfl⟩ := finProdFinEquiv.surjective o
        obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective e
        obtain ⟨⟨s', e'⟩, rfl⟩ := finProdFinEquiv.surjective o'
        obtain ⟨⟨i', k'⟩, rfl⟩ := finProdFinEquiv.surjective e'
        simp only [T0, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
        fin_cases s <;> fin_cases s' <;> simp [eq_comm, and_comm])
    omega

end MatrixAlgebras.R002548