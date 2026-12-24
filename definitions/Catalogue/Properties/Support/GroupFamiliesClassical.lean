import Catalogue.Properties.Support.GroupFamilies
import Mathlib.LinearAlgebra.SymplecticGroup
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Helpers for the properties of the finite classical groups of the area `groups`: the embedding
`A ↦ [[A, 0], [0, (A^{-1})ᵀ]]` of `GL_n(K)` into `GL_{2n}(K)`, whose image is symplectic and
preserves the form `x · y` on `K^n ⊕ K^n`, and the reindexing of `Fin 1 ⊕ Fin 1` as `Fin 2`, under
which `Sp_2(K)` contains `SL_2(K)` and lies in `GL_2(K)`. -/

namespace Catalogue.Properties.GroupFamiliesClassical

open Matrix

variable {n : ℕ} {K : Type*} [Field K]

/-- The block matrix `[[A, 0], [0, (A^{-1})ᵀ]]` of `A ∈ GL_n(K)`. -/
def blockMatrix (g : GL (Fin n) K) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fromBlocks g.val 0 0 (g⁻¹).valᵀ

/-- The block matrices multiply as the matrices of `GL_n(K)` do. -/
theorem blockMatrix_mul (g h : GL (Fin n) K) :
    blockMatrix (g * h) = blockMatrix g * blockMatrix h := by
  rw [blockMatrix, blockMatrix, blockMatrix, fromBlocks_multiply]
  simp [_root_.mul_inv_rev, Matrix.transpose_mul]

/-- The block matrix of the identity is the identity. -/
theorem blockMatrix_one : blockMatrix (1 : GL (Fin n) K) = 1 := by
  simp [blockMatrix, fromBlocks_one]

/-- The embedding `A ↦ [[A, 0], [0, (A^{-1})ᵀ]]` of `GL_n(K)` into `GL_{2n}(K)`. -/
def blockHom : GL (Fin n) K →* GL (Fin n ⊕ Fin n) K where
  toFun g := ⟨blockMatrix g, blockMatrix g⁻¹, by rw [← blockMatrix_mul, mul_inv_cancel, blockMatrix_one],
    by rw [← blockMatrix_mul, inv_mul_cancel, blockMatrix_one]⟩
  map_one' := Units.ext blockMatrix_one
  map_mul' g h := Units.ext (blockMatrix_mul g h)

/-- The matrix of `blockHom A` is `[[A, 0], [0, (A^{-1})ᵀ]]`. -/
theorem blockHom_val (g : GL (Fin n) K) : (blockHom g).val = blockMatrix g := rfl

/-- The upper left block of `blockHom A` is `A`. -/
theorem toBlocks₁₁_blockHom (g : GL (Fin n) K) : (blockHom g).val.toBlocks₁₁ = g.val := by
  simp [blockHom_val, blockMatrix]

/-- The embedding `blockHom` is injective. -/
theorem blockHom_injective : Function.Injective (blockHom : GL (Fin n) K →* GL (Fin n ⊕ Fin n) K) :=
  fun g h e => Units.ext (by rw [← toBlocks₁₁_blockHom, e, toBlocks₁₁_blockHom])

/-- The block matrix `[[A, 0], [0, (A^{-1})ᵀ]]` is symplectic. -/
theorem blockMatrix_mem_symplecticGroup (g : GL (Fin n) K) :
    blockMatrix g ∈ symplecticGroup (Fin n) K := by
  rw [SymplecticGroup.mem_iff, blockMatrix, J, fromBlocks_transpose, fromBlocks_multiply,
    fromBlocks_multiply]
  have h2 : (g⁻¹).valᵀ * g.valᵀ = 1 := by rw [← Matrix.transpose_mul, ← Units.val_mul,
    mul_inv_cancel, Units.val_one, transpose_one]
  simpa using h2

/-- The block matrix `[[A, 0], [0, (A^{-1})ᵀ]]` preserves the form `x · y` on `K^n ⊕ K^n`:
`(Ax) · ((A^{-1})ᵀ y) = x · y`. -/
theorem dotProduct_blockMatrix (g : GL (Fin n) K) (v : Fin n ⊕ Fin n → K) :
    dotProduct ((blockMatrix g *ᵥ v) ∘ Sum.inl) ((blockMatrix g *ᵥ v) ∘ Sum.inr) =
      dotProduct (v ∘ Sum.inl) (v ∘ Sum.inr) := by
  have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (i | i) <;> rfl
  rw [hv, blockMatrix, fromBlocks_mulVec]
  simp only [Matrix.zero_mulVec, add_zero, zero_add, Sum.elim_comp_inl, Sum.elim_comp_inr]
  rw [dotProduct_mulVec, vecMul_transpose, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, one_mulVec]

/-- The reindexing `Fin 1 ⊕ Fin 1 ≃ Fin 2`. -/
abbrev e2 : Fin 1 ⊕ Fin 1 ≃ Fin 2 := finSumFinEquiv

/-- Let `B` be a `2 × 2` matrix of determinant one. Then `B`, reindexed to `Fin 1 ⊕ Fin 1`, is
symplectic: `B J Bᵀ = det(B) J` for `J = [[0, -1], [1, 0]]`. -/
theorem reindex_mem_symplecticGroup (B : Matrix (Fin 2) (Fin 2) K) (hB : B.det = 1) :
    reindex e2.symm e2.symm B ∈ symplecticGroup (Fin 1) K := by
  rw [SymplecticGroup.mem_iff]
  rw [Matrix.det_fin_two] at hB
  have e0 : e2 (Sum.inl 0) = 0 := rfl
  have e1 : e2 (Sum.inr 0) = 1 := rfl
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fintype.sum_sum_type, J, reindex_apply, e0, e1] <;>
    first | ring1 | linear_combination hB | linear_combination (-1 : K) * hB

end Catalogue.Properties.GroupFamiliesClassical
