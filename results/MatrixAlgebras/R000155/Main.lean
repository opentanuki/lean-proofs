import OpenTanuki.Catalogue.StructuredMatrixProducts
import OpenTanuki.Standard.MatrixMultiplication
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Over every field, the multiplication of a `2 × 2` matrix by a `2 × p` matrix has border rank at
least `3 p`. A projection of the first mode to dimension 3 makes the degree-one Koszul flattening a
Kronecker product of a `6 × 6` integer matrix of determinant `-1` with the identity of size `p`, so
it has a minor of size `6 p` with an explicit inverse. -/

namespace MatrixAlgebras.R000155

open OpenTanuki Matrix
open scoped Kronecker

private def projectionTable : List ℤ := [0,1,0,0,0,-1,-1,0,1,-1,0,1]

private def projection : Matrix (Fin 3) (Fin (2 * 2)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 4 + a.val) 0

private def rowsSmall (r : Fin 6) : Set.powersetCard (Fin 3) 1 × Fin 2 :=
  (maskSubset (by decide) ([1, 2, 4].getD (r.val / 2) 0), ⟨r.val % 2, Nat.mod_lt _ (by norm_num)⟩)

private def colsSmall (r : Fin 6) : Set.powersetCard (Fin 3) 2 × Fin 2 :=
  (maskSubset (by decide) ([3, 5, 6].getD (r.val / 2) 0), ⟨r.val % 2, Nat.mod_lt _ (by norm_num)⟩)

/-- The `6 × 6` block of the Koszul flattening. -/
private def block : Matrix (Fin 6) (Fin 6) ℤ := fun r r' =>
  ∑ l : Fin 3, koszulSlices 1 l (rowsSmall r).1 (colsSmall r').1 *
    projection l (finProdFinEquiv ((colsSmall r').2, (rowsSmall r).2))

private def blockInverseTable : List (List ℤ) := [[0,0,-1,-1,1,0],[-1,0,1,0,0,-1],[0,0,1,0,0,-1],[0,1,0,-1,1,-1],[0,0,1,0,0,0],[0,0,0,0,1,0]]

private def blockInverse : Matrix (Fin 6) (Fin 6) ℤ :=
  Matrix.of fun i j => (blockInverseTable.getD i.val []).getD j.val 0

private theorem block_mul : block * blockInverse = 1 := by
  have h : ∀ w : Fin 6 × Fin 6, (block * blockInverse) w.1 w.2 = (1 : Matrix (Fin 6) (Fin 6) ℤ) w.1 w.2 := by
    decide +kernel
  funext i j
  exact h (i, j)

private def index (p : ℕ) : Fin 6 × Fin p ≃ Fin (6 * p) := finProdFinEquiv

private def rows (p : ℕ) (z : Fin (6 * p)) : Set.powersetCard (Fin 3) 1 × Fin (2 * p) :=
  ((rowsSmall ((index p).symm z).1).1, finProdFinEquiv ((rowsSmall ((index p).symm z).1).2,
    ((index p).symm z).2))

private def cols (p : ℕ) (z : Fin (6 * p)) : Set.powersetCard (Fin 3) 2 × Fin (2 * p) :=
  ((colsSmall ((index p).symm z).1).1, finProdFinEquiv ((colsSmall ((index p).symm z).1).2,
    ((index p).symm z).2))

private theorem mapFirst_matMul_apply (F : Type) [Field F] (p : ℕ) (Q : Matrix (Fin 3) (Fin (2 * 2)) F)
    (l : Fin 3) (j i : Fin 2) (c c' : Fin p) :
    Tensor.mapFirst Q (Tensor.matMul (R := F) 2 2 p) l (finProdFinEquiv (j, c))
      (finProdFinEquiv (i, c')) = Q l (finProdFinEquiv (i, j)) * if c = c' then 1 else 0 := by
  simp only [Tensor.mapFirst]
  rw [Finset.sum_eq_single (finProdFinEquiv (i, j))]
  · rw [Tensor.matMul_apply]
    by_cases h : c = c' <;> simp [h]
  · intro a _ ha
    obtain ⟨⟨a1, a2⟩, rfl⟩ := finProdFinEquiv.surjective a
    rw [Tensor.matMul_apply]
    have hn : ¬ (a1 = i ∧ a2 = j ∧ c = c') := fun h => ha (by rw [h.1, h.2.1])
    simp [hn]
  · simp

private theorem minor_eq (F : Type) [Field F] (p : ℕ) :
    ((NaturalFlattening.koszulDegreeFirst.{0} 1).toFun
        (Tensor.mapFirst (projection.map (Int.castRingHom F)) (Tensor.matMul (R := F) 2 2 p))).submatrix
        (rows p) (cols p) =
      Matrix.reindexAlgEquiv F F (index p) (block.map (Int.castRingHom F) ⊗ₖ (1 : Matrix (Fin p) (Fin p) F)) := by
  funext z z'
  obtain ⟨⟨r, c⟩, rfl⟩ := (index p).surjective z
  obtain ⟨⟨r', c'⟩, rfl⟩ := (index p).surjective z'
  simp only [Matrix.submatrix_apply, rows, cols, Equiv.symm_apply_apply, Matrix.coe_reindexAlgEquiv,
    Matrix.reindex_apply, Matrix.kroneckerMap_apply, Matrix.map_apply]
  change (∑ l : Fin 3, ((koszulSlices 1 l (rowsSmall r).1 (colsSmall r').1 : ℤ) : F) *
    Tensor.mapFirst (projection.map (Int.castRingHom F)) (Tensor.matMul (R := F) 2 2 p) l
      (finProdFinEquiv ((rowsSmall r).2, c)) (finProdFinEquiv ((colsSmall r').2, c'))) = _
  simp only [mapFirst_matMul_apply, block, Matrix.map_apply, Int.cast_sum, Int.cast_mul,
    Finset.sum_mul, mul_assoc, Int.coe_castRingHom, Matrix.one_apply]

private theorem certificate (F : Type) [Field F] (p : ℕ) :
    ((NaturalFlattening.koszulDegreeFirst.{0} 1).toFun
        (Tensor.mapFirst (projection.map (Int.castRingHom F)) (Tensor.matMul (R := F) 2 2 p))).submatrix
        (rows p) (cols p) *
      Matrix.reindexAlgEquiv F F (index p) (blockInverse.map (Int.castRingHom F) ⊗ₖ (1 : Matrix (Fin p) (Fin p) F)) = 1 := by
  rw [minor_eq, ← map_mul, ← Matrix.mul_kronecker_mul, one_mul, ← Matrix.map_mul, block_mul,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_kronecker_one, map_one]

/-- Over every field, the multiplication of a `2 × 2` matrix by a `2 × p` matrix has border rank at
least `3 p`. -/
theorem main (F : Type) [Field F] (p : ℕ) : 3 * p ≤ borderRank (Tensor.matMul (R := F) 2 2 p) := by
  have h := (NaturalFlattening.koszulDegreeFirst.{0} 1).le_borderRank_of_mul_eq_one
    (Tensor.mapFirst (projection.map (Int.castRingHom F)) (Tensor.matMul (R := F) 2 2 p))
    (rows p) (cols p) _ (certificate F p)
  have hmono := borderRank_le_iff.mpr
    ((borderRankLE_borderRank (Tensor.matMul (R := F) 2 2 p)).mapFirst (projection.map (Int.castRingHom F)))
  change 6 * p ≤ (3 - 1).choose 1 * _ at h
  have hc : (3 - 1).choose 1 = 2 := by decide
  rw [hc] at h
  omega

end MatrixAlgebras.R000155
