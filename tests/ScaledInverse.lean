import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform
import OpenTanuki.Standard.MatrixMultiplication
import Mathlib.Algebra.Field.ZMod
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! A `48 × 48` Koszul submatrix certifies a lower bound of 24 on the border rank of
four-by-four matrix multiplication over every field of characteristic other than two. -/

namespace OpenTanuki.Tests

open Matrix
open scoped Kronecker

private def slice (i : Fin 3) (a b : Fin 4) : ℤ :=
  if i = 0 then if a = b then 1 else 0
  else if i = 1 then if a = b then (if a.val % 2 = 0 then 1 else -1) else 0
  else if b = a + 1 then 1 else 0

private def projected : Tensor 3 16 16 ℤ := fun i j o =>
  let bc : Fin 4 × Fin 4 := finProdFinEquiv.symm j
  let ac : Fin 4 × Fin 4 := finProdFinEquiv.symm o
  if bc.2 = ac.2 then slice i ac.1 bc.1 else 0

private def projection (F : Type) [Field F] : Matrix (Fin 3) (Fin 16) F := fun i x =>
  let ab : Fin 4 × Fin 4 := finProdFinEquiv.symm x
  (slice i ab.1 ab.2 : F)

private theorem projected_eq_mapFirst (F : Type) [Field F] :
    (fun i j o => (projected i j o : F)) = (Tensor.matMul 4 4 4).mapFirst (projection F) := by
  funext i j o
  let e : Fin 4 × Fin 4 ≃ Fin 16 := finProdFinEquiv
  obtain ⟨⟨b, c⟩, rfl⟩ := e.surjective j
  obtain ⟨⟨a, c'⟩, rfl⟩ := e.surjective o
  rw [Tensor.mapFirst, ← Equiv.sum_comp e, Fintype.sum_prod_type]
  by_cases hc : c = c'
  · subst c'
    simp [e, projected, projection, Tensor.matMul, mul_ite, ite_and]
  · simp [e, projected, projection, Tensor.matMul, hc]

private def pair (i : Fin 3) : Fin 3 × Fin 3 :=
  if i = 0 then (0, 1) else if i = 1 then (0, 2) else (1, 2)

private theorem pair_lt (i : Fin 3) : (pair i).1 < (pair i).2 := by
  fin_cases i <;> decide

private def block : Matrix (Fin 12) (Fin 12) ℤ := fun x y =>
  let ib : Fin 3 × Fin 4 := finProdFinEquiv.symm x
  let pa : Fin 3 × Fin 4 := finProdFinEquiv.symm y
  let uv := pair pa.1
  (if ib.1 = uv.1 then slice uv.2 pa.2 ib.2 else 0) -
    (if ib.1 = uv.2 then slice uv.1 pa.2 ib.2 else 0)

private def blockInverse : Matrix (Fin 12) (Fin 12) ℤ :=
  of ![![1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 1],
    ![0, -1, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, -1, 0, 0, 1, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, -1, 0, 0, -1, 0],
    ![0, 1, 0, 0, 0, -1, 0, 0, -1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 1, 0, 0, -1, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, -1, 0, 0, -1, 0],
    ![1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -1],
    ![0, -1, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 0],
    ![0, 0, 0, -1, 0, 0, 0, 1, 0, 0, -1, 0],
    ![1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1]]

private theorem block_mul : block * blockInverse = (2 : ℤ) • 1 := by
  have h : ∀ i j : Fin 12, (block * blockInverse) i j = ((2 : ℤ) • (1 : Matrix (Fin 12) (Fin 12) ℤ)) i j := by
    decide +kernel
  exact funext fun i => funext (h i)

private def index : Fin 12 × Fin 4 ≃ Fin 48 := finProdFinEquiv

private def rows (x : Fin 48) : Fin 3 × Fin 16 :=
  let (ib, c) := index.symm x
  let (i, b) := (finProdFinEquiv.symm ib : Fin 3 × Fin 4)
  (i, finProdFinEquiv (b, c))

private def cols (y : Fin 48) : (Fin 3 × Fin 3) × Fin 16 :=
  let (pa, c) := index.symm y
  let (p, a) := (finProdFinEquiv.symm pa : Fin 3 × Fin 4)
  (pair p, finProdFinEquiv (a, c))

private def expand (A : Matrix (Fin 12) (Fin 12) ℤ) : Matrix (Fin 48) (Fin 48) ℤ :=
  reindexAlgEquiv ℤ ℤ index (A ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℤ))

private theorem minor_eq : (NaturalFlattening.koszulFirst.{0}.intMatrix projected).submatrix rows cols = expand block := by
  rw [NaturalFlattening.intMatrix_eq]
  funext x y
  obtain ⟨⟨ib, c⟩, rfl⟩ := index.surjective x
  obtain ⟨⟨pa, c'⟩, rfl⟩ := index.surjective y
  let e : Fin 3 × Fin 4 ≃ Fin 12 := finProdFinEquiv
  obtain ⟨⟨i, b⟩, rfl⟩ := e.surjective ib
  obtain ⟨⟨p, a⟩, rfl⟩ := e.surjective pa
  change (projected.koszulFirst (rows _) (cols _)) = expand block _ _
  by_cases h : c = c'
  · simp [rows, cols, expand, block, Tensor.koszulFirst, projected, pair_lt, h, e]
  · simp [rows, cols, expand, block, Tensor.koszulFirst, projected, h, e]

private theorem certificate : (NaturalFlattening.koszulFirst.{0}.intMatrix projected).submatrix rows cols *
    expand blockInverse = (2 : ℤ) • 1 := by
  rw [minor_eq]
  unfold expand
  rw [← map_mul, ← Matrix.mul_kronecker_mul, one_mul, block_mul, Matrix.smul_kronecker,
    Matrix.one_kronecker_one, map_smul, map_one]

/-- The same integral Koszul certificate bounds the border rank in every characteristic other than two. -/
theorem twenty_four_le_borderRank_matMul_four (F : Type) [Field F] (h : (2 : F) ≠ 0) :
    24 ≤ borderRank (Tensor.matMul (R := F) 4 4 4) := by
  have hbound := NaturalFlattening.koszulFirst.le_borderRank_of_int_mul_eq_smul_one
    projected rows cols (expand blockInverse) certificate (F := F) (by exact_mod_cast h)
  rw [projected_eq_mapFirst F] at hbound
  have hrestrict : borderRank ((Tensor.matMul 4 4 4).mapFirst (projection F)) ≤
      borderRank (Tensor.matMul (R := F) 4 4 4) :=
    borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapFirst (projection F))
  omega

example : 24 ≤ borderRank (Tensor.matMul (R := ℚ) 4 4 4) :=
  twenty_four_le_borderRank_matMul_four ℚ (by norm_num)

example : 24 ≤ borderRank (Tensor.matMul (R := ℝ) 4 4 4) :=
  twenty_four_le_borderRank_matMul_four ℝ (by norm_num)

example : 24 ≤ borderRank (Tensor.matMul (R := ℂ) 4 4 4) :=
  twenty_four_le_borderRank_matMul_four ℂ (by norm_num)

example : 24 ≤ borderRank (Tensor.matMul (R := ZMod 3) 4 4 4) :=
  twenty_four_le_borderRank_matMul_four (ZMod 3) (by decide)

example : 24 ≤ tensorRank (Tensor.matMul (R := ZMod 5) 4 4 4) := by
  have h : (2 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  exact (twenty_four_le_borderRank_matMul_four (ZMod 5) h).trans (borderRank_le_tensorRank _)

#print axioms twenty_four_le_borderRank_matMul_four

end OpenTanuki.Tests
