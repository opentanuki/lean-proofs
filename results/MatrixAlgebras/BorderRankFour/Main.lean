import OpenTanuki.Border.KoszulDegree
import OpenTanuki.Border.Transform
import OpenTanuki.Standard.MatrixMultiplication
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! The multiplication of two `4 × 4` matrices has border rank at least 27 over every field.
A degree-two Koszul flattening of a five-dimensional restriction of the first mode has a
`160 × 160` minor with an integral inverse, which certifies the bound in every characteristic. -/

namespace MatrixAlgebras.BorderRankFour

open OpenTanuki Matrix
open scoped Kronecker

private def shift : Fin 5 → Fin 4 := ![0, 0, 1, 2, 3]

private def weights : Fin 5 → Fin 4 → ℤ :=
  ![![1, 1, 1, 0], ![1, 0, -1, 1], ![0, -1, 1, -1], ![-1, 1, 1, 1], ![-1, 0, -1, -1]]

private def slice (i : Fin 5) (a b : Fin 4) : ℤ :=
  if b = a + shift i then weights i a else 0

private def projected : Tensor 5 16 16 ℤ := fun i j o =>
  let bc : Fin 4 × Fin 4 := finProdFinEquiv.symm j
  let ac : Fin 4 × Fin 4 := finProdFinEquiv.symm o
  if bc.2 = ac.2 then slice i ac.1 bc.1 else 0

private def projection (F : Type) [Field F] : Matrix (Fin 5) (Fin 16) F :=
  let e : Fin 4 × Fin 4 ≃ Fin 16 := finProdFinEquiv
  fun i x => (slice i (e.symm x).1 (e.symm x).2 : F)

private theorem projected_eq_mapFirst (F : Type) [Field F] :
    (fun i j o => (projected i j o : F)) = (Tensor.matMul 4 4 4).mapFirst (projection F) := by
  funext i j o
  let e : Fin 4 × Fin 4 ≃ Fin 16 := finProdFinEquiv
  obtain ⟨⟨b, c⟩, rfl⟩ := e.surjective j
  obtain ⟨⟨a, c'⟩, rfl⟩ := e.surjective o
  dsimp only [e]
  refine Eq.trans ?_ (Tensor.matMul_mapFirst_apply (m := 4) (n := 4) (p := 4) (projection F) i a b c c').symm
  by_cases hc : c = c' <;> simp [projected, projection, hc]

private def pair (i : Fin 10) : Set.powersetCard (Fin 5) 2 :=
  ⟨![{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}] i,
    by rw [Set.powersetCard.mem_iff]; fin_cases i <;> decide⟩

private def triple (i : Fin 10) : Set.powersetCard (Fin 5) 3 :=
  ⟨![{0, 1, 2}, {0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 4},
      {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {2, 3, 4}] i,
    by rw [Set.powersetCard.mem_iff]; fin_cases i <;> decide⟩

private def rowCoord (x : Fin 10 × Fin 4) : Fin 4 :=
  x.2 - ∑ i ∈ (pair x.1).val, shift i

private def colCoord (y : Fin 10 × Fin 4) : Fin 4 :=
  y.2 - ∑ i ∈ (triple y.1).val, shift i

private def base : Matrix (Fin 10 × Fin 4) (Fin 10 × Fin 4) ℤ := fun x y =>
  ∑ i : Fin 5, koszulSlices 2 i (pair x.1) (triple y.1) * slice i (colCoord y) (rowCoord x)

private def block (g : Fin 4) : Matrix (Fin 10) (Fin 10) ℤ :=
  fun x y => base (x, g) (y, g)

private def blockInverse (g : Fin 4) : Matrix (Fin 10) (Fin 10) ℤ :=
  Matrix.of (![![
    ![0, -1, -1, 1, -1, 1, 0, 2, -1, 1],
    ![1, -1, -1, 1, -1, 1, 0, 2, -1, 1],
    ![1, -1, -2, 2, -1, 1, 1, 3, -1, 2],
    ![-1, 1, 2, -2, 1, -1, 0, -2, 1, -1],
    ![-1, 1, 3, -3, 2, -2, 0, -4, 2, -2],
    ![0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, -1, 1, 0, 1, 0, 1, 0, 1],
    ![0, 0, -1, 1, -1, 1, 0, 1, 0, 1],
    ![1, -1, -2, 2, -1, 1, 0, 3, -1, 2],
    ![-1, 1, 2, -2, 1, -1, 0, -3, 1, -1]],
  ![
    ![1, 0, 1, 1, 1, 0, 0, 1, -1, 0],
    ![-2, -2, -3, -2, -2, -1, 0, -1, 2, -1],
    ![-3, -2, -3, -2, -2, -1, 0, -1, 2, -1],
    ![1, 1, 1, 1, 1, 0, 0, 1, -1, 0],
    ![2, 1, 2, 2, 1, 0, 0, 1, -1, 0],
    ![1, 1, 1, 1, 1, 1, 0, 0, -1, 1],
    ![-1, 0, -1, -1, 0, 0, 0, -1, 1, 0],
    ![2, 2, 2, 1, 2, 2, 1, 0, -1, 1],
    ![1, 0, 1, 1, 0, -1, 0, 1, -1, 0],
    ![2, 1, 2, 2, 1, 0, 0, 1, -2, 0]],
  ![
    ![-1, -1, 1, 1, 0, 0, 0, 0, 0, 1],
    ![-1, 0, 0, 1, -1, 0, 0, 1, 1, 1],
    ![1, 1, -1, -2, 1, 0, 0, -1, -1, -2],
    ![-1, 0, 1, 1, -1, 0, 0, 1, 1, 1],
    ![-1, -1, 1, 1, -1, 0, 0, 1, 1, 1],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![1, 0, 0, -1, 1, 1, 0, -1, -1, -1],
    ![0, -1, 1, 0, 0, 1, 0, -1, -1, 0],
    ![0, 1, -1, 0, 0, -1, -1, 1, 1, 0],
    ![1, 0, 0, -1, 1, 1, 0, -2, -1, -1]],
  ![
    ![-1, 1, -2, 1, 1, 1, 0, 1, 1, -1],
    ![-2, 1, -3, 1, 1, 3, -1, 1, 2, -2],
    ![-4, 2, -5, 2, 2, 4, -1, 2, 3, -3],
    ![3, -2, 4, -2, -1, -3, 1, -1, -2, 2],
    ![-4, 2, -6, 3, 2, 4, -1, 2, 3, -3],
    ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0],
    ![-3, 2, -4, 2, 1, 3, -1, 2, 2, -2],
    ![2, -1, 2, -1, -1, -2, 1, -1, -1, 1],
    ![-2, 1, -3, 1, 1, 2, -1, 1, 2, -2],
    ![2, -1, 2, -1, -1, -2, 1, -1, -2, 1]]] g)

private theorem block_mul (g : Fin 4) : block g * blockInverse g = 1 := by
  have h : ∀ w : Fin 4 × Fin 10 × Fin 10,
      (block w.1 * blockInverse w.1) w.2.1 w.2.2 = (1 : Matrix (Fin 10) (Fin 10) ℤ) w.2.1 w.2.2 := by
    decide +kernel
  exact funext fun i => funext fun j => h (g, i, j)

private theorem base_eq : base = Matrix.blockDiagonal block := by
  funext x y
  by_cases hg : x.2 = y.2
  · obtain ⟨u, g⟩ := x
    obtain ⟨v, g'⟩ := y
    change g = g' at hg
    subst g'
    exact (Matrix.blockDiagonal_apply_eq block u v g).symm
  obtain ⟨u, g⟩ := x
  obtain ⟨v, g'⟩ := y
  rw [Matrix.blockDiagonal_apply_ne _ _ _ hg]
  unfold base
  apply Finset.sum_eq_zero
  intro i _
  by_cases hs : i ∉ (pair u).val ∧ insert i (pair u).val = (triple v).val
  · have hsum : (∑ j ∈ (triple v).val, shift j) = shift i + ∑ j ∈ (pair u).val, shift j := by
      rw [← hs.2, Finset.sum_insert hs.1]
    have he : rowCoord (u, g) ≠ colCoord (v, g') + shift i := by
      intro h
      apply hg
      calc
        g = rowCoord (u, g) + ∑ j ∈ (pair u).val, shift j := (sub_add_cancel _ _).symm
        _ = colCoord (v, g') + (shift i + ∑ j ∈ (pair u).val, shift j) := by rw [h, add_assoc]
        _ = g' := by rw [← hsum]; exact sub_add_cancel _ _
    simp [slice, he]
  · simp [koszulSlices, hs]

private def index : ((Fin 10 × Fin 4) × Fin 4) ≃ Fin 160 :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

private def rows (x : Fin 160) : Set.powersetCard (Fin 5) 2 × Fin 16 :=
  let (ib, c) := index.symm x
  (pair ib.1, finProdFinEquiv (rowCoord ib, c))

private def cols (y : Fin 160) : Set.powersetCard (Fin 5) 3 × Fin 16 :=
  let (pa, c) := index.symm y
  (triple pa.1, finProdFinEquiv (colCoord pa, c))

private def expand (A : Matrix (Fin 10 × Fin 4) (Fin 10 × Fin 4) ℤ) : Matrix (Fin 160) (Fin 160) ℤ :=
  Matrix.reindexAlgEquiv ℤ ℤ index (A ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℤ))

private theorem minor_eq :
    ((NaturalFlattening.koszulDegreeFirst.{0} 2).intMatrix projected).submatrix rows cols =
      expand base := by
  rw [NaturalFlattening.intMatrix_eq]
  funext x y
  obtain ⟨⟨ib, c⟩, rfl⟩ := index.surjective x
  obtain ⟨⟨pa, c'⟩, rfl⟩ := index.surjective y
  simp only [Matrix.submatrix_apply, rows, cols, expand, Matrix.coe_reindexAlgEquiv,
    Matrix.reindex_apply, Equiv.symm_apply_apply]
  change (∑ i : Fin 5, koszulSlices 2 i (pair ib.1) (triple pa.1) *
    projected i (finProdFinEquiv (rowCoord ib, c)) (finProdFinEquiv (colCoord pa, c'))) =
    base ib pa * (1 : Matrix (Fin 4) (Fin 4) ℤ) c c'
  by_cases h : c = c' <;> simp [projected, base, Matrix.one_apply, h]

private theorem certificate :
    ((NaturalFlattening.koszulDegreeFirst.{0} 2).intMatrix projected).submatrix rows cols *
      expand (Matrix.blockDiagonal blockInverse) = (1 : ℤ) • 1 := by
  rw [minor_eq, base_eq]
  unfold expand
  rw [← map_mul, ← Matrix.mul_kronecker_mul, one_mul, ← Matrix.blockDiagonal_mul]
  have h : (fun g => block g * blockInverse g) = 1 := funext block_mul
  rw [h, Matrix.blockDiagonal_one, Matrix.one_kronecker_one, map_one, one_smul]

/-- Over every field, the matrix multiplication tensor `⟨4, 4, 4⟩` has border rank at least 27. -/
theorem main (F : Type) [Field F] :
    27 ≤ borderRank (Tensor.matMul (R := F) 4 4 4) := by
  have hbound := (NaturalFlattening.koszulDegreeFirst.{0} 2).le_borderRank_of_int_mul_eq_smul_one
    projected rows cols (expand (Matrix.blockDiagonal blockInverse)) certificate (F := F) (by simp)
  rw [projected_eq_mapFirst F] at hbound
  have hrestrict : borderRank ((Tensor.matMul 4 4 4).mapFirst (projection F)) ≤
      borderRank (Tensor.matMul (R := F) 4 4 4) :=
    borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapFirst (projection F))
  change 160 ≤ 6 * _ at hbound
  omega

end MatrixAlgebras.BorderRankFour
