import OpenTanuki.Standard.Strassen

/-! Over every field, the tensor rank of `3 × 3` matrix multiplication is at most `23`. -/

namespace MatrixAlgebras.R003471

open OpenTanuki

open SparseDecomposition

private noncomputable def part0 : List (Term 9 9 9 ℤ) := [
  ⟨[(0, 1), (1, 1), (2, 1), (3, -1), (4, -1), (7, -1), (8, -1)], [(4, 1)], [(1, 1)]⟩,
  ⟨[(0, 1), (3, -1)], [(1, -1), (4, 1)], [(3, 1), (4, 1)]⟩,
  ⟨[(4, 1)], [(0, -1), (1, 1), (3, 1), (4, -1), (5, -1), (6, -1), (8, 1)], [(3, 1)]⟩,
  ⟨[(0, -1), (3, 1), (4, 1)], [(0, 1), (1, -1), (4, 1)], [(1, 1), (3, 1), (4, 1)]⟩,
  ⟨[(3, 1), (4, 1)], [(0, -1), (1, 1)], [(1, 1), (4, 1)]⟩,
  ⟨[(0, 1)], [(0, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (4, 1), (6, 1), (8, 1)]⟩,
  ⟨[(0, -1), (6, 1), (7, 1)], [(0, 1), (2, -1), (5, 1)], [(2, 1), (6, 1), (8, 1)]⟩,
  ⟨[(0, -1), (6, 1)], [(2, 1), (5, -1)], [(6, 1), (8, 1)]⟩,
  ⟨[(6, 1), (7, 1)], [(0, -1), (2, 1)], [(2, 1), (8, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (4, -1), (5, -1), (6, -1), (7, -1)], [(5, 1)], [(2, 1)]⟩,
  ⟨[(7, 1)], [(0, -1), (2, 1), (3, 1), (4, -1), (5, -1), (6, -1), (7, 1)], [(6, 1)]⟩,
  ⟨[(2, -1), (7, 1), (8, 1)], [(4, 1), (6, 1), (7, -1)], [(1, 1), (6, 1), (7, 1)]⟩,
  ⟨[(2, 1), (8, -1)], [(4, 1), (7, -1)], [(6, 1), (7, 1)]⟩,
  ⟨[(2, 1)], [(6, 1)], [(0, 1), (1, 1), (2, 1), (3, 1), (5, 1), (6, 1), (7, 1)]⟩,
  ⟨[(7, 1), (8, 1)], [(6, -1), (7, 1)], [(1, 1), (7, 1)]⟩,
  ⟨[(2, -1), (4, 1), (5, 1)], [(5, 1), (6, 1), (8, -1)], [(2, 1), (3, 1), (5, 1)]⟩,
  ⟨[(2, 1), (5, -1)], [(5, 1), (8, -1)], [(3, 1), (5, 1)]⟩,
  ⟨[(4, 1), (5, 1)], [(6, -1), (8, 1)], [(2, 1), (5, 1)]⟩,
  ⟨[(1, 1)], [(3, 1)], [(0, 1)]⟩,
  ⟨[(5, 1)], [(7, 1)], [(4, 1)]⟩,
  ⟨[(3, 1)], [(2, 1)], [(5, 1)]⟩,
  ⟨[(6, 1)], [(1, 1)], [(7, 1)]⟩,
  ⟨[(8, 1)], [(8, 1)], [(8, 1)]⟩
]

private noncomputable def terms : List (Term 9 9 9 ℤ) := part0
private noncomputable def target := Tensor.matMulSparse (R := ℤ) 3 3 3

private theorem slice0 : checkSlice terms 0 (target 0) = true := by
  decide +kernel
private theorem slice1 : checkSlice terms 1 (target 1) = true := by
  decide +kernel
private theorem slice2 : checkSlice terms 2 (target 2) = true := by
  decide +kernel
private theorem slice3 : checkSlice terms 3 (target 3) = true := by
  decide +kernel
private theorem slice4 : checkSlice terms 4 (target 4) = true := by
  decide +kernel
private theorem slice5 : checkSlice terms 5 (target 5) = true := by
  decide +kernel
private theorem slice6 : checkSlice terms 6 (target 6) = true := by
  decide +kernel
private theorem slice7 : checkSlice terms 7 (target 7) = true := by
  decide +kernel
private theorem slice8 : checkSlice terms 8 (target 8) = true := by
  decide +kernel

private theorem checked (i : Fin 9) : checkSlice terms i (target i) = true := by
  fin_cases i
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3
  · exact slice4
  · exact slice5
  · exact slice6
  · exact slice7
  · exact slice8

/-- Laderman's integer decomposition of `⟨3, 3, 3⟩` with `23` terms. -/
noncomputable def decomposition : Decomposition (Tensor.matMul (R := ℤ) 3 3 3) 23 := by
  have count : terms.length = 23 := by decide +kernel
  simpa only [target, Tensor.toTensor_matMulSparse, count] using
    ofCheckedSlices terms target checked

/-- Over every field, the tensor rank of `3 × 3` matrix multiplication is at most `23`. -/
theorem main (F : Type*) [Field F] :
    tensorRank (Tensor.matMul (R := F) 3 3 3) ≤ 23 := by
  simpa only [Tensor.matMul_map] using tensorRank_le (decomposition.map (Int.castRingHom F))

end MatrixAlgebras.R003471
