import OpenTanuki.Standard.TwoByTwo

/-! Integer decompositions of the matrix multiplication tensors `⟨2, 3, p⟩` for `p = 3, 4, 5`,
of `⟨2, 4, p⟩` for `p = 3, 4`, and of `⟨3, 4, p⟩` for `p = 4, 5, 6`, with the numbers of terms
of the Hopcroft–Kerr algorithms. Joining them along the columns of the right factor bounds the
rank of `⟨2, 3, p⟩` by `5p` for `p ≥ 3` and the rank of `⟨2, 4, 4q + 3r⟩` by `26q + 20r`, over
every commutative ring. -/

namespace OpenTanuki

namespace HopcroftKerrSchemes

open SparseDecomposition

private noncomputable def twoThreeThree_part0 : List (Term 6 9 6 ℤ) := [
  ⟨[(0, 1), (3, 1)], [(0, 1), (1, 1), (6, 1)], [(3, 1)]⟩,
  ⟨[(0, 1)], [(0, 1), (2, 1), (3, -1)], [(0, 1), (3, -1)]⟩,
  ⟨[(4, 1)], [(1, 1), (4, -1), (5, -1)], [(1, 1), (4, -1)]⟩,
  ⟨[(1, 1), (4, 1)], [(3, 1), (4, 1), (7, 1)], [(1, 1)]⟩,
  ⟨[(5, 1)], [(2, 1), (7, 1), (8, 1)], [(5, 1)]⟩,
  ⟨[(2, 1)], [(5, 1), (6, 1), (8, 1)], [(2, 1)]⟩,
  ⟨[(0, 1), (4, -1)], [(1, -1), (3, -1)], [(1, -1), (3, 1)]⟩,
  ⟨[(3, 1), (4, 1)], [(1, -1)], [(3, 1), (4, -1)]⟩,
  ⟨[(0, 1), (1, 1)], [(3, 1)], [(0, 1), (1, -1)]⟩,
  ⟨[(1, 1), (2, -1), (4, 1), (5, -1)], [(7, -1)], [(4, 1), (5, -1)]⟩,
  ⟨[(1, 1), (2, -1)], [(5, -1)], [(1, 1), (2, -1), (4, -1), (5, 1)]⟩,
  ⟨[(1, 1), (2, -1), (4, 1)], [(5, 1), (7, -1)], [(1, 1), (4, -1), (5, 1)]⟩,
  ⟨[(3, -1), (5, 1)], [(2, 1)], [(0, -1), (2, 1), (3, 1), (5, -1)]⟩,
  ⟨[(0, -1), (2, 1), (3, -1), (5, 1)], [(6, -1)], [(0, -1), (2, 1)]⟩,
  ⟨[(0, -1), (3, -1), (5, 1)], [(2, -1), (6, 1)], [(0, -1), (2, 1), (3, 1)]⟩
]

private noncomputable def twoThreeThree_terms : List (Term 6 9 6 ℤ) := twoThreeThree_part0
private noncomputable def twoThreeThree_target := Tensor.matMulSparse (R := ℤ) 2 3 3

private theorem twoThreeThree_slice0 : checkSlice twoThreeThree_terms 0 (twoThreeThree_target 0) = true := by
  decide +kernel
private theorem twoThreeThree_slice1 : checkSlice twoThreeThree_terms 1 (twoThreeThree_target 1) = true := by
  decide +kernel
private theorem twoThreeThree_slice2 : checkSlice twoThreeThree_terms 2 (twoThreeThree_target 2) = true := by
  decide +kernel
private theorem twoThreeThree_slice3 : checkSlice twoThreeThree_terms 3 (twoThreeThree_target 3) = true := by
  decide +kernel
private theorem twoThreeThree_slice4 : checkSlice twoThreeThree_terms 4 (twoThreeThree_target 4) = true := by
  decide +kernel
private theorem twoThreeThree_slice5 : checkSlice twoThreeThree_terms 5 (twoThreeThree_target 5) = true := by
  decide +kernel

private theorem twoThreeThree_checked (i : Fin 6) : checkSlice twoThreeThree_terms i (twoThreeThree_target i) = true := by
  fin_cases i
  · exact twoThreeThree_slice0
  · exact twoThreeThree_slice1
  · exact twoThreeThree_slice2
  · exact twoThreeThree_slice3
  · exact twoThreeThree_slice4
  · exact twoThreeThree_slice5

/-- An integer decomposition of `⟨2, 3, 3⟩` with `15` terms. -/
noncomputable def twoThreeThree : Decomposition (Tensor.matMul (R := ℤ) 2 3 3) 15 := by
  have count : twoThreeThree_terms.length = 15 := by decide +kernel
  simpa only [twoThreeThree_target, Tensor.toTensor_matMulSparse, count] using
    ofCheckedSlices twoThreeThree_terms twoThreeThree_target twoThreeThree_checked

private noncomputable def twoThreeFour_part0 : List (Term 6 12 8 ℤ) := [
  ⟨[(3, 1)], [(0, 1), (4, 1), (8, -1)], [(0, 1), (4, 1)]⟩,
  ⟨[(0, 1), (3, -1)], [(0, 1), (1, -1), (3, 1), (7, -1), (8, -1)], [(0, 1)]⟩,
  ⟨[(1, 1)], [(1, 1), (5, 1), (9, 1)], [(1, 1), (5, 1)]⟩,
  ⟨[(1, 1), (4, -1)], [(2, 1), (4, 1), (5, -1), (6, -1), (8, -1)], [(5, 1)]⟩,
  ⟨[(5, 1)], [(2, -1), (6, 1), (10, 1)], [(2, 1), (6, 1)]⟩,
  ⟨[(2, 1), (5, -1)], [(2, -1), (7, 1), (9, 1), (10, 1), (11, -1)], [(2, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1)], [(3, 1), (7, -1), (11, 1)], [(3, 1), (7, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (3, -1), (4, -1), (5, -1)], [(2, 1), (7, -1), (8, -1)], [(7, 1)]⟩,
  ⟨[(1, -1), (3, 1)], [(1, -1), (4, -1), (8, 1)], [(0, 1), (5, -1)]⟩,
  ⟨[(3, 1), (4, -1)], [(4, -1), (8, 1)], [(4, 1), (5, 1)]⟩,
  ⟨[(0, 1), (1, -1)], [(1, 1)], [(0, 1), (1, 1)]⟩,
  ⟨[(4, 1), (5, -1)], [(2, 1), (6, -1)], [(5, 1), (6, -1)]⟩,
  ⟨[(1, 1), (2, -1)], [(9, -1)], [(1, 1), (2, -1)]⟩,
  ⟨[(1, 1), (5, -1)], [(2, -1), (6, 1), (9, -1)], [(2, 1), (5, 1)]⟩,
  ⟨[(0, -1), (1, -1), (2, -1), (5, 1)], [(2, -1), (7, 1), (11, -1)], [(2, 1), (7, -1)]⟩,
  ⟨[(3, -1), (4, -1)], [(2, -1)], [(6, 1), (7, 1)]⟩,
  ⟨[(0, -1), (1, -1)], [(7, -1), (11, 1)], [(2, 1), (3, 1)]⟩,
  ⟨[(4, 1), (5, 1)], [(8, -1)], [(4, -1), (7, 1)]⟩,
  ⟨[(1, 1), (2, 1)], [(3, -1), (7, 1)], [(0, -1), (3, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, 1), (3, -1)], [(3, -1), (7, 1), (8, 1)], [(0, 1), (7, 1)]⟩
]

private noncomputable def twoThreeFour_terms : List (Term 6 12 8 ℤ) := twoThreeFour_part0
private noncomputable def twoThreeFour_target := Tensor.matMulSparse (R := ℤ) 2 3 4

private theorem twoThreeFour_slice0 : checkSlice twoThreeFour_terms 0 (twoThreeFour_target 0) = true := by
  decide +kernel
private theorem twoThreeFour_slice1 : checkSlice twoThreeFour_terms 1 (twoThreeFour_target 1) = true := by
  decide +kernel
private theorem twoThreeFour_slice2 : checkSlice twoThreeFour_terms 2 (twoThreeFour_target 2) = true := by
  decide +kernel
private theorem twoThreeFour_slice3 : checkSlice twoThreeFour_terms 3 (twoThreeFour_target 3) = true := by
  decide +kernel
private theorem twoThreeFour_slice4 : checkSlice twoThreeFour_terms 4 (twoThreeFour_target 4) = true := by
  decide +kernel
private theorem twoThreeFour_slice5 : checkSlice twoThreeFour_terms 5 (twoThreeFour_target 5) = true := by
  decide +kernel

private theorem twoThreeFour_checked (i : Fin 6) : checkSlice twoThreeFour_terms i (twoThreeFour_target i) = true := by
  fin_cases i
  · exact twoThreeFour_slice0
  · exact twoThreeFour_slice1
  · exact twoThreeFour_slice2
  · exact twoThreeFour_slice3
  · exact twoThreeFour_slice4
  · exact twoThreeFour_slice5

/-- An integer decomposition of `⟨2, 3, 4⟩` with `20` terms. -/
noncomputable def twoThreeFour : Decomposition (Tensor.matMul (R := ℤ) 2 3 4) 20 := by
  have count : twoThreeFour_terms.length = 20 := by decide +kernel
  simpa only [twoThreeFour_target, Tensor.toTensor_matMulSparse, count] using
    ofCheckedSlices twoThreeFour_terms twoThreeFour_target twoThreeFour_checked

private noncomputable def twoThreeFive_part0 : List (Term 6 15 10 ℤ) := [
  ⟨[(3, 1)], [(0, 1), (4, 1), (5, 1), (9, -1), (10, -1), (14, 1)], [(0, 1), (5, 1)]⟩,
  ⟨[(0, 1), (3, -1)], [(0, 1), (1, -1), (10, 1)], [(0, 1)]⟩,
  ⟨[(1, 1), (4, -1)], [(2, 1), (5, 1), (6, -1), (7, -1), (10, -1)], [(6, 1)]⟩,
  ⟨[(1, 1)], [(1, 1), (6, 1), (11, 1)], [(1, 1), (6, 1)]⟩,
  ⟨[(5, 1)], [(7, 1), (12, 1)], [(2, 1), (7, 1)]⟩,
  ⟨[(2, 1), (5, -1)], [(3, -1), (8, 1), (11, 1), (12, 1), (13, -1)], [(2, 1)]⟩,
  ⟨[(0, 1), (1, 1), (3, -1), (4, -1)], [(2, 1), (8, -1)], [(8, 1)]⟩,
  ⟨[(0, 1), (1, 1)], [(3, 2), (8, -1), (9, 1), (13, 1), (14, -1)], [(3, 1), (8, 1)]⟩,
  ⟨[(4, 1), (5, 1)], [(9, 1), (10, 1)], [(9, 1)]⟩,
  ⟨[(1, 1), (2, 1)], [(3, -1), (4, 1), (8, 1), (9, -1), (14, 2)], [(4, 1)]⟩,
  ⟨[(1, -1), (3, 1)], [(1, -1), (5, -1), (10, 1)], [(0, 1), (6, -1)]⟩,
  ⟨[(3, 1), (4, -1)], [(5, -1), (10, 1)], [(5, 1), (6, 1)]⟩,
  ⟨[(0, 1), (1, -1)], [(1, 1)], [(0, 1), (1, 1)]⟩,
  ⟨[(4, 1), (5, -1)], [(2, 1), (7, -1)], [(6, 1), (7, -1)]⟩,
  ⟨[(1, 1), (2, -1)], [(11, -1)], [(1, 1), (2, -1)]⟩,
  ⟨[(1, 1), (5, -1)], [(2, -1), (7, 1), (11, -1)], [(2, 1), (6, 1)]⟩,
  ⟨[(0, -1), (1, -1), (5, 1)], [(2, -1), (3, -1), (8, 1), (13, -1)], [(2, 1), (8, -1)]⟩,
  ⟨[(3, -1), (4, -1), (5, 1)], [(2, -1)], [(7, 1), (8, 1)]⟩,
  ⟨[(0, -1), (1, -1), (2, 1)], [(3, 1), (8, -1), (13, 1)], [(2, 1), (3, 1)]⟩,
  ⟨[(3, 1), (5, -1)], [(9, -1), (14, 1)], [(3, 1), (4, -1), (8, 1), (9, -1)]⟩,
  ⟨[(0, 1), (2, -1), (3, -1), (5, 1)], [(3, 1), (8, -1)], [(3, 1), (4, -1)]⟩,
  ⟨[(0, 1), (1, 1), (3, -1), (5, 1)], [(3, -1), (8, 1), (9, -1), (14, 1)], [(3, 1), (4, -1), (8, 1)]⟩,
  ⟨[(0, -1), (1, 1), (2, 1), (3, 1), (4, -1), (5, -1)], [(10, 1)], [(5, -1), (9, 1)]⟩,
  ⟨[(0, -1), (1, 1), (2, 1)], [(4, -1), (9, 1), (14, -1)], [(0, -1), (4, 1), (5, -1), (9, 1)]⟩,
  ⟨[(0, -1), (1, 1), (2, 1), (3, 1)], [(4, 1), (9, -1), (10, -1), (14, 1)], [(0, -1), (5, -1), (9, 1)]⟩
]

private noncomputable def twoThreeFive_terms : List (Term 6 15 10 ℤ) := twoThreeFive_part0
private noncomputable def twoThreeFive_target := Tensor.matMulSparse (R := ℤ) 2 3 5

private theorem twoThreeFive_slice0 : checkSlice twoThreeFive_terms 0 (twoThreeFive_target 0) = true := by
  decide +kernel
private theorem twoThreeFive_slice1 : checkSlice twoThreeFive_terms 1 (twoThreeFive_target 1) = true := by
  decide +kernel
private theorem twoThreeFive_slice2 : checkSlice twoThreeFive_terms 2 (twoThreeFive_target 2) = true := by
  decide +kernel
private theorem twoThreeFive_slice3 : checkSlice twoThreeFive_terms 3 (twoThreeFive_target 3) = true := by
  decide +kernel
private theorem twoThreeFive_slice4 : checkSlice twoThreeFive_terms 4 (twoThreeFive_target 4) = true := by
  decide +kernel
private theorem twoThreeFive_slice5 : checkSlice twoThreeFive_terms 5 (twoThreeFive_target 5) = true := by
  decide +kernel

private theorem twoThreeFive_checked (i : Fin 6) : checkSlice twoThreeFive_terms i (twoThreeFive_target i) = true := by
  fin_cases i
  · exact twoThreeFive_slice0
  · exact twoThreeFive_slice1
  · exact twoThreeFive_slice2
  · exact twoThreeFive_slice3
  · exact twoThreeFive_slice4
  · exact twoThreeFive_slice5

/-- An integer decomposition of `⟨2, 3, 5⟩` with `25` terms. -/
noncomputable def twoThreeFive : Decomposition (Tensor.matMul (R := ℤ) 2 3 5) 25 := by
  have count : twoThreeFive_terms.length = 25 := by decide +kernel
  simpa only [twoThreeFive_target, Tensor.toTensor_matMulSparse, count] using
    ofCheckedSlices twoThreeFive_terms twoThreeFive_target twoThreeFive_checked

private noncomputable def twoFourThree_part0 : List (Term 8 12 6 ℤ) := [
  ⟨[(0, 1), (4, 1)], [(0, 1), (1, 1), (2, -1)], [(3, 1)]⟩,
  ⟨[(0, 1)], [(0, 1), (2, -1), (3, -1), (9, 1), (10, -1)], [(0, 1), (3, -1)]⟩,
  ⟨[(1, 1), (5, 1)], [(3, 1), (4, 1), (5, 1)], [(1, 1)]⟩,
  ⟨[(5, 1)], [(1, 1), (2, -1), (4, -1), (6, 1), (7, -1)], [(1, 1), (4, -1)]⟩,
  ⟨[(2, 1), (6, 1)], [(6, -1), (7, 1), (8, 1)], [(5, 1)]⟩,
  ⟨[(2, 1)], [(5, 1), (6, -1), (8, 1), (10, 1), (11, -1)], [(2, 1), (5, -1)]⟩,
  ⟨[(3, 1), (7, 1)], [(9, 1), (10, -1), (11, 1)], [(0, 1), (1, 1), (2, 1)]⟩,
  ⟨[(7, 1)], [(2, -1), (6, 1), (10, -1)], [(0, 1), (1, 1), (2, 1), (3, -1), (4, -1), (5, -1)]⟩,
  ⟨[(0, 1), (5, -1)], [(1, -1), (2, 1), (3, -1)], [(1, -1), (3, 1)]⟩,
  ⟨[(4, 1), (5, 1)], [(1, -1), (2, 1)], [(3, 1), (4, -1)]⟩,
  ⟨[(0, 1), (1, 1)], [(3, 1)], [(0, 1), (1, -1)]⟩,
  ⟨[(5, 1), (6, -1)], [(6, 1), (7, -1)], [(4, 1), (5, -1)]⟩,
  ⟨[(1, 1), (2, -1)], [(5, -1)], [(1, 1), (2, -1)]⟩,
  ⟨[(2, 1), (5, 1)], [(5, -1), (6, -1), (7, 1)], [(1, 1), (5, -1)]⟩,
  ⟨[(2, 1), (7, -1)], [(6, -1), (10, 1), (11, -1)], [(0, -1), (1, -1), (2, -1), (5, 1)]⟩,
  ⟨[(6, 1), (7, 1)], [(6, -1)], [(3, -1), (4, -1)]⟩,
  ⟨[(2, 1), (3, 1)], [(10, -1), (11, 1)], [(0, -1), (1, -1)]⟩,
  ⟨[(4, -1), (7, 1)], [(2, -1)], [(4, 1), (5, 1)]⟩,
  ⟨[(0, -1), (3, 1)], [(9, -1), (10, 1)], [(1, 1), (2, 1)]⟩,
  ⟨[(0, 1), (7, 1)], [(2, 1), (9, -1), (10, 1)], [(0, 1), (1, 1), (2, 1), (3, -1)]⟩
]

private noncomputable def twoFourThree_terms : List (Term 8 12 6 ℤ) := twoFourThree_part0
private noncomputable def twoFourThree_target := Tensor.matMulSparse (R := ℤ) 2 4 3

private theorem twoFourThree_slice0 : checkSlice twoFourThree_terms 0 (twoFourThree_target 0) = true := by
  decide +kernel
private theorem twoFourThree_slice1 : checkSlice twoFourThree_terms 1 (twoFourThree_target 1) = true := by
  decide +kernel
private theorem twoFourThree_slice2 : checkSlice twoFourThree_terms 2 (twoFourThree_target 2) = true := by
  decide +kernel
private theorem twoFourThree_slice3 : checkSlice twoFourThree_terms 3 (twoFourThree_target 3) = true := by
  decide +kernel
private theorem twoFourThree_slice4 : checkSlice twoFourThree_terms 4 (twoFourThree_target 4) = true := by
  decide +kernel
private theorem twoFourThree_slice5 : checkSlice twoFourThree_terms 5 (twoFourThree_target 5) = true := by
  decide +kernel
private theorem twoFourThree_slice6 : checkSlice twoFourThree_terms 6 (twoFourThree_target 6) = true := by
  decide +kernel
private theorem twoFourThree_slice7 : checkSlice twoFourThree_terms 7 (twoFourThree_target 7) = true := by
  decide +kernel

private theorem twoFourThree_checked (i : Fin 8) : checkSlice twoFourThree_terms i (twoFourThree_target i) = true := by
  fin_cases i
  · exact twoFourThree_slice0
  · exact twoFourThree_slice1
  · exact twoFourThree_slice2
  · exact twoFourThree_slice3
  · exact twoFourThree_slice4
  · exact twoFourThree_slice5
  · exact twoFourThree_slice6
  · exact twoFourThree_slice7

/-- An integer decomposition of `⟨2, 4, 3⟩` with `20` terms. -/
noncomputable def twoFourThree : Decomposition (Tensor.matMul (R := ℤ) 2 4 3) 20 := by
  have count : twoFourThree_terms.length = 20 := by decide +kernel
  simpa only [twoFourThree_target, Tensor.toTensor_matMulSparse, count] using
    ofCheckedSlices twoFourThree_terms twoFourThree_target twoFourThree_checked

private noncomputable def twoFourFour_part0 : List (Term 8 16 8 ℤ) := [
  ⟨[(5, 1)], [(2, 1), (3, 1), (5, -1), (7, -1), (11, 1), (14, 1), (15, 1)], [(0, -1), (1, 1), (2, 1), (4, 1), (5, -1), (6, -1)]⟩,
  ⟨[(0, 1), (1, 1)], [(0, -1), (1, -1), (2, 1), (3, 1)], [(0, -1), (4, 1)]⟩,
  ⟨[(4, 1)], [(1, 1), (2, -1), (13, 1), (14, -1)], [(0, 1), (1, -1), (4, -1), (5, 1)]⟩,
  ⟨[(1, 1), (2, 1), (5, 1)], [(5, -1), (6, 1), (10, -1)], [(0, 1), (1, -1), (2, -1), (4, -1), (6, 1)]⟩,
  ⟨[(3, -1), (4, -1)], [(2, -1), (13, 1), (14, -1)], [(0, 1), (1, -1), (4, -1), (5, 1), (6, 1), (7, -1)]⟩,
  ⟨[(1, 1), (2, 1), (4, -1), (5, 1), (6, 1), (7, 1)], [(2, -1), (3, -1), (11, -1)], [(0, -1), (3, -1), (4, 1), (6, 1)]⟩,
  ⟨[(1, -1), (2, -1)], [(0, -1), (1, -1), (4, 1), (5, 1), (11, -1), (12, -1), (13, -1)], [(0, -1), (2, 1), (4, 1), (6, -1)]⟩,
  ⟨[(3, 1)], [(3, 1), (7, -1), (11, 1), (15, 1)], [(0, 1), (1, -1), (2, -1), (3, 1), (4, -1), (5, 1), (6, 1), (7, -1)]⟩,
  ⟨[(1, -1), (2, -1), (5, -1), (6, -1)], [(2, -1), (3, -1), (10, -1), (11, -1)], [(4, 1), (6, 1)]⟩,
  ⟨[(6, 1)], [(9, -1)], [(5, -1)]⟩,
  ⟨[(4, 1), (5, -1), (6, -1), (7, -1)], [(11, -1)], [(0, -1), (3, -1), (4, 1), (7, 1)]⟩,
  ⟨[(5, 1), (7, 1)], [(2, -1), (3, -1), (14, -1), (15, -1)], [(7, -1)]⟩,
  ⟨[(0, -1), (2, 1), (4, -1), (5, 1), (6, 1), (7, 1)], [(2, 1), (3, 1), (12, 1), (13, 1)], [(0, -1), (3, -1), (4, 1)]⟩,
  ⟨[(0, -1), (1, 1), (2, 1), (3, 1), (4, -1), (5, 1), (6, 1), (7, 1)], [(12, -1), (13, -1)], [(0, -1), (3, -1)]⟩,
  ⟨[(3, 1), (5, -1)], [(2, 1), (3, 1), (7, -1), (11, 1), (14, 1), (15, 1)], [(0, -1), (1, 1), (2, 1), (4, 1), (5, -1), (6, -1), (7, 1)]⟩,
  ⟨[(0, -1), (2, 1), (4, -1)], [(0, -1), (1, -1), (4, 1), (6, 1), (8, -1), (10, -1), (12, -1), (13, -1)], [(0, -1), (1, 1), (4, 1)]⟩,
  ⟨[(1, 1), (5, 1)], [(6, 1), (10, -1)], [(0, -1), (1, 1), (2, 1)]⟩,
  ⟨[(1, -1), (2, -1), (5, -1), (6, -1)], [(2, 1), (3, 1), (8, -1), (10, 1), (11, 1), (12, 1), (13, 1)], [(4, 1)]⟩,
  ⟨[(0, -1), (3, 1)], [(2, 1)], [(2, -1), (3, 1)]⟩,
  ⟨[(1, -1), (2, -1)], [(0, 1), (1, 1), (4, -1), (6, -1), (11, 1), (12, 1), (13, 1)], [(2, 1), (6, -1)]⟩,
  ⟨[(4, -1), (7, 1)], [(2, -1), (3, -1), (11, -1), (13, 1), (14, -1)], [(6, -1), (7, 1)]⟩,
  ⟨[(3, 1), (7, 1)], [(13, 1)], [(4, -1), (5, 1), (6, 1), (7, -1)]⟩,
  ⟨[(0, 1), (1, 1), (4, 1), (5, 1)], [(4, 1), (6, 1), (8, -1), (10, -1)], [(4, 1)]⟩,
  ⟨[(2, -1)], [(0, -1), (1, -1), (4, 1), (5, 1), (8, -1), (9, -1), (12, -1), (13, -1)], [(1, 1)]⟩,
  ⟨[(0, -1), (4, -1)], [(0, -1), (4, 1), (6, 1), (8, -1), (10, -1), (12, -1), (13, -1)], [(0, 1), (1, -1)]⟩,
  ⟨[(1, 1), (3, 1)], [(2, 1), (3, 1), (7, -1), (11, 1), (12, 1), (13, 1)], [(3, -1)]⟩
]

private noncomputable def twoFourFour_terms : List (Term 8 16 8 ℤ) := twoFourFour_part0
private noncomputable def twoFourFour_target := Tensor.matMulSparse (R := ℤ) 2 4 4

private theorem twoFourFour_slice0 : checkSlice twoFourFour_terms 0 (twoFourFour_target 0) = true := by
  decide +kernel
private theorem twoFourFour_slice1 : checkSlice twoFourFour_terms 1 (twoFourFour_target 1) = true := by
  decide +kernel
private theorem twoFourFour_slice2 : checkSlice twoFourFour_terms 2 (twoFourFour_target 2) = true := by
  decide +kernel
private theorem twoFourFour_slice3 : checkSlice twoFourFour_terms 3 (twoFourFour_target 3) = true := by
  decide +kernel
private theorem twoFourFour_slice4 : checkSlice twoFourFour_terms 4 (twoFourFour_target 4) = true := by
  decide +kernel
private theorem twoFourFour_slice5 : checkSlice twoFourFour_terms 5 (twoFourFour_target 5) = true := by
  decide +kernel
private theorem twoFourFour_slice6 : checkSlice twoFourFour_terms 6 (twoFourFour_target 6) = true := by
  decide +kernel
private theorem twoFourFour_slice7 : checkSlice twoFourFour_terms 7 (twoFourFour_target 7) = true := by
  decide +kernel

private theorem twoFourFour_checked (i : Fin 8) : checkSlice twoFourFour_terms i (twoFourFour_target i) = true := by
  fin_cases i
  · exact twoFourFour_slice0
  · exact twoFourFour_slice1
  · exact twoFourFour_slice2
  · exact twoFourFour_slice3
  · exact twoFourFour_slice4
  · exact twoFourFour_slice5
  · exact twoFourFour_slice6
  · exact twoFourFour_slice7

/-- An integer decomposition of `⟨2, 4, 4⟩` with `26` terms. -/
noncomputable def twoFourFour : Decomposition (Tensor.matMul (R := ℤ) 2 4 4) 26 := by
  have count : twoFourFour_terms.length = 26 := by decide +kernel
  simpa only [twoFourFour_target, Tensor.toTensor_matMulSparse, count] using
    ofCheckedSlices twoFourFour_terms twoFourFour_target twoFourFour_checked

private noncomputable def threeFourFour_part0 : List (Term 12 16 12 ℤ) := [
  ⟨[(1, 1)], [(0, 1), (4, 1)], [(0, 1), (4, 1), (8, -1)]⟩,
  ⟨[(0, 1), (1, -1)], [(0, 1)], [(0, 1), (1, -1), (3, 1), (7, -1), (8, -1)]⟩,
  ⟨[(4, 1)], [(1, 1), (5, 1)], [(1, 1), (5, 1), (9, 1)]⟩,
  ⟨[(4, 1), (5, -1)], [(5, 1)], [(2, 1), (4, 1), (5, -1), (6, -1), (8, -1)]⟩,
  ⟨[(9, 1)], [(2, 1), (6, 1)], [(2, -1), (6, 1), (10, 1)]⟩,
  ⟨[(8, 1), (9, -1)], [(2, 1)], [(2, -1), (7, 1), (9, 1), (10, 1), (11, -1)]⟩,
  ⟨[(0, 1), (4, 1), (8, 1)], [(3, 1), (7, 1)], [(3, 1), (7, -1), (11, 1)]⟩,
  ⟨[(0, 1), (1, -1), (4, 1), (5, -1), (8, 1), (9, -1)], [(7, 1)], [(2, 1), (7, -1), (8, -1)]⟩,
  ⟨[(1, 1), (4, -1)], [(0, 1), (5, -1)], [(1, -1), (4, -1), (8, 1)]⟩,
  ⟨[(1, 1), (5, -1)], [(4, 1), (5, 1)], [(4, -1), (8, 1)]⟩,
  ⟨[(0, 1), (4, -1)], [(0, 1), (1, 1)], [(1, 1)]⟩,
  ⟨[(5, 1), (9, -1)], [(5, 1), (6, -1)], [(2, 1), (6, -1)]⟩,
  ⟨[(4, 1), (8, -1)], [(1, 1), (2, -1)], [(9, -1)]⟩,
  ⟨[(4, 1), (9, -1)], [(2, 1), (5, 1)], [(2, -1), (6, 1), (9, -1)]⟩,
  ⟨[(0, -1), (4, -1), (8, -1), (9, 1)], [(2, 1), (7, -1)], [(2, -1), (7, 1), (11, -1)]⟩,
  ⟨[(1, -1), (5, -1)], [(6, 1), (7, 1)], [(2, -1)]⟩,
  ⟨[(0, -1), (4, -1)], [(2, 1), (3, 1)], [(7, -1), (11, 1)]⟩,
  ⟨[(5, 1), (9, 1)], [(4, -1), (7, 1)], [(8, -1)]⟩,
  ⟨[(4, 1), (8, 1)], [(0, -1), (3, 1)], [(3, -1), (7, 1)]⟩,
  ⟨[(0, 1), (1, -1), (4, 1), (8, 1)], [(0, 1), (7, 1)], [(3, -1), (7, 1), (8, 1)]⟩,
  ⟨[(3, 1)], [(8, 1), (12, 1)], [(0, 1), (4, 1), (8, -1)]⟩,
  ⟨[(2, 1), (3, -1)], [(8, 1)], [(0, 1), (1, -1), (3, 1), (7, -1), (8, -1)]⟩,
  ⟨[(6, 1)], [(9, 1), (13, 1)], [(1, 1), (5, 1), (9, 1)]⟩,
  ⟨[(6, 1), (7, -1)], [(13, 1)], [(2, 1), (4, 1), (5, -1), (6, -1), (8, -1)]⟩,
  ⟨[(11, 1)], [(10, 1), (14, 1)], [(2, -1), (6, 1), (10, 1)]⟩,
  ⟨[(10, 1), (11, -1)], [(10, 1)], [(2, -1), (7, 1), (9, 1), (10, 1), (11, -1)]⟩,
  ⟨[(2, 1), (6, 1), (10, 1)], [(11, 1), (15, 1)], [(3, 1), (7, -1), (11, 1)]⟩,
  ⟨[(2, 1), (3, -1), (6, 1), (7, -1), (10, 1), (11, -1)], [(15, 1)], [(2, 1), (7, -1), (8, -1)]⟩,
  ⟨[(3, 1), (6, -1)], [(8, 1), (13, -1)], [(1, -1), (4, -1), (8, 1)]⟩,
  ⟨[(3, 1), (7, -1)], [(12, 1), (13, 1)], [(4, -1), (8, 1)]⟩,
  ⟨[(2, 1), (6, -1)], [(8, 1), (9, 1)], [(1, 1)]⟩,
  ⟨[(7, 1), (11, -1)], [(13, 1), (14, -1)], [(2, 1), (6, -1)]⟩
]

private noncomputable def threeFourFour_part1 : List (Term 12 16 12 ℤ) := [
  ⟨[(6, 1), (10, -1)], [(9, 1), (10, -1)], [(9, -1)]⟩,
  ⟨[(6, 1), (11, -1)], [(10, 1), (13, 1)], [(2, -1), (6, 1), (9, -1)]⟩,
  ⟨[(2, -1), (6, -1), (10, -1), (11, 1)], [(10, 1), (15, -1)], [(2, -1), (7, 1), (11, -1)]⟩,
  ⟨[(3, -1), (7, -1)], [(14, 1), (15, 1)], [(2, -1)]⟩,
  ⟨[(2, -1), (6, -1)], [(10, 1), (11, 1)], [(7, -1), (11, 1)]⟩,
  ⟨[(7, 1), (11, 1)], [(12, -1), (15, 1)], [(8, -1)]⟩,
  ⟨[(6, 1), (10, 1)], [(8, -1), (11, 1)], [(3, -1), (7, 1)]⟩,
  ⟨[(2, 1), (3, -1), (6, 1), (10, 1)], [(8, 1), (15, 1)], [(3, -1), (7, 1), (8, 1)]⟩
]

private noncomputable def threeFourFour_terms : List (Term 12 16 12 ℤ) := threeFourFour_part0 ++ threeFourFour_part1
private noncomputable def threeFourFour_target := Tensor.matMulSparse (R := ℤ) 3 4 4

private theorem threeFourFour_slice0 : checkSlice threeFourFour_terms 0 (threeFourFour_target 0) = true := by
  decide +kernel
private theorem threeFourFour_slice1 : checkSlice threeFourFour_terms 1 (threeFourFour_target 1) = true := by
  decide +kernel
private theorem threeFourFour_slice2 : checkSlice threeFourFour_terms 2 (threeFourFour_target 2) = true := by
  decide +kernel
private theorem threeFourFour_slice3 : checkSlice threeFourFour_terms 3 (threeFourFour_target 3) = true := by
  decide +kernel
private theorem threeFourFour_slice4 : checkSlice threeFourFour_terms 4 (threeFourFour_target 4) = true := by
  decide +kernel
private theorem threeFourFour_slice5 : checkSlice threeFourFour_terms 5 (threeFourFour_target 5) = true := by
  decide +kernel
private theorem threeFourFour_slice6 : checkSlice threeFourFour_terms 6 (threeFourFour_target 6) = true := by
  decide +kernel
private theorem threeFourFour_slice7 : checkSlice threeFourFour_terms 7 (threeFourFour_target 7) = true := by
  decide +kernel
private theorem threeFourFour_slice8 : checkSlice threeFourFour_terms 8 (threeFourFour_target 8) = true := by
  decide +kernel
private theorem threeFourFour_slice9 : checkSlice threeFourFour_terms 9 (threeFourFour_target 9) = true := by
  decide +kernel
private theorem threeFourFour_slice10 : checkSlice threeFourFour_terms 10 (threeFourFour_target 10) = true := by
  decide +kernel
private theorem threeFourFour_slice11 : checkSlice threeFourFour_terms 11 (threeFourFour_target 11) = true := by
  decide +kernel

private theorem threeFourFour_checked (i : Fin 12) : checkSlice threeFourFour_terms i (threeFourFour_target i) = true := by
  fin_cases i
  · exact threeFourFour_slice0
  · exact threeFourFour_slice1
  · exact threeFourFour_slice2
  · exact threeFourFour_slice3
  · exact threeFourFour_slice4
  · exact threeFourFour_slice5
  · exact threeFourFour_slice6
  · exact threeFourFour_slice7
  · exact threeFourFour_slice8
  · exact threeFourFour_slice9
  · exact threeFourFour_slice10
  · exact threeFourFour_slice11

/-- An integer decomposition of `⟨3, 4, 4⟩` with `40` terms. -/
noncomputable def threeFourFour : Decomposition (Tensor.matMul (R := ℤ) 3 4 4) 40 := by
  have count : threeFourFour_terms.length = 40 := by decide +kernel
  simpa only [threeFourFour_target, Tensor.toTensor_matMulSparse, count] using
    ofCheckedSlices threeFourFour_terms threeFourFour_target threeFourFour_checked

private noncomputable def threeFourFive_part0 : List (Term 12 20 15 ℤ) := [
  ⟨[(1, 1)], [(0, 1), (5, 1)], [(0, 1), (4, 1), (5, 1), (9, -1), (10, -1), (14, 1)]⟩,
  ⟨[(0, 1), (1, -1)], [(0, 1)], [(0, 1), (1, -1), (10, 1)]⟩,
  ⟨[(4, 1), (5, -1)], [(6, 1)], [(2, 1), (5, 1), (6, -1), (7, -1), (10, -1)]⟩,
  ⟨[(4, 1)], [(1, 1), (6, 1)], [(1, 1), (6, 1), (11, 1)]⟩,
  ⟨[(9, 1)], [(2, 1), (7, 1)], [(7, 1), (12, 1)]⟩,
  ⟨[(8, 1), (9, -1)], [(2, 1)], [(3, -1), (8, 1), (11, 1), (12, 1), (13, -1)]⟩,
  ⟨[(0, 1), (1, -1), (4, 1), (5, -1)], [(8, 1)], [(2, 1), (8, -1)]⟩,
  ⟨[(0, 1), (4, 1)], [(3, 1), (8, 1)], [(3, 2), (8, -1), (9, 1), (13, 1), (14, -1)]⟩,
  ⟨[(5, 1), (9, 1)], [(9, 1)], [(9, 1), (10, 1)]⟩,
  ⟨[(4, 1), (8, 1)], [(4, 1)], [(3, -1), (4, 1), (8, 1), (9, -1), (14, 2)]⟩,
  ⟨[(1, 1), (4, -1)], [(0, 1), (6, -1)], [(1, -1), (5, -1), (10, 1)]⟩,
  ⟨[(1, 1), (5, -1)], [(5, 1), (6, 1)], [(5, -1), (10, 1)]⟩,
  ⟨[(0, 1), (4, -1)], [(0, 1), (1, 1)], [(1, 1)]⟩,
  ⟨[(5, 1), (9, -1)], [(6, 1), (7, -1)], [(2, 1), (7, -1)]⟩,
  ⟨[(4, 1), (8, -1)], [(1, 1), (2, -1)], [(11, -1)]⟩,
  ⟨[(4, 1), (9, -1)], [(2, 1), (6, 1)], [(2, -1), (7, 1), (11, -1)]⟩,
  ⟨[(0, -1), (4, -1), (9, 1)], [(2, 1), (8, -1)], [(2, -1), (3, -1), (8, 1), (13, -1)]⟩,
  ⟨[(1, -1), (5, -1), (9, 1)], [(7, 1), (8, 1)], [(2, -1)]⟩,
  ⟨[(0, -1), (4, -1), (8, 1)], [(2, 1), (3, 1)], [(3, 1), (8, -1), (13, 1)]⟩,
  ⟨[(1, 1), (9, -1)], [(3, 1), (4, -1), (8, 1), (9, -1)], [(9, -1), (14, 1)]⟩,
  ⟨[(0, 1), (1, -1), (8, -1), (9, 1)], [(3, 1), (4, -1)], [(3, 1), (8, -1)]⟩,
  ⟨[(0, 1), (1, -1), (4, 1), (9, 1)], [(3, 1), (4, -1), (8, 1)], [(3, -1), (8, 1), (9, -1), (14, 1)]⟩,
  ⟨[(0, -1), (1, 1), (4, 1), (5, -1), (8, 1), (9, -1)], [(5, -1), (9, 1)], [(10, 1)]⟩,
  ⟨[(0, -1), (4, 1), (8, 1)], [(0, -1), (4, 1), (5, -1), (9, 1)], [(4, -1), (9, 1), (14, -1)]⟩,
  ⟨[(0, -1), (1, 1), (4, 1), (8, 1)], [(0, -1), (5, -1), (9, 1)], [(4, 1), (9, -1), (10, -1), (14, 1)]⟩,
  ⟨[(3, 1)], [(10, 1), (15, 1)], [(0, 1), (4, 1), (5, 1), (9, -1), (10, -1), (14, 1)]⟩,
  ⟨[(2, 1), (3, -1)], [(10, 1)], [(0, 1), (1, -1), (10, 1)]⟩,
  ⟨[(6, 1), (7, -1)], [(16, 1)], [(2, 1), (5, 1), (6, -1), (7, -1), (10, -1)]⟩,
  ⟨[(6, 1)], [(11, 1), (16, 1)], [(1, 1), (6, 1), (11, 1)]⟩,
  ⟨[(11, 1)], [(12, 1), (17, 1)], [(7, 1), (12, 1)]⟩,
  ⟨[(10, 1), (11, -1)], [(12, 1)], [(3, -1), (8, 1), (11, 1), (12, 1), (13, -1)]⟩,
  ⟨[(2, 1), (3, -1), (6, 1), (7, -1)], [(18, 1)], [(2, 1), (8, -1)]⟩
]

private noncomputable def threeFourFive_part1 : List (Term 12 20 15 ℤ) := [
  ⟨[(2, 1), (6, 1)], [(13, 1), (18, 1)], [(3, 2), (8, -1), (9, 1), (13, 1), (14, -1)]⟩,
  ⟨[(7, 1), (11, 1)], [(19, 1)], [(9, 1), (10, 1)]⟩,
  ⟨[(6, 1), (10, 1)], [(14, 1)], [(3, -1), (4, 1), (8, 1), (9, -1), (14, 2)]⟩,
  ⟨[(3, 1), (6, -1)], [(10, 1), (16, -1)], [(1, -1), (5, -1), (10, 1)]⟩,
  ⟨[(3, 1), (7, -1)], [(15, 1), (16, 1)], [(5, -1), (10, 1)]⟩,
  ⟨[(2, 1), (6, -1)], [(10, 1), (11, 1)], [(1, 1)]⟩,
  ⟨[(7, 1), (11, -1)], [(16, 1), (17, -1)], [(2, 1), (7, -1)]⟩,
  ⟨[(6, 1), (10, -1)], [(11, 1), (12, -1)], [(11, -1)]⟩,
  ⟨[(6, 1), (11, -1)], [(12, 1), (16, 1)], [(2, -1), (7, 1), (11, -1)]⟩,
  ⟨[(2, -1), (6, -1), (11, 1)], [(12, 1), (18, -1)], [(2, -1), (3, -1), (8, 1), (13, -1)]⟩,
  ⟨[(3, -1), (7, -1), (11, 1)], [(17, 1), (18, 1)], [(2, -1)]⟩,
  ⟨[(2, -1), (6, -1), (10, 1)], [(12, 1), (13, 1)], [(3, 1), (8, -1), (13, 1)]⟩,
  ⟨[(3, 1), (11, -1)], [(13, 1), (14, -1), (18, 1), (19, -1)], [(9, -1), (14, 1)]⟩,
  ⟨[(2, 1), (3, -1), (10, -1), (11, 1)], [(13, 1), (14, -1)], [(3, 1), (8, -1)]⟩,
  ⟨[(2, 1), (3, -1), (6, 1), (11, 1)], [(13, 1), (14, -1), (18, 1)], [(3, -1), (8, 1), (9, -1), (14, 1)]⟩,
  ⟨[(2, -1), (3, 1), (6, 1), (7, -1), (10, 1), (11, -1)], [(15, -1), (19, 1)], [(10, 1)]⟩,
  ⟨[(2, -1), (6, 1), (10, 1)], [(10, -1), (14, 1), (15, -1), (19, 1)], [(4, -1), (9, 1), (14, -1)]⟩,
  ⟨[(2, -1), (3, 1), (6, 1), (10, 1)], [(10, -1), (15, -1), (19, 1)], [(4, 1), (9, -1), (10, -1), (14, 1)]⟩
]

private noncomputable def threeFourFive_terms : List (Term 12 20 15 ℤ) := threeFourFive_part0 ++ threeFourFive_part1
private noncomputable def threeFourFive_target := Tensor.matMulSparse (R := ℤ) 3 4 5

private theorem threeFourFive_slice0 : checkSlice threeFourFive_terms 0 (threeFourFive_target 0) = true := by
  decide +kernel
private theorem threeFourFive_slice1 : checkSlice threeFourFive_terms 1 (threeFourFive_target 1) = true := by
  decide +kernel
private theorem threeFourFive_slice2 : checkSlice threeFourFive_terms 2 (threeFourFive_target 2) = true := by
  decide +kernel
private theorem threeFourFive_slice3 : checkSlice threeFourFive_terms 3 (threeFourFive_target 3) = true := by
  decide +kernel
private theorem threeFourFive_slice4 : checkSlice threeFourFive_terms 4 (threeFourFive_target 4) = true := by
  decide +kernel
private theorem threeFourFive_slice5 : checkSlice threeFourFive_terms 5 (threeFourFive_target 5) = true := by
  decide +kernel
private theorem threeFourFive_slice6 : checkSlice threeFourFive_terms 6 (threeFourFive_target 6) = true := by
  decide +kernel
private theorem threeFourFive_slice7 : checkSlice threeFourFive_terms 7 (threeFourFive_target 7) = true := by
  decide +kernel
private theorem threeFourFive_slice8 : checkSlice threeFourFive_terms 8 (threeFourFive_target 8) = true := by
  decide +kernel
private theorem threeFourFive_slice9 : checkSlice threeFourFive_terms 9 (threeFourFive_target 9) = true := by
  decide +kernel
private theorem threeFourFive_slice10 : checkSlice threeFourFive_terms 10 (threeFourFive_target 10) = true := by
  decide +kernel
private theorem threeFourFive_slice11 : checkSlice threeFourFive_terms 11 (threeFourFive_target 11) = true := by
  decide +kernel

private theorem threeFourFive_checked (i : Fin 12) : checkSlice threeFourFive_terms i (threeFourFive_target i) = true := by
  fin_cases i
  · exact threeFourFive_slice0
  · exact threeFourFive_slice1
  · exact threeFourFive_slice2
  · exact threeFourFive_slice3
  · exact threeFourFive_slice4
  · exact threeFourFive_slice5
  · exact threeFourFive_slice6
  · exact threeFourFive_slice7
  · exact threeFourFive_slice8
  · exact threeFourFive_slice9
  · exact threeFourFive_slice10
  · exact threeFourFive_slice11

/-- An integer decomposition of `⟨3, 4, 5⟩` with `50` terms. -/
noncomputable def threeFourFive : Decomposition (Tensor.matMul (R := ℤ) 3 4 5) 50 := by
  have count : threeFourFive_terms.length = 50 := by decide +kernel
  simpa only [threeFourFive_target, Tensor.toTensor_matMulSparse, count] using
    ofCheckedSlices threeFourFive_terms threeFourFive_target threeFourFive_checked

private noncomputable def threeFourSix_part0 : List (Term 12 24 18 ℤ) := [
  ⟨[(1, 1)], [(0, 1), (6, 1)], [(0, 1), (2, 1), (6, 1)]⟩,
  ⟨[(0, 1), (1, -1)], [(0, 1)], [(0, 1), (1, -1), (12, 1)]⟩,
  ⟨[(4, 1), (5, -1)], [(7, 1)], [(6, 1), (7, -1), (13, -1)]⟩,
  ⟨[(4, 1)], [(1, 1), (7, 1)], [(1, 1), (7, 1), (8, 1)]⟩,
  ⟨[(9, 1)], [(8, 1)], [(8, 1), (12, 1), (14, 1)]⟩,
  ⟨[(8, 1)], [(2, 1)], [(2, 1), (13, 1), (14, 1)]⟩,
  ⟨[(1, 1), (4, -1)], [(0, 1), (7, -1)], [(1, -1), (6, -1)]⟩,
  ⟨[(1, 1), (5, -1)], [(6, 1), (7, 1)], [(6, -1)]⟩,
  ⟨[(0, 1), (4, -1)], [(0, 1), (1, 1)], [(1, 1)]⟩,
  ⟨[(5, 1), (9, -1)], [(1, 1), (2, -1), (7, 1), (8, -1)], [(8, -1)]⟩,
  ⟨[(4, 1), (5, -1), (8, -1), (9, 1)], [(1, 1), (2, -1)], [(13, -1)]⟩,
  ⟨[(4, 1), (5, -1), (9, 1)], [(1, 1), (2, -1), (7, 1)], [(8, -1), (13, 1)]⟩,
  ⟨[(0, -1), (1, 1), (8, 1), (9, -1)], [(6, -1), (8, 1)], [(12, 1)]⟩,
  ⟨[(0, -1), (8, 1)], [(0, -1), (2, 1), (6, -1), (8, 1)], [(2, -1)]⟩,
  ⟨[(0, -1), (1, 1), (8, 1)], [(0, -1), (6, -1), (8, 1)], [(2, 1), (12, -1)]⟩,
  ⟨[(1, 1)], [(3, 1), (9, 1)], [(3, 1), (5, 1), (9, 1)]⟩,
  ⟨[(0, 1), (1, -1)], [(3, 1)], [(3, 1), (4, -1), (15, 1)]⟩,
  ⟨[(4, 1), (5, -1)], [(10, 1)], [(9, 1), (10, -1), (16, -1)]⟩,
  ⟨[(4, 1)], [(4, 1), (10, 1)], [(4, 1), (10, 1), (11, 1)]⟩,
  ⟨[(9, 1)], [(11, 1)], [(11, 1), (15, 1), (17, 1)]⟩,
  ⟨[(8, 1)], [(5, 1)], [(5, 1), (16, 1), (17, 1)]⟩,
  ⟨[(1, 1), (4, -1)], [(3, 1), (10, -1)], [(4, -1), (9, -1)]⟩,
  ⟨[(1, 1), (5, -1)], [(9, 1), (10, 1)], [(9, -1)]⟩,
  ⟨[(0, 1), (4, -1)], [(3, 1), (4, 1)], [(4, 1)]⟩,
  ⟨[(5, 1), (9, -1)], [(4, 1), (5, -1), (10, 1), (11, -1)], [(11, -1)]⟩,
  ⟨[(4, 1), (5, -1), (8, -1), (9, 1)], [(4, 1), (5, -1)], [(16, -1)]⟩,
  ⟨[(4, 1), (5, -1), (9, 1)], [(4, 1), (5, -1), (10, 1)], [(11, -1), (16, 1)]⟩,
  ⟨[(0, -1), (1, 1), (8, 1), (9, -1)], [(9, -1), (11, 1)], [(15, 1)]⟩,
  ⟨[(0, -1), (8, 1)], [(3, -1), (5, 1), (9, -1), (11, 1)], [(5, -1)]⟩,
  ⟨[(0, -1), (1, 1), (8, 1)], [(3, -1), (9, -1), (11, 1)], [(5, 1), (15, -1)]⟩,
  ⟨[(3, 1)], [(12, 1), (18, 1)], [(0, 1), (2, 1), (6, 1)]⟩,
  ⟨[(2, 1), (3, -1)], [(12, 1)], [(0, 1), (1, -1), (12, 1)]⟩
]

private noncomputable def threeFourSix_part1 : List (Term 12 24 18 ℤ) := [
  ⟨[(6, 1), (7, -1)], [(19, 1)], [(6, 1), (7, -1), (13, -1)]⟩,
  ⟨[(6, 1)], [(13, 1), (19, 1)], [(1, 1), (7, 1), (8, 1)]⟩,
  ⟨[(11, 1)], [(20, 1)], [(8, 1), (12, 1), (14, 1)]⟩,
  ⟨[(10, 1)], [(14, 1)], [(2, 1), (13, 1), (14, 1)]⟩,
  ⟨[(3, 1), (6, -1)], [(12, 1), (19, -1)], [(1, -1), (6, -1)]⟩,
  ⟨[(3, 1), (7, -1)], [(18, 1), (19, 1)], [(6, -1)]⟩,
  ⟨[(2, 1), (6, -1)], [(12, 1), (13, 1)], [(1, 1)]⟩,
  ⟨[(7, 1), (11, -1)], [(13, 1), (14, -1), (19, 1), (20, -1)], [(8, -1)]⟩,
  ⟨[(6, 1), (7, -1), (10, -1), (11, 1)], [(13, 1), (14, -1)], [(13, -1)]⟩,
  ⟨[(6, 1), (7, -1), (11, 1)], [(13, 1), (14, -1), (19, 1)], [(8, -1), (13, 1)]⟩,
  ⟨[(2, -1), (3, 1), (10, 1), (11, -1)], [(18, -1), (20, 1)], [(12, 1)]⟩,
  ⟨[(2, -1), (10, 1)], [(12, -1), (14, 1), (18, -1), (20, 1)], [(2, -1)]⟩,
  ⟨[(2, -1), (3, 1), (10, 1)], [(12, -1), (18, -1), (20, 1)], [(2, 1), (12, -1)]⟩,
  ⟨[(3, 1)], [(15, 1), (21, 1)], [(3, 1), (5, 1), (9, 1)]⟩,
  ⟨[(2, 1), (3, -1)], [(15, 1)], [(3, 1), (4, -1), (15, 1)]⟩,
  ⟨[(6, 1), (7, -1)], [(22, 1)], [(9, 1), (10, -1), (16, -1)]⟩,
  ⟨[(6, 1)], [(16, 1), (22, 1)], [(4, 1), (10, 1), (11, 1)]⟩,
  ⟨[(11, 1)], [(23, 1)], [(11, 1), (15, 1), (17, 1)]⟩,
  ⟨[(10, 1)], [(17, 1)], [(5, 1), (16, 1), (17, 1)]⟩,
  ⟨[(3, 1), (6, -1)], [(15, 1), (22, -1)], [(4, -1), (9, -1)]⟩,
  ⟨[(3, 1), (7, -1)], [(21, 1), (22, 1)], [(9, -1)]⟩,
  ⟨[(2, 1), (6, -1)], [(15, 1), (16, 1)], [(4, 1)]⟩,
  ⟨[(7, 1), (11, -1)], [(16, 1), (17, -1), (22, 1), (23, -1)], [(11, -1)]⟩,
  ⟨[(6, 1), (7, -1), (10, -1), (11, 1)], [(16, 1), (17, -1)], [(16, -1)]⟩,
  ⟨[(6, 1), (7, -1), (11, 1)], [(16, 1), (17, -1), (22, 1)], [(11, -1), (16, 1)]⟩,
  ⟨[(2, -1), (3, 1), (10, 1), (11, -1)], [(21, -1), (23, 1)], [(15, 1)]⟩,
  ⟨[(2, -1), (10, 1)], [(15, -1), (17, 1), (21, -1), (23, 1)], [(5, -1)]⟩,
  ⟨[(2, -1), (3, 1), (10, 1)], [(15, -1), (21, -1), (23, 1)], [(5, 1), (15, -1)]⟩
]

private noncomputable def threeFourSix_terms : List (Term 12 24 18 ℤ) := threeFourSix_part0 ++ threeFourSix_part1
private noncomputable def threeFourSix_target := Tensor.matMulSparse (R := ℤ) 3 4 6

private theorem threeFourSix_slice0 : checkSlice threeFourSix_terms 0 (threeFourSix_target 0) = true := by
  decide +kernel
private theorem threeFourSix_slice1 : checkSlice threeFourSix_terms 1 (threeFourSix_target 1) = true := by
  decide +kernel
private theorem threeFourSix_slice2 : checkSlice threeFourSix_terms 2 (threeFourSix_target 2) = true := by
  decide +kernel
private theorem threeFourSix_slice3 : checkSlice threeFourSix_terms 3 (threeFourSix_target 3) = true := by
  decide +kernel
private theorem threeFourSix_slice4 : checkSlice threeFourSix_terms 4 (threeFourSix_target 4) = true := by
  decide +kernel
private theorem threeFourSix_slice5 : checkSlice threeFourSix_terms 5 (threeFourSix_target 5) = true := by
  decide +kernel
private theorem threeFourSix_slice6 : checkSlice threeFourSix_terms 6 (threeFourSix_target 6) = true := by
  decide +kernel
private theorem threeFourSix_slice7 : checkSlice threeFourSix_terms 7 (threeFourSix_target 7) = true := by
  decide +kernel
private theorem threeFourSix_slice8 : checkSlice threeFourSix_terms 8 (threeFourSix_target 8) = true := by
  decide +kernel
private theorem threeFourSix_slice9 : checkSlice threeFourSix_terms 9 (threeFourSix_target 9) = true := by
  decide +kernel
private theorem threeFourSix_slice10 : checkSlice threeFourSix_terms 10 (threeFourSix_target 10) = true := by
  decide +kernel
private theorem threeFourSix_slice11 : checkSlice threeFourSix_terms 11 (threeFourSix_target 11) = true := by
  decide +kernel

private theorem threeFourSix_checked (i : Fin 12) : checkSlice threeFourSix_terms i (threeFourSix_target i) = true := by
  fin_cases i
  · exact threeFourSix_slice0
  · exact threeFourSix_slice1
  · exact threeFourSix_slice2
  · exact threeFourSix_slice3
  · exact threeFourSix_slice4
  · exact threeFourSix_slice5
  · exact threeFourSix_slice6
  · exact threeFourSix_slice7
  · exact threeFourSix_slice8
  · exact threeFourSix_slice9
  · exact threeFourSix_slice10
  · exact threeFourSix_slice11

/-- An integer decomposition of `⟨3, 4, 6⟩` with `60` terms. -/
noncomputable def threeFourSix : Decomposition (Tensor.matMul (R := ℤ) 3 4 6) 60 := by
  have count : threeFourSix_terms.length = 60 := by decide +kernel
  simpa only [threeFourSix_target, Tensor.toTensor_matMulSparse, count] using
    ofCheckedSlices threeFourSix_terms threeFourSix_target threeFourSix_checked

end HopcroftKerrSchemes

variable {R : Type*} [CommRing R]

/-- Over every commutative ring, `⟨2, 3, 3⟩` has tensor rank at most `15`. -/
theorem tensorRank_matMul_twoThreeThree_le : tensorRank (Tensor.matMul (R := R) 2 3 3) ≤ 15 := by
  simpa only [Tensor.matMul_map] using
    tensorRank_le (HopcroftKerrSchemes.twoThreeThree.map (Int.castRingHom R))

/-- Over every commutative ring, `⟨2, 3, 4⟩` has tensor rank at most `20`. -/
theorem tensorRank_matMul_twoThreeFour_le : tensorRank (Tensor.matMul (R := R) 2 3 4) ≤ 20 := by
  simpa only [Tensor.matMul_map] using
    tensorRank_le (HopcroftKerrSchemes.twoThreeFour.map (Int.castRingHom R))

/-- Over every commutative ring, `⟨2, 3, 5⟩` has tensor rank at most `25`. -/
theorem tensorRank_matMul_twoThreeFive_le : tensorRank (Tensor.matMul (R := R) 2 3 5) ≤ 25 := by
  simpa only [Tensor.matMul_map] using
    tensorRank_le (HopcroftKerrSchemes.twoThreeFive.map (Int.castRingHom R))

/-- Over every commutative ring, `⟨2, 4, 3⟩` has tensor rank at most `20`. -/
theorem tensorRank_matMul_twoFourThree_le : tensorRank (Tensor.matMul (R := R) 2 4 3) ≤ 20 := by
  simpa only [Tensor.matMul_map] using
    tensorRank_le (HopcroftKerrSchemes.twoFourThree.map (Int.castRingHom R))

/-- Over every commutative ring, `⟨2, 4, 4⟩` has tensor rank at most `26`. -/
theorem tensorRank_matMul_twoFourFour_le : tensorRank (Tensor.matMul (R := R) 2 4 4) ≤ 26 := by
  simpa only [Tensor.matMul_map] using
    tensorRank_le (HopcroftKerrSchemes.twoFourFour.map (Int.castRingHom R))

/-- Over every commutative ring, `⟨3, 4, 4⟩` has tensor rank at most `40`. -/
theorem tensorRank_matMul_threeFourFour_le : tensorRank (Tensor.matMul (R := R) 3 4 4) ≤ 40 := by
  simpa only [Tensor.matMul_map] using
    tensorRank_le (HopcroftKerrSchemes.threeFourFour.map (Int.castRingHom R))

/-- Over every commutative ring, `⟨3, 4, 5⟩` has tensor rank at most `50`. -/
theorem tensorRank_matMul_threeFourFive_le : tensorRank (Tensor.matMul (R := R) 3 4 5) ≤ 50 := by
  simpa only [Tensor.matMul_map] using
    tensorRank_le (HopcroftKerrSchemes.threeFourFive.map (Int.castRingHom R))

/-- Over every commutative ring, `⟨3, 4, 6⟩` has tensor rank at most `60`. -/
theorem tensorRank_matMul_threeFourSix_le : tensorRank (Tensor.matMul (R := R) 3 4 6) ≤ 60 := by
  simpa only [Tensor.matMul_map] using
    tensorRank_le (HopcroftKerrSchemes.threeFourSix.map (Int.castRingHom R))

/-- Rank bounds for two column blocks add up to a bound for the joined columns. -/
theorem tensorRank_matMul_add_right_le_of_le {m n u v a b : ℕ}
    (hu : tensorRank (Tensor.matMul (R := R) m n u) ≤ a) (hv : tensorRank (Tensor.matMul (R := R) m n v) ≤ b) :
    tensorRank (Tensor.matMul (R := R) m n (u + v)) ≤ a + b :=
  (tensorRank_matMul_add_right_le m n u v).trans (Nat.add_le_add hu hv)

/-- Over every commutative ring, `⟨2, 3, p⟩` has tensor rank at most `5p` for `p ≥ 3`. -/
theorem tensorRank_matMul_two_three_le (p : ℕ) (hp : 3 ≤ p) :
    tensorRank (Tensor.matMul (R := R) 2 3 p) ≤ 5 * p := by
  induction p using Nat.strong_induction_on with
  | _ p ih =>
    rcases (by omega : p = 3 ∨ p = 4 ∨ p = 5 ∨ 6 ≤ p) with rfl | rfl | rfl | h
    · exact tensorRank_matMul_twoThreeThree_le
    · exact tensorRank_matMul_twoThreeFour_le
    · exact tensorRank_matMul_twoThreeFive_le
    · obtain ⟨q, rfl⟩ : ∃ q, p = q + 3 := ⟨p - 3, by omega⟩
      have h₁ := (tensorRank_matMul_add_right_le (R := R) 2 3 q 3).trans
        (Nat.add_le_add (ih q (by omega) (by omega)) tensorRank_matMul_twoThreeThree_le)
      omega

/-- Over every commutative ring, `⟨2, 4, 4q + 3r⟩` has tensor rank at most `26q + 20r`. -/
theorem tensorRank_matMul_two_four_le (q r : ℕ) :
    tensorRank (Tensor.matMul (R := R) 2 4 (4 * q + 3 * r)) ≤ 26 * q + 20 * r := by
  induction q with
  | zero =>
    induction r with
    | zero => simpa using tensorRank_le_mul_right (Tensor.matMul 2 4 0 : Tensor _ _ _ R)
    | succ r ih =>
      have he : 4 * 0 + 3 * (r + 1) = (4 * 0 + 3 * r) + 3 := by ring
      rw [he]
      have h₁ := (tensorRank_matMul_add_right_le (R := R) 2 4 (4 * 0 + 3 * r) 3).trans
        (Nat.add_le_add ih tensorRank_matMul_twoFourThree_le)
      omega
  | succ q ih =>
    have he : 4 * (q + 1) + 3 * r = (4 * q + 3 * r) + 4 := by ring
    rw [he]
    have h₁ := (tensorRank_matMul_add_right_le (R := R) 2 4 (4 * q + 3 * r) 4).trans
      (Nat.add_le_add ih tensorRank_matMul_twoFourFour_le)
    omega

end OpenTanuki
