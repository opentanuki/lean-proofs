import Mathlib.Basic.Complex.Basic
import Catalogue.ErdmannSchrollAlgebra
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.StructuredMatMul

/-! Multiplication in the Erdmann-Schroll algebra has tensor rank at most `33` over `ℂ`:
twenty-eight products of linear forms compute it. -/

namespace ErdmannSchrollAlgebra.R004285
open OpenTanuki Catalogue SparseDecomposition

/-- The structure constants of the Erdmann-Schroll algebra as an integer table. -/
def Tz : Tensor 11 11 11 ℤ := fun i j k => if ErdmannSchrollAlgebra.product i j = some k then 1 else 0

theorem tensor_cast (F : Type) [Field F] (a b c : Fin 11) :
    ErdmannSchrollAlgebra.tensor F a b c = (Tz a b c : F) := by
  simp only [ErdmannSchrollAlgebra.tensor, HopfQuiverLocal.relTensor, Tz]
  split_ifs <;> simp

def termsPart0 : List (Term 11 11 11 ℤ) := [
  ⟨[(4, 1), (5, 1), (9, -1)], [(0, 1)], [(9, -1)]⟩,
  ⟨[(3, 1)], [(0, 1)], [(3, 1)]⟩,
  ⟨[(0, 1)], [(0, 1)], [(0, 1)]⟩,
  ⟨[(10, 1)], [(1, 1)], [(10, 1)]⟩,
  ⟨[(7, 1)], [(1, 1)], [(7, 1)]⟩,
  ⟨[(1, 1)], [(1, 1)], [(1, 1), (6, 1)]⟩,
  ⟨[(2, 1)], [(1, 1), (2, 1)], [(2, 1)]⟩,
  ⟨[(8, 1)], [(0, 1), (2, 1)], [(8, 1)]⟩,
  ⟨[(0, 1), (3, -1), (5, -1), (8, 1)], [(2, 1)], [(8, -1), (10, 1)]⟩,
  ⟨[(0, 1), (2, -1)], [(2, 1)], [(2, 1), (6, 1), (7, 1), (10, 1)]⟩,
  ⟨[(7, 1)], [(3, 1)], [(9, 1)]⟩,
  ⟨[(6, 1)], [(3, 1)], [(8, 1)]⟩,
  ⟨[(2, 1)], [(3, 1)], [(5, 1)]⟩,
  ⟨[(1, 1)], [(3, 1)], [(3, 1)]⟩,
  ⟨[(0, 1), (4, -1)], [(4, 1)], [(4, 1)]⟩,
  ⟨[(4, 1)], [(0, 1), (4, 1)], [(4, 1), (9, 1)]⟩,
  ⟨[(0, 1), (3, -1), (5, -1)], [(2, 1), (5, -1)], [(7, -1), (8, 1), (10, -1)]⟩,
  ⟨[(5, 1)], [(0, 1), (5, 1)], [(5, 1), (9, 1)]⟩,
  ⟨[(0, 1), (5, -1)], [(5, 1)], [(5, 1), (7, -1), (8, 1), (10, -1)]⟩,
  ⟨[(0, 1), (2, -1), (3, -1), (6, 1)], [(6, 1)], [(6, 1), (10, 1)]⟩,
  ⟨[(1, 1), (6, -1)], [(1, 1), (6, -1)], [(6, -1)]⟩,
  ⟨[(0, 1), (2, -1), (3, -1)], [(2, 1), (6, 1)], [(6, -1), (7, -1), (10, -1)]⟩,
  ⟨[(0, 1), (3, -1)], [(2, 1), (6, 1), (7, 1)], [(7, 1)]⟩,
  ⟨[(3, 1)], [(2, -1), (5, 1), (7, 1)], [(7, 1), (10, 1)]⟩,
  ⟨[(2, 1)], [(8, 1)], [(9, 1)]⟩,
  ⟨[(1, 1)], [(8, 1)], [(8, 1)]⟩,
  ⟨[(0, 1)], [(9, 1)], [(9, 1)]⟩,
  ⟨[(1, 1)], [(10, 1)], [(10, 1)]⟩
]

def terms : List (Term 11 11 11 ℤ) :=
  termsPart0

/-- `1` times the integer structure tensor, listed slice by slice. -/
def target : Fin 11 → Slice 11 11 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 1 * Tz i j o

theorem slice0 : checkSlice terms 0 (target 0) = true := by
  decide +kernel

theorem slice1 : checkSlice terms 1 (target 1) = true := by
  decide +kernel

theorem slice2 : checkSlice terms 2 (target 2) = true := by
  decide +kernel

theorem slice3 : checkSlice terms 3 (target 3) = true := by
  decide +kernel

theorem slice4 : checkSlice terms 4 (target 4) = true := by
  decide +kernel

theorem slice5 : checkSlice terms 5 (target 5) = true := by
  decide +kernel

theorem slice6 : checkSlice terms 6 (target 6) = true := by
  decide +kernel

theorem slice7 : checkSlice terms 7 (target 7) = true := by
  decide +kernel

theorem slice8 : checkSlice terms 8 (target 8) = true := by
  decide +kernel

theorem slice9 : checkSlice terms 9 (target 9) = true := by
  decide +kernel

theorem slice10 : checkSlice terms 10 (target 10) = true := by
  decide +kernel

theorem checked : check terms target = true := by
  rw [check_eq_true_iff]
  intro i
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
  · exact slice9
  · exact slice10

theorem length_terms : terms.length = 28 := by
  decide +kernel

/-- Over every field, the structure tensor has tensor rank at most `28`. -/
theorem rank_le (F : Type) [Field F] : tensorRank (ErdmannSchrollAlgebra.tensor F) ≤ 28 := by
  have h := StructuredMatMul.tensorRank_le_of_check Tz 1 terms checked F (by simp)
  have e : (fun i j o => ((Tz i j o : ℤ) : F)) = ErdmannSchrollAlgebra.tensor F := by
    funext a b c
    exact (tensor_cast F a b c).symm
  rwa [e, length_terms] at h

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.erdmannSchrollMultiplication ℂ) ≤ 33 := by
  exact (Phase1.algebraRank_structAlg _).trans_le ((rank_le ℂ).trans (by norm_num))

end ErdmannSchrollAlgebra.R004285