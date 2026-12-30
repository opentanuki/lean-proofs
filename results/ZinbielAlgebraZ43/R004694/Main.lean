import Mathlib.Basic.Complex.Basic
import Catalogue.ZinbielAlgebraZ43
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.StructuredMatMul

/-! Multiplication in the Zinbiel algebra `Z⁴₃` has tensor rank `3` over `ℂ`. Three products of
linear forms compute it, and the second flattening of the structure tensor has rank `3`. -/

namespace ZinbielAlgebraZ43.R004694
open OpenTanuki Catalogue SparseDecomposition

def termsPart0 : List (Term 4 4 4 ℤ) := [
  ⟨[(0, 1), (1, 1)], [(1, 1)], [(2, 1), (3, 1)]⟩,
  ⟨[(1, 1)], [(0, 1), (1, 1)], [(2, -1)]⟩,
  ⟨[(0, 1)], [(1, -1), (2, 1)], [(3, 1)]⟩
]

def terms : List (Term 4 4 4 ℤ) :=
  termsPart0

/-- `1` times the integer structure tensor, listed slice by slice. -/
def target : Fin 4 → Slice 4 4 ℤ :=
  StructuredMatMul.denseSlices fun i j o => 1 * (ZinbielAlgebraZ43.tensor ℤ) i j o

theorem slice0 : checkSlice terms 0 (target 0) = true := by
  decide +kernel

theorem slice1 : checkSlice terms 1 (target 1) = true := by
  decide +kernel

theorem slice2 : checkSlice terms 2 (target 2) = true := by
  decide +kernel

theorem slice3 : checkSlice terms 3 (target 3) = true := by
  decide +kernel

theorem checked : check terms target = true := by
  rw [check_eq_true_iff]
  intro i
  fin_cases i
  · exact slice0
  · exact slice1
  · exact slice2
  · exact slice3

theorem length_terms : terms.length = 3 := by
  decide +kernel

theorem tensor_cast (F : Type) [Field F] (a b c : Fin 4) :
    ZinbielAlgebraZ43.tensor F a b c = (ZinbielAlgebraZ43.tensor ℤ a b c : F) := by
  simp only [ZinbielAlgebraZ43.tensor]
  split_ifs <;> simp

/-- Over every field, the structure tensor of `Z⁴₃` has tensor rank at most `3`. -/
theorem rank_le (F : Type) [Field F] : tensorRank (ZinbielAlgebraZ43.tensor F) ≤ 3 := by
  have h := StructuredMatMul.tensorRank_le_of_check (ZinbielAlgebraZ43.tensor ℤ) 1 terms checked F
    (by simp)
  have e : (fun i j o => ((ZinbielAlgebraZ43.tensor ℤ i j o : ℤ) : F)) =
      ZinbielAlgebraZ43.tensor F := by
    funext a b c
    exact (tensor_cast F a b c).symm
  rwa [e, length_terms] at h

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.zinbielZ43Multiplication ℂ) = 3 := by
  apply le_antisymm
  · exact (Phase1.algebraRank_structAlg (ZinbielAlgebraZ43.tensor ℂ)).trans_le (rank_le ℂ)
  · have h := Phase1.le_tensorRank_of_int_second (ZinbielAlgebraZ43.tensor ℂ)
      (ZinbielAlgebraZ43.tensor ℤ) (tensor_cast ℂ) ![1, 0, 2] ![(2, 0), (2, 1), (3, 0)]
      (by decide) (by decide)
    exact h.trans_eq (Phase1.algebraRank_structAlg (ZinbielAlgebraZ43.tensor ℂ)).symm

end ZinbielAlgebraZ43.R004694