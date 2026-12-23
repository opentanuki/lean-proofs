import OpenTanuki.Catalogue.StructureConstants
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in `FQ/J²` for the fork-oriented `A₃` quiver has border rank at most
seven. The quiver has three vertices and two arrows from the middle vertex to the end vertices. The basis lists the trivial paths and then the arrows, and
one term for each nonzero product of basis elements gives a decomposition. -/

namespace RadicalSquareZeroPathAlgebras.R004864

open OpenTanuki SparseDecomposition

/-- The nonzero products `e_i e_i = e_i`, `e_s(α) α = α`, and `α e_t(α) = α` of basis elements,
each listed as the indices of the two factors and of the product. -/
def products : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (1, 1, 1), (1, 3, 3), (1, 4, 4), (2, 2, 2), (3, 0, 3), (4, 2, 4)]

/-- The structure constants of `FQ/J²` in the basis of trivial paths followed by arrows. -/
def c : Fin 5 → Fin 5 → Fin 5 → ℤ := fun i j k => if (i.val, j.val, k.val) ∈ products then 1 else 0

/-- One term for each nonzero product of basis elements. -/
def terms : List (Term 5 5 5 ℤ) :=
  [⟨[(0, 1)], [(0, 1)], [(0, 1)]⟩, ⟨[(1, 1)], [(1, 1)], [(1, 1)]⟩, ⟨[(1, 1)], [(3, 1)], [(3, 1)]⟩, ⟨[(1, 1)], [(4, 1)], [(4, 1)]⟩, ⟨[(2, 1)], [(2, 1)], [(2, 1)]⟩, ⟨[(3, 1)], [(0, 1)], [(3, 1)]⟩, ⟨[(4, 1)], [(2, 1)], [(4, 1)]⟩]

/-- The sparse checker accepts the terms. -/
theorem checked : check terms
    (StructuredMatMul.denseSlices fun i j o => 1 * Tensor.structureConstants (R := ℤ) c i j o) = true := by
  decide +kernel

/-- Over the complex numbers, the border rank is at most seven. -/
theorem main : borderRank (Tensor.structureConstants (R := ℂ) c) ≤ 7 :=
  (borderRank_le_tensorRank _).trans
    (Tensor.tensorRank_structureConstants_le_of_check c 1 terms checked ℂ
      (by simp only [Int.cast_one, isUnit_one]))

end RadicalSquareZeroPathAlgebras.R004864
