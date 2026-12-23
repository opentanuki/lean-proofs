import OpenTanuki.Tensor.SparseDecomposition
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Notation

/-! Over every field, the bracket of `𝔰𝔩_3` in the basis `E_12`, `E_13`, `E_21`, `E_23`, `E_31`,
`E_32`, `H_1`, `H_2` has tensor rank at most `29`. For each unordered pair of basis elements `e_a`,
`e_b` with `a < b` and nonzero bracket, the term `(x_a + x_b)(y_b − y_a)[e_a, e_b]` gives the
bracket together with the extra products `x_b y_b − x_a y_a`, and one diagonal term `x_v y_v` for
each basis element removes them. This uses only that the bracket is alternating. -/

namespace SpecialLinearLieAlgebras.R004993

open OpenTanuki SparseDecomposition

/-- The basis E_12, E_13, E_21, E_23, E_31, E_32, H_1, H_2 of `𝔰𝔩_3`, the off-diagonal matrix units in
lexicographic order followed by the differences `E_ii − E_(i+1)(i+1)`. -/
def basis : Fin 8 → Matrix (Fin 3) (Fin 3) ℤ :=
  ![!![0, 1, 0; 0, 0, 0; 0, 0, 0],
    !![0, 0, 1; 0, 0, 0; 0, 0, 0],
    !![0, 0, 0; 1, 0, 0; 0, 0, 0],
    !![0, 0, 0; 0, 0, 1; 0, 0, 0],
    !![0, 0, 0; 0, 0, 0; 1, 0, 0],
    !![0, 0, 0; 0, 0, 0; 0, 1, 0],
    !![1, 0, 0; 0, -1, 0; 0, 0, 0],
    !![0, 0, 0; 0, 1, 0; 0, 0, -1]]

/-- The nonzero structure constants: entry `((b, c), k)` of slice `a` says that `[e_a, e_b]` has
coefficient `k` at `e_c`. -/
def slices : Fin 8 → Slice 8 8 ℤ :=
  ![[((2, 6), 1), ((3, 1), 1), ((4, 5), -1), ((6, 0), -2), ((7, 0), 1)],
    [((2, 3), -1), ((4, 6), 1), ((4, 7), 1), ((5, 0), 1), ((6, 1), -1), ((7, 1), -1)],
    [((0, 6), -1), ((1, 3), 1), ((5, 4), -1), ((6, 2), 2), ((7, 2), -1)],
    [((0, 1), -1), ((4, 2), 1), ((5, 7), 1), ((6, 3), 1), ((7, 3), -2)],
    [((0, 5), 1), ((1, 6), -1), ((1, 7), -1), ((3, 2), -1), ((6, 4), 1), ((7, 4), 1)],
    [((1, 0), -1), ((2, 4), 1), ((3, 7), -1), ((6, 5), -1), ((7, 5), 2)],
    [((0, 0), 2), ((1, 1), 1), ((2, 2), -2), ((3, 3), -1), ((4, 4), -1), ((5, 5), 1)],
    [((0, 0), -1), ((1, 1), 1), ((2, 2), 1), ((3, 3), 2), ((4, 4), -1), ((5, 5), -2)]]

/-- The structure tensor of the bracket of `𝔰𝔩_3` in this basis, over the integers. -/
def bracketTensor : Tensor 8 8 8 ℤ := toTensor slices

/-- The structure tensor gives the commutator of every pair of basis matrices. -/
theorem bracket_basis (a b : Fin 8) :
    basis a * basis b - basis b * basis a = ∑ c, bracketTensor a b c • basis c := by
  revert a b
  decide +kernel

/-- The terms of the decomposition. -/
def terms : List (Term 8 8 8 ℤ) := [
    ⟨[(0, 1), (2, 1)], [(0, -1), (2, 1)], [(6, 1)]⟩,
    ⟨[(0, 1), (3, 1)], [(0, -1), (3, 1)], [(1, 1)]⟩,
    ⟨[(0, 1), (4, 1)], [(0, -1), (4, 1)], [(5, -1)]⟩,
    ⟨[(0, 1), (6, 1)], [(0, -1), (6, 1)], [(0, -2)]⟩,
    ⟨[(0, 1), (7, 1)], [(0, -1), (7, 1)], [(0, 1)]⟩,
    ⟨[(1, 1), (2, 1)], [(1, -1), (2, 1)], [(3, -1)]⟩,
    ⟨[(1, 1), (4, 1)], [(1, -1), (4, 1)], [(6, 1), (7, 1)]⟩,
    ⟨[(1, 1), (5, 1)], [(1, -1), (5, 1)], [(0, 1)]⟩,
    ⟨[(1, 1), (6, 1)], [(1, -1), (6, 1)], [(1, -1)]⟩,
    ⟨[(1, 1), (7, 1)], [(1, -1), (7, 1)], [(1, -1)]⟩,
    ⟨[(2, 1), (5, 1)], [(2, -1), (5, 1)], [(4, -1)]⟩,
    ⟨[(2, 1), (6, 1)], [(2, -1), (6, 1)], [(2, 2)]⟩,
    ⟨[(2, 1), (7, 1)], [(2, -1), (7, 1)], [(2, -1)]⟩,
    ⟨[(3, 1), (4, 1)], [(3, -1), (4, 1)], [(2, 1)]⟩,
    ⟨[(3, 1), (5, 1)], [(3, -1), (5, 1)], [(7, 1)]⟩,
    ⟨[(3, 1), (6, 1)], [(3, -1), (6, 1)], [(3, 1)]⟩,
    ⟨[(3, 1), (7, 1)], [(3, -1), (7, 1)], [(3, -2)]⟩,
    ⟨[(4, 1), (6, 1)], [(4, -1), (6, 1)], [(4, 1)]⟩,
    ⟨[(4, 1), (7, 1)], [(4, -1), (7, 1)], [(4, 1)]⟩,
    ⟨[(5, 1), (6, 1)], [(5, -1), (6, 1)], [(5, -1)]⟩,
    ⟨[(5, 1), (7, 1)], [(5, -1), (7, 1)], [(5, 2)]⟩,
    ⟨[(0, 1)], [(0, 1)], [(0, -1), (1, 1), (5, -1), (6, 1)]⟩,
    ⟨[(1, 1)], [(1, 1)], [(0, 1), (1, -2), (3, -1), (6, 1), (7, 1)]⟩,
    ⟨[(2, 1)], [(2, 1)], [(2, 1), (3, 1), (4, -1), (6, -1)]⟩,
    ⟨[(3, 1)], [(3, 1)], [(1, -1), (2, 1), (3, -1), (7, 1)]⟩,
    ⟨[(4, 1)], [(4, 1)], [(2, -1), (4, 2), (5, 1), (6, -1), (7, -1)]⟩,
    ⟨[(5, 1)], [(5, 1)], [(0, -1), (4, 1), (5, 1), (7, -1)]⟩,
    ⟨[(6, 1)], [(6, 1)], [(0, 2), (1, 1), (2, -2), (3, -1), (4, -1), (5, 1)]⟩,
    ⟨[(7, 1)], [(7, 1)], [(0, -1), (1, 1), (2, 1), (3, 2), (4, -1), (5, -2)]⟩]

/-- The sparse checker accepts the terms. -/
theorem checked : check terms slices = true := by
  decide +kernel

/-- Over every field, the tensor rank of the bracket of `𝔰𝔩_3` is at most `29`. -/
theorem main (F : Type*) [Field F] :
    tensorRank (fun a b c => (bracketTensor a b c : F) : Tensor 8 8 8 F) ≤ 29 := by
  have h := tensorRank_le ((ofCheck terms slices checked).map (Int.castRingHom F))
  simp only [eq_intCast] at h
  exact h.trans (by decide)

end SpecialLinearLieAlgebras.R004993
