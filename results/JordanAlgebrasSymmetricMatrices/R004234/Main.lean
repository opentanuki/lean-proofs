import Catalogue.JordanAlgebrasSymmetricMatrices
import Catalogue.RankHelpers.NonassociativeBounds
import Mathlib.Analysis.Complex.Basic

/-! Over the complex numbers, the Jordan product `X ∘ Y = (X Y + Y X) / 2` of symmetric `3 × 3` matrices has
tensor rank at most `14`. Twice the structure tensor in the basis `E_ii`, `E_ij + E_ji` is an integer tensor,
and an integer decomposition of it with `14` terms, checked entry by entry, gives the bound after halving the
output factors. -/

namespace JordanAlgebrasSymmetricMatrices.R004234
open OpenTanuki OpenTanuki.Phase1 Catalogue

/-- Twice the structure constants of `Sym_3^+`, the coordinates of `E_a E_b + E_b E_a`. -/
def table : Tensor 6 6 6 ℤ := ![![![2, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1]],
    ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1]],
    ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0], ![2, 2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0]],
    ![![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1], ![2, 0, 2, 0, 0, 0], ![0, 0, 0, 1, 0, 0]],
    ![![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0], ![0, 2, 2, 0, 0, 0]]]

/-- The pairs `i < j` in lexicographic order. -/
theorem up : upperPairs 3 = [(0, 1), (0, 2), (1, 2)] := by decide

set_option maxHeartbeats 40000000 in
/-- The structure constants over `ℂ` are half the images of the integer table. -/
theorem tensor_cast [Invertible (2 : ℂ)] (a b c : Fin (3 * (3 + 1) / 2)) :
    JordanAlgebrasSymmetricMatrices.tensor 3 ℂ a b c = ⅟2 * (table a b c : ℂ) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;>
    simp [JordanAlgebrasSymmetricMatrices.tensor, JordanAlgebrasSymmetricMatrices.coord,
      JordanAlgebrasSymmetricMatrices.basisMatrix, hermitianCoord, hermitianBasisMatrix,
      hermitianPosition, up, table, Matrix.mul_apply, Fin.sum_univ_succ] <;> norm_num

/-- The left factors of the decomposition. -/
def leftZ : Fin 14 → Fin 6 → ℤ :=
  ![![1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 1, -1],
    ![0, 0, 0, 1, 0, 0],
    ![-1, 0, -1, -1, 0, -1],
    ![0, -1, -1, -1, -1, -1],
    ![0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, -1],
    ![0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 1, 0, 1],
    ![1, 1, 0, -2, 1, -1],
    ![0, 0, 0, -1, 0, 0]]

/-- The right factors of the decomposition. -/
def rightZ : Fin 14 → Fin 6 → ℤ :=
  ![![1, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 1, 1, -1],
    ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, -1, 0],
    ![0, 0, 0, 0, 0, -1],
    ![0, 1, 1, 2, 0, 0],
    ![0, -1, -1, -2, 0, 1],
    ![1, 0, 1, 0, 0, 0],
    ![1, 0, 1, 0, 1, 0],
    ![0, 0, 0, 1, -1, 1],
    ![0, 0, 0, 1, 0, 0],
    ![-1, -1, 0, -1, 0, 0]]

/-- The output factors of the decomposition. -/
def outZ : Fin 14 → Fin 6 → ℤ :=
  ![![2, 0, 0, 0, 0, 0],
    ![0, 2, 0, 0, 0, 0],
    ![0, 0, 2, 0, 0, 0],
    ![0, 0, 0, -1, 0, 1],
    ![2, 2, 0, 1, -1, 1],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 1],
    ![0, 2, 2, 1, -1, 0],
    ![0, -2, -2, -1, 1, 1],
    ![2, 0, 2, 1, -1, -1],
    ![-2, 0, -2, -1, 0, 1],
    ![0, 0, 0, 0, 1, -1],
    ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 1, 0, 0]]

set_option maxHeartbeats 4000000 in
theorem decomp : ∀ a b c, table a b c = ∑ t, leftZ t a * rightZ t b * outZ t c := by
  decide +kernel

theorem main [Invertible (2 : ℂ)] :
    OpenTanuki.bilinearRank (Catalogue.symmetricMatrixJordanProduct 3 ℂ) ≤ 14 := by
  have e : OpenTanuki.bilinearRank (Catalogue.symmetricMatrixJordanProduct 3 ℂ) =
      tensorRank (JordanAlgebrasSymmetricMatrices.tensor 3 ℂ) := algebraRank_structAlg _
  rw [e]
  have : tensorRank (JordanAlgebrasSymmetricMatrices.tensor 3 ℂ) ≤ 14 := tensorRank_le
    { a := fun t i => (leftZ t i : ℂ)
      b := fun t j => (rightZ t j : ℂ)
      c := fun t o => ⅟2 * (outZ t o : ℂ)
      coefficients := fun i j o => by
        rw [tensor_cast, decomp i j o]
        push_cast
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => ?_
        ring }
  exact this

end JordanAlgebrasSymmetricMatrices.R004234