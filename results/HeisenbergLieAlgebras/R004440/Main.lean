import Catalogue.HeisenbergLieAlgebras
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.DiagonalMinor
import Mathlib.Basic.Complex.Basic

/-! The bracket of the Heisenberg Lie algebra `𝔥_{2m+1}` has border rank `2m` over `ℂ`: its
only nonzero brackets of basis elements are `[x_i, y_i] = z` and `[y_i, x_i] = -z`, one term
each, and they give a diagonal minor of size `2m` in the first flattening. -/

namespace HeisenbergLieAlgebras.R004440
open OpenTanuki Catalogue

/-- The partner index: `x_i ↦ y_i` and `y_i ↦ x_i`. -/
def partner (m : ℕ) (t : Fin (2 * m)) : Fin (2 * m + 1) :=
  ⟨if (t : ℕ) < m then t + m else t - m, by have := t.isLt; split_ifs <;> omega⟩

/-- The sign of the bracket of the basis element `t` with its partner. -/
def sgn (m : ℕ) (t : Fin (2 * m)) : ℂ := if (t : ℕ) < m then 1 else -1

/-- One term for each nonzero bracket of basis elements. -/
def decomp (m : ℕ) : Decomposition (HeisenbergLieAlgebras.tensor m ℂ) (2 * m) where
  a t i := if (i : ℕ) = t then 1 else 0
  b t j := if j = partner m t then 1 else 0
  c t o := if (o : ℕ) = 2 * m then sgn m t else 0
  coefficients i j o := by
    simp only [HeisenbergLieAlgebras.tensor]
    by_cases hi : (i : ℕ) < 2 * m
    · rw [Finset.sum_eq_single ⟨i, hi⟩]
      · simp only [partner, sgn, Fin.ext_iff, mul_ite, mul_one, mul_zero]
        split_ifs <;> first | rfl | (exfalso; omega) | norm_num
      · intro t _ ht
        have : (i : ℕ) ≠ t := fun h => ht (Fin.ext h.symm)
        simp [this]
      · simp
    · rw [Finset.sum_eq_zero]
      · split_ifs <;> first | rfl | (exfalso; omega)
      · intro t _
        have : (i : ℕ) ≠ t := by omega
        simp [this]

theorem main (m : ℕ) :
    OpenTanuki.bilinearBorderRank (Catalogue.heisenbergLieBracket m ℂ) = (2 * m) := by
  refine (OpenTanuki.Phase1.bilinearBorderRank_structAlg _).trans ?_
  apply le_antisymm (borderRank_le_of_decomposition (decomp m))
  refine le_borderRank_of_diagonal_first _ (fun t => ⟨t, by omega⟩)
    (fun t => (partner m t, ⟨2 * m, by omega⟩)) (sgn m) (fun t => by unfold sgn; split_ifs <;> norm_num)
    fun t t' => ?_
  have := t.isLt
  have := t'.isLt
  simp only [HeisenbergLieAlgebras.tensor, partner, sgn, Fin.ext_iff, true_and]
  split_ifs <;> first | rfl | (exfalso; omega)

end HeisenbergLieAlgebras.R004440