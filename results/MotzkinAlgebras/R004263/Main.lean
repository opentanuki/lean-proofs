import Catalogue.MotzkinAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Complex.Basic
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.StructuredMatMul

/-! Multiplication in the Motzkin algebra `M_2(1)` has tensor rank at most `16`. With `z` the diagram without edges, the differences `d - z` for the four diagrams `d` with one through strand are matrix units of an ideal `M_2(ℂ)`, and the complement is a five-dimensional algebra `B` spanned by two idempotents `f`, `g`, elements `p ∈ fBg`, `q ∈ gBf` and `qp`, with `pq = 0`; Strassen's seven products and nine products for `B` give the bound. -/

namespace MotzkinAlgebras.R004263
open OpenTanuki Catalogue SparseDecomposition

theorem h9 : motzkinNumber (2 * 2) = 9 := by decide +kernel

/-- The basis index `i < 9` of `M_2(1)`. -/
def ix (i : ℕ) (h : i < 9 := by decide) : Fin (motzkinNumber (2 * 2)) :=
  ⟨i, h9 ▸ h⟩

/-- The structure constants of `M_2(1)` as an integer table: with loop parameter `1`, the product
of two diagrams is the stacked diagram. -/
def Tz : Tensor (motzkinNumber (2 * 2)) (motzkinNumber (2 * 2))
    (motzkinNumber (2 * 2)) ℤ := fun a b c =>
  if MotzkinAlgebras.stack 2 (MotzkinAlgebras.diagram 2 a) (MotzkinAlgebras.diagram 2 b) =
    MotzkinAlgebras.diagram 2 c then 1 else 0

/-- Sixteen products for `M_2(1) ≅ M_2(ℂ) × B`: Strassen's seven on the matrix units
`d - z` of the diagrams `d` with one through strand (`z` the diagram with no edges), and nine on
the five-dimensional factor `B`. -/
def terms : List (Term (motzkinNumber (2 * 2)) (motzkinNumber (2 * 2))
    (motzkinNumber (2 * 2)) ℤ) := [
  ⟨[(ix 0, 2), (ix 1, 1), (ix 6, 1)], [(ix 0, 2), (ix 1, 1), (ix 6, 1)], [(ix 1, 1), (ix 6, 1), (ix 8, -2)]⟩,
  ⟨[(ix 0, 1), (ix 5, 1), (ix 6, 1)], [(ix 0, 1), (ix 1, 1)], [(ix 5, 1), (ix 6, -1)]⟩,
  ⟨[(ix 0, 1), (ix 1, 1)], [(ix 0, -1), (ix 2, 1), (ix 6, -1)], [(ix 2, 1), (ix 6, 1), (ix 8, -2)]⟩,
  ⟨[(ix 0, 1), (ix 6, 1)], [(ix 0, -1), (ix 1, -1), (ix 5, 1)], [(ix 1, 1), (ix 5, 1), (ix 8, -2)]⟩,
  ⟨[(ix 0, 1), (ix 1, 1), (ix 2, 1)], [(ix 0, 1), (ix 6, 1)], [(ix 1, -1), (ix 2, 1)]⟩,
  ⟨[(ix 0, -1), (ix 1, -1), (ix 5, 1)], [(ix 0, 1), (ix 1, 1), (ix 2, 1)], [(ix 6, 1), (ix 8, -1)]⟩,
  ⟨[(ix 0, -1), (ix 2, 1), (ix 6, -1)], [(ix 0, 1), (ix 5, 1), (ix 6, 1)], [(ix 1, 1), (ix 8, -1)]⟩,
  ⟨[(ix 0, 1), (ix 1, 1), (ix 2, 1), (ix 3, 1), (ix 4, 1), (ix 5, 1), (ix 6, 1), (ix 7, 1), (ix 8, 1)], [(ix 0, 1), (ix 1, 1), (ix 2, 1), (ix 3, 1), (ix 4, 1), (ix 5, 1), (ix 6, 1), (ix 7, 1), (ix 8, 1)], [(ix 8, 1)]⟩,
  ⟨[(ix 0, 1)], [(ix 0, 1)], [(ix 0, 1), (ix 1, -1), (ix 6, -1), (ix 8, 1)]⟩,
  ⟨[(ix 0, 1), (ix 1, 1), (ix 2, 1), (ix 3, 1), (ix 4, 1), (ix 5, 1), (ix 6, 1), (ix 7, 1), (ix 8, 1)], [(ix 3, 1), (ix 7, 1)], [(ix 7, 1), (ix 8, -1)]⟩,
  ⟨[(ix 3, 1), (ix 7, 1)], [(ix 0, 1)], [(ix 7, 1), (ix 8, -1)]⟩,
  ⟨[(ix 0, 1)], [(ix 3, 1), (ix 4, 1)], [(ix 4, 1), (ix 8, -1)]⟩,
  ⟨[(ix 3, 1), (ix 4, 1)], [(ix 0, 1), (ix 1, 1), (ix 2, 1), (ix 3, 1), (ix 4, 1), (ix 5, 1), (ix 6, 1), (ix 7, 1), (ix 8, 1)], [(ix 4, 1), (ix 8, -1)]⟩,
  ⟨[(ix 0, 1)], [(ix 3, 1)], [(ix 3, 1), (ix 4, -1), (ix 7, -1), (ix 8, 1)]⟩,
  ⟨[(ix 3, 1)], [(ix 0, 1)], [(ix 3, 1), (ix 4, -1), (ix 7, -1), (ix 8, 1)]⟩,
  ⟨[(ix 3, 1), (ix 4, 1)], [(ix 3, 1), (ix 7, 1)], [(ix 3, 1), (ix 4, -1), (ix 7, -1), (ix 8, 1)]⟩
]

theorem checked : check terms (StructuredMatMul.denseSlices fun i j o => 1 * Tz i j o) = true := by
  decide +kernel

theorem length_terms : terms.length = 16 := by
  decide +kernel

theorem tensor_cast : MotzkinAlgebras.tensor 2 ℂ (1 : ℂ) = fun a b c => (Tz a b c : ℂ) := by
  funext a b c
  simp only [MotzkinAlgebras.tensor, Tz, one_pow]
  split_ifs <;> simp

theorem rank_le : OpenTanuki.bilinearRank (Catalogue.motzkinMultiplication 2 ℂ (1 : ℂ)) ≤ 16 := by
  have h := StructuredMatMul.tensorRank_le_of_check Tz 1 terms checked ℂ (by simp)
  rw [length_terms, ← tensor_cast] at h
  exact (Phase1.algebraRank_structAlg _).trans_le h

theorem main  :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.motzkinMultiplication 2 ℂ (1 : ℂ))) ≤ 16 := by
  exact (quadraticComplexity_bilinearPolynomials_le_bilinearRank _).trans rank_le

end MotzkinAlgebras.R004263