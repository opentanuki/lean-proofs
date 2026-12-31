import Catalogue.Maps.UpperTriangularTimesDiagonalPlusSkewMatrixMultiplication
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.StructuredMatrixProducts
import OpenTanuki.Catalogue.BilinearCounts

/-! Over every field, each of the `25` outputs of the product of an upper triangular and a
diagonal-plus-skew `5 × 5` matrix has a monomial with coefficient `±1` that no other output has. The
outputs are therefore linearly independent, and every straight-line program for them uses at least
`25` operations. -/

namespace StructuredMatrixProducts.R013617
open OpenTanuki Catalogue

/-- The structured product over a ring at given indices is the cast of the integer one. -/
theorem sp_apply_cast {F : Type} [CommRing F] (s t : MatrixShape) (n m p : ℕ) (a : Fin (s.dim n m))
    (b : Fin (t.dim m p)) (o : Fin (n * p)) :
    structuredProduct (R := F) s t n m p a b o = ((structuredProduct (R := ℤ) s t n m p a b o : ℤ) : F) := by
  simp [structuredProduct]

/-- The entry of the integer structured product at natural-number indices, through the
reindexing of the first two modes, and zero outside its format. -/
def spEntry (s t : MatrixShape) (n m p : ℕ) {N₁ N₂ : ℕ} (h₁ : s.dim n m = N₁) (h₂ : t.dim m p = N₂)
    (x y z : ℕ) : ℤ :=
  if h : x < N₁ ∧ y < N₂ ∧ z < n * p then
    structuredProduct (R := ℤ) s t n m p (Fin.cast h₁.symm ⟨x, h.1⟩) (Fin.cast h₂.symm ⟨y, h.2.1⟩)
      ⟨z, h.2.2⟩
  else 0

/-- Over every field, `d` outputs of a structured product that each have a monomial with
coefficient `±1` absent from the other selected outputs need `d` operations. -/
theorem le_totalComplexity_sp (F : Type) [Field F] (s t : MatrixShape) (n m p : ℕ) {N₁ N₂ : ℕ}
    (h₁ : s.dim n m = N₁) (h₂ : t.dim m p = N₂) {d : ℕ} (sel i j : Fin d → ℕ)
    (hz : ∀ a b, a ≠ b → spEntry s t n m p h₁ h₂ (i a) (j a) (sel b) = 0)
    (hu : ∀ a, spEntry s t n m p h₁ h₂ (i a) (j a) (sel a) = 1 ∨
      spEntry s t n m p h₁ h₂ (i a) (j a) (sel a) = -1) :
    d ≤ StraightLine.totalComplexity (Tensor.bilinearPolynomial (fun a b o =>
      structuredProduct (R := F) s t n m p (Fin.cast h₁.symm a) (Fin.cast h₂.symm b) o :
        Tensor N₁ N₂ (n * p) F)) := by
  have hr (a : Fin d) : i a < N₁ ∧ j a < N₂ ∧ sel a < n * p := by
    by_contra h
    have h' := hu a
    simp only [spEntry, h, dite_false] at h'
    omega
  let i' (a : Fin d) : Fin N₁ := ⟨i a, (hr a).1⟩
  let j' (a : Fin d) : Fin N₂ := ⟨j a, (hr a).2.1⟩
  let s' (a : Fin d) : Fin (n * p) := ⟨sel a, (hr a).2.2⟩
  have he (a b : Fin d) : structuredProduct (R := F) s t n m p (Fin.cast h₁.symm (i' a))
      (Fin.cast h₂.symm (j' a)) (s' b) = ((spEntry s t n m p h₁ h₂ (i a) (j a) (sel b) : ℤ) : F) := by
    have hc : i a < N₁ ∧ j a < N₂ ∧ sel b < n * p := ⟨(hr a).1, (hr a).2.1, (hr b).2.2⟩
    rw [sp_apply_cast]
    simp only [spEntry, hc, and_self, ↓reduceDIte]
    rfl
  refine Tensor.le_totalComplexity_of_linearIndependent _ s'
    (Tensor.linearIndependent_bilinearPolynomial _ s' i' j' (fun a b hab => ?_) fun a => ?_)
  · rw [he, hz a b hab, Int.cast_zero]
  · rw [he]
    rcases hu a with h | h <;> rw [h] <;> simp

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    25 ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials (Catalogue.upperTriangularTimesDiagonalPlusSkewMatrixMultiplication R 5)) := by
  have _ := hcard
  rw [coordinatePolynomials_eq_bilinearPolynomial, bilinearTensor_upperTriangularTimesDiagonalPlusSkewMatrixMultiplication]
  exact le_totalComplexity_sp R .upper .diagSkew 5 5 5 (MatrixShape.dim_upper 5) (MatrixShape.dim_diagSkew 5)
    ![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24]
    ![0, 0, 0, 0, 0, 5, 5, 5, 5, 5, 9, 9, 9, 9, 9, 12, 12, 12, 12, 12, 14, 14, 14, 14, 14]
    ![0, 1, 2, 3, 4, 1, 5, 6, 7, 8, 2, 6, 9, 10, 11, 3, 7, 10, 12, 13, 4, 8, 11, 13, 14]
    (by decide +kernel) (by decide +kernel)

end StructuredMatrixProducts.R013617