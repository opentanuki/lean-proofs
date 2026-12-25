import OpenTanuki.Algebra.NaiveBounds
import Catalogue.TwoStepNilpotentAlgebrasOneDimensionalSquare

/-! Over every field `F`, the commutator `x y - y x` of the two-step nilpotent algebra `N(B)` of
dimension `d` over `F` has tensor rank at most `d²`: one product for each pair of basis elements of
the algebra, which has dimension `d`. -/

namespace TwoStepNilpotentAlgebrasOneDimensionalSquare.R008071

open OpenTanuki Catalogue Module

/-- Over every field `F`, the commutator `x y - y x` of the two-step nilpotent algebra `N(B)` of
dimension `d` over `F` has tensor rank at most `d²`. -/
theorem main (d : ℕ) (F : Type*) [Field F] (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F) :
    bilinearRank (twoStepNilpotentCommutator d F B) ≤ d * d := by
  have h := bilinearRank_le_finrank_mul_finrank (twoStepNilpotentCommutator d F B)
  rw [finrank_eq_of_basis (Catalogue.TwoStepNilpotentAlgebrasOneDimensionalSquare.basis d F B)] at h
  exact h

end TwoStepNilpotentAlgebrasOneDimensionalSquare.R008071
