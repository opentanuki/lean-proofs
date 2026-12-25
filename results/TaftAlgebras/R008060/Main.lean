import OpenTanuki.Algebra.NaiveBounds
import Catalogue.TaftAlgebras

/-! Over every field `F`, the commutator `x y - y x` of the Taft algebra `T_n(ζ)` over `F` has
tensor rank at most `n⁴`: one product for each pair of basis elements of the algebra, which has
dimension `n²`. -/

namespace TaftAlgebras.R008060

open OpenTanuki Catalogue Module

/-- Over every field `F`, the commutator `x y - y x` of the Taft algebra `T_n(ζ)` over `F` has
tensor rank at most `n⁴`. -/
theorem main (n : ℕ) (F : Type*) [Field F] (ζ : F) (hζ : IsPrimitiveRoot ζ n) :
    bilinearRank (taftCommutator n F ζ hζ) ≤ (n * n) * (n * n) := by
  have h := bilinearRank_le_finrank_mul_finrank (taftCommutator n F ζ hζ)
  rw [finrank_eq_of_basis (Catalogue.TaftAlgebras.basis n F ζ hζ)] at h
  exact h

end TaftAlgebras.R008060
