import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.TaftAlgebras

/-! Over every field `F`, multiplication in the Taft algebra `T_n(ζ)` over `F` has tensor rank at
least `n * n`. The algebra is unital of dimension `n²`, so every element is the product of the
identity with itself, and the values of multiplication span the whole algebra. -/

namespace TaftAlgebras.R008058

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the Taft algebra `T_n(ζ)` over `F` has tensor rank at
least `n * n`. -/
theorem main (n : ℕ) (F : Type*) [Field F] (ζ : F) (hζ : IsPrimitiveRoot ζ n) :
    n * n ≤ bilinearRank (taftMultiplication n F ζ hζ) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (Catalogue.TaftAlgebras.isUnital n F ζ hζ)
  rw [finrank_eq_of_basis (Catalogue.TaftAlgebras.basis n F ζ hζ)] at h
  exact h

end TaftAlgebras.R008058
