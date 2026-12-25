import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.NortonSakumaAlgebra3a

/-! Over every field of characteristic zero, multiplication in the Norton-Sakuma algebra `3A` has
tensor rank at least its dimension four. The algebra is unital, so the products with the identity
already give every element, and the values of the product span the whole algebra; no associativity
is used. -/

namespace NortonSakumaAlgebra3a.R007016

open OpenTanuki Catalogue Module

/-- Over every field of characteristic zero, multiplication in the Norton-Sakuma algebra `3A` has
tensor rank at least `4`: the Norton-Sakuma algebra `3A` is unital of dimension four, so every
element is the product of the identity with itself. -/
theorem main (F : Type*) [Field F] [CharZero F] :
    4 ≤ bilinearRank (nortonSakuma3aMultiplication F) := by
  have h := finrank_le_algebraRank_of_isUnital (F := F) (NortonSakumaAlgebra3a.isUnital F)
  rw [finrank_eq_of_basis (NortonSakumaAlgebra3a.basis F)] at h
  exact h

end NortonSakumaAlgebra3a.R007016
