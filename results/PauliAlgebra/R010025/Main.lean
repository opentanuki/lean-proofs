import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.PauliAlgebra
import OpenTanuki.Algebra.NaiveBounds

/-! Over every field, the product of the Pauli algebra `Cl_{3,0}` has tensor rank at least `8`. The
algebra is associative with an identity and has dimension `8`, so every element is a product with
the identity and the values of the product span the algebra. -/

namespace PauliAlgebra.R010025

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the product of the Pauli algebra `Cl_{3,0}` over `F` has tensor rank at
least `8`, the dimension of the algebra. -/
theorem main (F : Type*) [Field F] :
    8 ≤ bilinearRank (pauliAlgebraProduct F) := by
  have h := finrank_le_algebraRank F (PauliAlgebra F)
  rw [finrank_eq_of_basis (PauliAlgebra.basis F)] at h
  exact h

end PauliAlgebra.R010025
