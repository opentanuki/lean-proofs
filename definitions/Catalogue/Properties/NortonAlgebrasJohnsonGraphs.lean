import Catalogue.NortonAlgebrasJohnsonGraphs
import Catalogue.Properties.Support.Nonassociative

/-! The property of the Norton algebras `N(J(n, 2), V_2)` that the record O000224 asserts: the
algebra is commutative over every field of characteristic zero (`isCommutative`), since the
Norton product `f ⋆ g = π(f ∘ g)` projects the entrywise product, which is commutative. -/

namespace Catalogue.NortonAlgebrasJohnsonGraphs

open Properties

/-- For every `n` and every field `F` of characteristic zero, the Norton algebra `N(J(n, 2), V_2)`
is commutative. -/
theorem isCommutative (n : ℕ) (F : Type*) [Field F] [CharZero F] :
    IsCommutative (NortonAlgebrasJohnsonGraphs n F) :=
  StructAlg.isCommutative_iff_tensor.2 fun a b c => by
    simp only [tensor, mul_comm (extend n (Pi.single a (1 : F)) _ _)]

end Catalogue.NortonAlgebrasJohnsonGraphs
