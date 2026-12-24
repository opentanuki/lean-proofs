import Catalogue.IncidenceAlgebrasPreorders
import Catalogue.Properties.Support.Nonassociative

/-! The properties of the incidence algebras `I(P, F)` of finite preorders that the record O000285
asserts, for every finite preorder `P` and every field `F`.

* `I(P, F)` is associative (`isAssociative`), since it is a subalgebra of the matrix algebra.
* `I(P, F)` is unital (`isUnital`), since the identity matrix lies in it, the preorder being
  reflexive. -/

namespace Catalogue.IncidenceAlgebrasPreorders

open Properties

variable (N : ℕ) (P : Fin N → Fin N → Prop) [DecidableRel P] (hrefl : ∀ i, P i i)
  (htrans : ∀ i j k, P i j → P j k → P i k) (F : Type*) [Field F]

/-- For every finite preorder `P` and every field `F`, the incidence algebra `I(P, F)` is
associative. -/
theorem isAssociative : IsAssociative (IncidenceAlgebrasPreorders N P hrefl htrans F) :=
  isAssociative_iff.2 mul_assoc

/-- For every finite preorder `P` and every field `F`, the incidence algebra `I(P, F)` is unital,
with the identity matrix as identity. -/
theorem isUnital : Properties.IsUnital (IncidenceAlgebrasPreorders N P hrefl htrans F) :=
  ⟨⟨1, fun x => ⟨one_mul x, mul_one x⟩⟩⟩

end Catalogue.IncidenceAlgebrasPreorders
