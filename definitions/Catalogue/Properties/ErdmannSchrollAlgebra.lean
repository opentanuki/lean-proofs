import Catalogue.ErdmannSchrollAlgebra
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the Erdmann-Schroll algebra, the basic algebra of the Hecke algebra of `S_4`
at `q = -1`, that the record O000270 asserts, and its commutativity.

* The algebra is associative (`isAssociative`) and unital, with identity `e_1 + e_2`
  (`isUnital`), over every field `F`.
* It is not commutative (`not_isCommutative`): `e_1 α = α` while `α e_1 = 0`. -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal

namespace ErdmannSchrollAlgebra

/-- The Erdmann-Schroll algebra is associative over every field `F`. -/
theorem isAssociative (F : Type*) [Field F] : IsAssociative (ErdmannSchrollAlgebra F) :=
  isAssociative_ring

/-- The Erdmann-Schroll algebra is unital, with identity `e_1 + e_2`, over every field `F`. -/
theorem isUnital (F : Type*) [Field F] : Properties.IsUnital (ErdmannSchrollAlgebra F) :=
  isUnital_ring

/-- The Erdmann-Schroll algebra is not commutative over any field `F`: `e_1 α = α` while
`α e_1 = 0`. -/
theorem not_isCommutative (F : Type*) [Field F] : ¬IsCommutative (ErdmannSchrollAlgebra F) :=
  not_isCommutative_of_tensor (i := 0) (j := 2) (k := 2) (by
    have h1 : product 0 2 = some 2 := by decide
    have h2 : product 2 0 ≠ some 2 := by decide
    simp only [tensor, relTensor, h1, h2, ite_true, ite_false]
    exact one_ne_zero)

end ErdmannSchrollAlgebra

end Catalogue
