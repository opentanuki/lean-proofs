import Catalogue.FreeMonoidAlgebras
import Catalogue.FreeSemigroupAlgebras

/-! Checks of the definitions of the free monoids, the free semigroups, and their algebras against
the records O000633, O000634, O000635, and O000636: concatenation of words, the empty word as
identity, lengths, and products of basis words. -/

namespace Catalogue.Tests.FreeMonoidAlgebras

open Catalogue

/-- In `X_2^*` the product of `x_1x_2` and `x_2` is `x_1x_2x_2`. -/
example : FreeMonoid.toList (FreeMonoid.ofList [0, 1] * FreeMonoid.ofList [1] : FreeMonoids 2) =
    [0, 1, 1] := by
  decide

/-- The words `x_1x_2` and `x_2x_1` of `X_2^*` are different. -/
example : FreeMonoid.toList (FreeMonoid.of 0 * FreeMonoid.of 1 : FreeMonoids 2) ≠
    FreeMonoid.toList (FreeMonoid.of 1 * FreeMonoid.of 0 : FreeMonoids 2) := by
  decide

/-- In `X_2^+` the product of `x_1` and `x_2x_1` is the word `x_1x_2x_1` of length three. -/
example : (FreeSemigroup.of 0 * (FreeSemigroup.of 1 * FreeSemigroup.of 0) : FreeSemigroups 2) =
    ⟨0, [1, 0]⟩ ∧ (FreeSemigroup.of 0 * (FreeSemigroup.of 1 * FreeSemigroup.of 0) :
      FreeSemigroups 2).length = 3 := by
  decide

/-- In `ℤ⟨X_2⟩` the basis word of the empty word is the identity. -/
example : FreeMonoidAlgebras.basis 2 ℤ 1 = 1 := by
  simp [FreeMonoidAlgebras.basis, MonoidAlgebra.one_def]

end Catalogue.Tests.FreeMonoidAlgebras
