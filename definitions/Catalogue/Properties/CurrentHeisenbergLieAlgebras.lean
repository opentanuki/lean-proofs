import Catalogue.CurrentHeisenbergLieAlgebras
import Catalogue.Properties.Support.Lie

/-! The properties of the current Heisenberg Lie algebras `𝔥_{2m+1}(F) ⊗ F[t]/(t^2)` that the record
O000205 asserts, for every `m` and every field `F`.

* The bracket is a Lie bracket (`isLie`).
* Every product of basis elements is a combination of `z` and `z t`, which bracket to zero with
  every basis element, so every product of three elements vanishes (`isNilpotentAlgebra`), and the
  algebra is a nilpotent Lie algebra (`isNilpotentLie`). -/

namespace Catalogue

open Properties

namespace CurrentHeisenbergLieAlgebras

/-- The bracket of `𝔥_{2m+1}(F) ⊗ F[t]/(t^2)` is a Lie bracket: `[x, x] = 0` and the Jacobi
identity holds. -/
theorem isLie (m : ℕ) (F : Type*) [Field F] : IsLie (CurrentHeisenbergLieAlgebras m F) :=
  isLie_of_leibniz (mul_self m F) (leibniz m F)

/-- Every product of three elements of `𝔥_{2m+1}(F) ⊗ F[t]/(t^2)`, in either bracketing, vanishes,
so the product is nilpotent. -/
theorem isNilpotentAlgebra (m : ℕ) (F : Type*) [Field F] :
    IsNilpotentAlgebra (CurrentHeisenbergLieAlgebras m F) :=
  StructAlg.isNilpotentAlgebra_of_central fun a b c h k l => tensor_central m F a b c h k l

/-- `𝔥_{2m+1}(F) ⊗ F[t]/(t^2)` is a nilpotent Lie algebra. -/
theorem isNilpotentLie (m : ℕ) (F : Type*) [Field F] :
    IsNilpotentLie (CurrentHeisenbergLieAlgebras m F) :=
  (isNilpotentAlgebra m F).isNilpotentLie fun _ _ => rfl

end CurrentHeisenbergLieAlgebras

end Catalogue
