import Catalogue.HeisenbergLieAlgebras
import Catalogue.Properties.Support.Lie

/-! The properties of the Heisenberg Lie algebras `𝔥_{2m+1}(F)` that the record O000204 asserts,
for every `m` and every field `F`.

* The bracket is a Lie bracket (`isLie`), and it is alternating (`isAnticommutative`).
* Every product of basis elements is a multiple of `z`, which brackets to zero with every basis
  element, so every product of three elements vanishes (`isNilpotentAlgebra`). Hence `𝔥_{2m+1}(F)`
  is a nilpotent Lie algebra (`isNilpotentLie`), and its product is associative
  (`isAssociative`), since `(xy)w` and `x(yw)` are both zero. -/

namespace Catalogue

open Properties

namespace HeisenbergLieAlgebras

/-- The bracket of `𝔥_{2m+1}(F)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie (m : ℕ) (F : Type*) [Field F] : IsLie (HeisenbergLieAlgebras m F) :=
  isLie_of_leibniz (mul_self m F) (leibniz m F)

/-- The bracket of `𝔥_{2m+1}(F)` is alternating: `[x, x] = 0`. -/
theorem isAnticommutative (m : ℕ) (F : Type*) [Field F] :
    IsAnticommutative (HeisenbergLieAlgebras m F) :=
  mul_self m F

/-- Every product of three elements of `𝔥_{2m+1}(F)`, in either bracketing, vanishes, so the
product is nilpotent. -/
theorem isNilpotentAlgebra (m : ℕ) (F : Type*) [Field F] :
    IsNilpotentAlgebra (HeisenbergLieAlgebras m F) :=
  StructAlg.isNilpotentAlgebra_of_central fun a b c h k l => tensor_central m F a b c h k l

/-- `𝔥_{2m+1}(F)` is a nilpotent Lie algebra. -/
theorem isNilpotentLie (m : ℕ) (F : Type*) [Field F] :
    IsNilpotentLie (HeisenbergLieAlgebras m F) :=
  (isNilpotentAlgebra m F).isNilpotentLie fun _ _ => rfl

/-- The product of `𝔥_{2m+1}(F)` is associative, since `(xy)w = 0 = x(yw)`. -/
theorem isAssociative (m : ℕ) (F : Type*) [Field F] : IsAssociative (HeisenbergLieAlgebras m F) :=
  isAssociative_iff.2 fun x y w => by rw [mul_mul, mul_mul']

end HeisenbergLieAlgebras

end Catalogue
