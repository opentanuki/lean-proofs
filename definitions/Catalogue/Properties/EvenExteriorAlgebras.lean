import Catalogue.EvenExteriorAlgebras
import Catalogue.Properties.Support.CliffordGeometric

/-! The properties of the even exterior algebras `Λ^even(R^n)` that the record O000129 asserts.

* `Λ^even(R^n)` is unital, with identity `e_∅` (`isUnital`), associative (`isAssociative`), and
  commutative (`isCommutative`), over every commutative ring and for every `n`.
* Over every field `F`, `Λ^even(F^n)` is local (`isLocal`).

The structure constants of `Λ^even(R^n)` are those of the even subalgebra of the Clifford algebra
whose generators all square to `0` (`EvenExteriorAlgebras.tensor_eq`), so each property follows
from the lemma for these structure constants in
`Catalogue.Properties.Support.CliffordGeometric`. Blades of even grade without a common generator
commute, since `N(S, T) + N(T, S) = |S| |T|` is even, and blades with a common generator multiply
to `0` (`Blade.isCommutative_evenExterior`). The algebra is local because the product does not
lower the grade `|S|` of a blade `e_S` (`Blade.isLocal_of_weight`). -/

namespace Catalogue

open OpenTanuki Properties

namespace EvenExteriorAlgebras

/-- `Λ^even(R^n)` is unital: `e_∅` is a two-sided identity. -/
theorem isUnital (n : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (EvenExteriorAlgebras n R) :=
  Blade.isUnital_even _ tensor_eq

/-- `Λ^even(R^n)` is associative, over every commutative ring. -/
theorem isAssociative (n : ℕ) (R : Type*) [CommRing R] :
    IsAssociative (EvenExteriorAlgebras n R) :=
  Blade.isAssociative_even _ tensor_eq

/-- `Λ^even(R^n)` is commutative, over every commutative ring. -/
theorem isCommutative (n : ℕ) (R : Type*) [CommRing R] :
    IsCommutative (EvenExteriorAlgebras n R) :=
  Blade.isCommutative_evenExterior tensor_eq

/-- `Λ^even(F^n)` is local over every field `F`: the blades `e_S` with `S` nonempty span a
nilpotent ideal whose quotient is `F`. -/
theorem isLocal (n : ℕ) (F : Type*) [Field F] : IsLocal (EvenExteriorAlgebras n F) :=
  Blade.isLocal_of_weight _ _ _ _ (fun k => Blade.grade n (Blade.even n k))
    (fun k h => Blade.eq_evenUnitIndex_of_grade_eq_zero k h)
    (fun i j k h => Blade.grade_add_le_of_evenTensor_ne_zero (R := F) i j k
      (by rwa [← tensor_eq]))

end EvenExteriorAlgebras

end Catalogue
