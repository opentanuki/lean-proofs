import Catalogue.ExteriorAlgebras
import Catalogue.Properties.Support.CliffordGeometric

/-! The properties of the exterior algebras `Λ(R^n)` that the record O000126 asserts.

* `Λ(R^n)` is unital, with identity `e_∅` (`isUnital`), and associative (`isAssociative`), over
  every commutative ring.
* `Λ(R^n)` is commutative for `n ≤ 1` (`isCommutative_of_le_one`) and over every commutative ring
  in which `2 = 0` (`isCommutative_of_two_eq_zero`), and it is not commutative for `n ≥ 2` over
  every commutative ring in which `2 ≠ 0` (`not_isCommutative`).
* Over every field `F`, `Λ(F^n)` is local (`isLocal`) and Frobenius (`isFrobenius`).

The structure constants of `Λ(R^n)` are those of the Clifford algebra whose generators all square
to `0` (`ExteriorAlgebras.tensor_eq`), so each property follows from the lemma for these
structure constants in `Catalogue.Properties.Support.CliffordGeometric`. The algebra is local
because the product does not lower the grade `|S|` of a blade `e_S` (`Blade.isLocal_of_weight`),
and it is Frobenius because the coefficient of `e_{1, …, n}` pairs each blade with its
complement to `±1` (`Blade.isFrobenius`). -/

namespace Catalogue

open OpenTanuki Properties

namespace ExteriorAlgebras

/-- `Λ(R^n)` is unital: `e_∅` is a two-sided identity. -/
theorem isUnital (n : ℕ) (R : Type*) [CommRing R] : Properties.IsUnital (ExteriorAlgebras n R) :=
  Blade.isUnital _ tensor_eq

/-- `Λ(R^n)` is associative, over every commutative ring. -/
theorem isAssociative (n : ℕ) (R : Type*) [CommRing R] : IsAssociative (ExteriorAlgebras n R) :=
  Blade.isAssociative _ tensor_eq

/-- `Λ(R^n)` is commutative for `n ≤ 1`, over every commutative ring. -/
theorem isCommutative_of_le_one {n : ℕ} (hn : n ≤ 1) (R : Type*) [CommRing R] :
    IsCommutative (ExteriorAlgebras n R) :=
  Blade.isCommutative_of_le_one _ hn tensor_eq

/-- `Λ(R^n)` is commutative over every commutative ring in which `2 = 0`, such as a ring of
characteristic `2`. -/
theorem isCommutative_of_two_eq_zero (n : ℕ) {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    IsCommutative (ExteriorAlgebras n R) :=
  Blade.isCommutative_of_two_eq_zero _ tensor_eq h2

/-- `Λ(R^n)` is not commutative for `n ≥ 2` over every commutative ring in which `2 ≠ 0`:
`e_1 e_2 = -e_2 e_1`. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬IsCommutative (ExteriorAlgebras n R) :=
  Blade.not_isCommutative _ hn tensor_eq h2

/-- `Λ(F^n)` is local over every field `F`: the blades `e_S` with `S` nonempty span a nilpotent
ideal whose quotient is `F`. -/
theorem isLocal (n : ℕ) (F : Type*) [Field F] : IsLocal (ExteriorAlgebras n F) :=
  Blade.isLocal_of_weight _ _ _ _ (fun k => Blade.grade n k)
    (fun k h => Fin.ext (Blade.eq_zero_of_grade_eq_zero k.2 h))
    (fun i j k h => Blade.grade_add_le_of_tensor_ne_zero (R := F) i j k (by rwa [← tensor_eq]))

/-- `Λ(F^n)` is Frobenius over every field `F`: the coefficient of `e_{1, …, n}` is a linear form
`φ` for which `(a, b) ↦ φ(ab)` is nondegenerate. -/
theorem isFrobenius (n : ℕ) (F : Type*) [Field F] : IsFrobenius F (ExteriorAlgebras n F) :=
  Blade.isFrobenius _ tensor_eq

end ExteriorAlgebras

end Catalogue
