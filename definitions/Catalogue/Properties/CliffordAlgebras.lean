import Catalogue.CliffordAlgebras
import Catalogue.Properties.Support.CliffordGeometric

/-! The properties of the Clifford algebras `Cl_{p,q}(R)` that the record O000127 asserts.

* `Cl_{p,q}(R)` is unital, with identity `e_∅` (`isUnital`), and associative (`isAssociative`),
  over every commutative ring.
* `Cl_{p,q}(R)` is commutative over every commutative ring in which `2 = 0`
  (`isCommutative_of_two_eq_zero`), and it is not commutative for `p + q ≥ 2` over every
  commutative ring in which `2 ≠ 0` (`not_isCommutative`).
* `Cl_{p,q}(F)` is simple when `p + q` is even, in particular when `p = q`, over every field `F`
  in which `2 ≠ 0` (`isSimple`).
* `Cl_{p,q}(F)` is Frobenius over every field `F` (`isFrobenius`), a property that the record
  does not yet state.

The structure constants of `Cl_{p,q}(R)` are those of the Clifford algebra whose generators square
to `1` and `-1` (`CliffordAlgebras.tensor_eq_blade`), so each property follows from the lemma for
these structure constants in `Catalogue.Properties.Support.CliffordGeometric`. For simplicity,
conjugation by a generator `e_i` multiplies each blade `e_S` by `±1`, with a sign
`(-1)^(|S| + [i ∈ S])` that tells blades apart when the number of generators is even, so a
nonzero two-sided ideal contains a nonzero multiple of a single blade, which is a unit
(`Blade.isSimple_of_even`). The coefficient of the pseudoscalar `e_{1, …, p+q}` pairs each blade
with its complement to `±1`, which makes the algebra Frobenius (`Blade.isFrobenius`). -/

namespace Catalogue

open OpenTanuki Properties

namespace CliffordAlgebras

/-- `Cl_{p,q}(R)` is unital: `e_∅` is a two-sided identity. -/
theorem isUnital (p q : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (CliffordAlgebras p q R) :=
  Blade.isUnital _ tensor_eq_blade

/-- `Cl_{p,q}(R)` is associative, over every commutative ring. -/
theorem isAssociative (p q : ℕ) (R : Type*) [CommRing R] :
    IsAssociative (CliffordAlgebras p q R) :=
  Blade.isAssociative _ tensor_eq_blade

/-- `Cl_{p,q}(R)` is commutative over every commutative ring in which `2 = 0`, such as a ring of
characteristic `2`. -/
theorem isCommutative_of_two_eq_zero (p q : ℕ) {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    IsCommutative (CliffordAlgebras p q R) :=
  Blade.isCommutative_of_two_eq_zero _ tensor_eq_blade h2

/-- `Cl_{p,q}(R)` is not commutative for `p + q ≥ 2` over every commutative ring in which `2 ≠ 0`:
`e_1 e_2 = -e_2 e_1`. -/
theorem not_isCommutative {p q : ℕ} (hpq : 2 ≤ p + q) {R : Type*} [CommRing R]
    (h2 : (2 : R) ≠ 0) : ¬IsCommutative (CliffordAlgebras p q R) :=
  Blade.not_isCommutative _ hpq tensor_eq_blade h2

/-- `Cl_{p,q}(F)` is simple when `p + q` is even, in particular when `p = q`, over every field `F`
in which `2 ≠ 0`. -/
theorem isSimple {p q : ℕ} (hpq : Even (p + q)) (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    IsSimple (CliffordAlgebras p q F) :=
  Blade.isSimple_of_even _ (fun i => by split_ifs <;> simp) hpq h2 tensor_eq_blade

/-- `Cl_{p,q}(F)` is Frobenius over every field `F`: the coefficient of the pseudoscalar
`e_{1, …, p+q}` is a linear form `φ` for which `(a, b) ↦ φ(ab)` is nondegenerate. -/
theorem isFrobenius (p q : ℕ) (F : Type*) [Field F] : IsFrobenius F (CliffordAlgebras p q F) :=
  Blade.isFrobenius _ tensor_eq_blade

end CliffordAlgebras

end Catalogue
