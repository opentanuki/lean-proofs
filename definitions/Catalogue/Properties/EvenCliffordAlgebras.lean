import Catalogue.EvenCliffordAlgebras
import Catalogue.Properties.Support.CliffordGeometric

/-! The properties of the even Clifford algebras `Cl⁺_{p,q,r}(R)` that the record O000341
asserts.

* `Cl⁺_{p,q,r}(R)` is unital, with identity `e_∅` (`isUnital`), and associative
  (`isAssociative`), over every commutative ring.
* `Cl⁺_{p,q,r}(R)` is commutative over every commutative ring in which `2 = 0`
  (`isCommutative_of_two_eq_zero`), and it is not commutative for `p + q ≥ 1` and
  `p + q + r ≥ 3` over every commutative ring in which `2 ≠ 0` (`not_isCommutative`).

The structure constants of `Cl⁺_{p,q,r}(R)` are those of the even subalgebra of the Clifford
algebra whose generators square to `0`, `1`, and `-1` (`EvenCliffordAlgebras.tensor_eq`), so each
property follows from the lemma for these structure constants in
`Catalogue.Properties.Support.CliffordGeometric`. For noncommutativity, the last generator `e_g`,
`g = p + q + r`, squares to `±1` when `p + q ≥ 1`, and `e_{1,g}` and `e_{2,g}` anticommute
(`Blade.not_isCommutative_even`). -/

namespace Catalogue

open OpenTanuki Properties

namespace EvenCliffordAlgebras

/-- `Cl⁺_{p,q,r}(R)` is unital: `e_∅` is a two-sided identity. -/
theorem isUnital (p q r : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (EvenCliffordAlgebras p q r R) :=
  Blade.isUnital_even _ tensor_eq

/-- `Cl⁺_{p,q,r}(R)` is associative, over every commutative ring. -/
theorem isAssociative (p q r : ℕ) (R : Type*) [CommRing R] :
    IsAssociative (EvenCliffordAlgebras p q r R) :=
  Blade.isAssociative_even _ tensor_eq

/-- `Cl⁺_{p,q,r}(R)` is commutative over every commutative ring in which `2 = 0`, such as a ring
of characteristic `2`. -/
theorem isCommutative_of_two_eq_zero (p q r : ℕ) {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    IsCommutative (EvenCliffordAlgebras p q r R) :=
  Blade.isCommutative_even_of_two_eq_zero _ tensor_eq h2

/-- `Cl⁺_{p,q,r}(R)` is not commutative for `p + q ≥ 1` and `p + q + r ≥ 3` over every
commutative ring in which `2 ≠ 0`: the last generator `e_g` squares to `±1`, and `e_{1,g}` and
`e_{2,g}` anticommute. -/
theorem not_isCommutative {p q r : ℕ} (hpq : 1 ≤ p + q) (hpqr : 3 ≤ p + q + r) {R : Type*}
    [CommRing R] (h2 : (2 : R) ≠ 0) : ¬IsCommutative (EvenCliffordAlgebras p q r R) := by
  refine Blade.not_isCommutative_even _ tensor_eq h2 (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
    (k := ⟨p + q + r - 1, by omega⟩) (by simp) (by simp; omega) (by simp; omega) ?_
  simp only [DegenerateCliffordAlgebras.square]
  rw [ite_eq_right (by simp; omega)]
  split_ifs <;> simp

end EvenCliffordAlgebras

end Catalogue
