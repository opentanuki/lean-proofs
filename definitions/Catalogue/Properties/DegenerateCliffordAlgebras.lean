import Catalogue.DegenerateCliffordAlgebras
import Catalogue.Properties.Support.CliffordGeometric

/-! The properties of the degenerate Clifford algebras `Cl_{p,q,r}(R)` that the record O000340
asserts.

* `Cl_{p,q,r}(R)` is unital, with identity `e_∅` (`isUnital`), and associative
  (`isAssociative`), over every commutative ring.
* `Cl_{p,q,r}(R)` is commutative over every commutative ring in which `2 = 0`
  (`isCommutative_of_two_eq_zero`), and it is not commutative for `p + q + r ≥ 2` over every
  commutative ring in which `2 ≠ 0` (`not_isCommutative`).
* For `r ≥ 1`, `Cl_{p,q,r}(R)` is neither simple (`not_isSimple`) nor semisimple
  (`not_isSemisimple`), over every nonzero commutative ring, in particular over every field.
* `Cl_{p,q,r}(F)` is Frobenius over every field `F` (`isFrobenius`), a property that the record
  does not yet state.

The structure constants of `Cl_{p,q,r}(R)` are those of the Clifford algebra whose generators
square to `0`, `1`, and `-1` (`DegenerateCliffordAlgebras.tensor_eq`), so each property follows
from the lemma for these structure constants in
`Catalogue.Properties.Support.CliffordGeometric`. For `r ≥ 1` the first generator `e_1` squares to
`0`, so `e_1 x e_1 = 0` for every `x` (`Blade.basis_mul_mul_basis_eq_zero`): the elements `y` with
`e_1 x y = 0` for every `x` form a proper nonzero two-sided ideal, and `e_1` lies in the Jacobson
radical. The coefficient of the pseudoscalar `e_{1, …, p+q+r}` pairs each blade with its
complement to `±1`, whatever the squares of the generators, which makes the algebra Frobenius
(`Blade.isFrobenius`). -/

namespace Catalogue

open OpenTanuki Properties

namespace DegenerateCliffordAlgebras

/-- `Cl_{p,q,r}(R)` is unital: `e_∅` is a two-sided identity. -/
theorem isUnital (p q r : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (DegenerateCliffordAlgebras p q r R) :=
  Blade.isUnital _ tensor_eq

/-- `Cl_{p,q,r}(R)` is associative, over every commutative ring. -/
theorem isAssociative (p q r : ℕ) (R : Type*) [CommRing R] :
    IsAssociative (DegenerateCliffordAlgebras p q r R) :=
  Blade.isAssociative _ tensor_eq

/-- `Cl_{p,q,r}(R)` is commutative over every commutative ring in which `2 = 0`, such as a ring of
characteristic `2`. -/
theorem isCommutative_of_two_eq_zero (p q r : ℕ) {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    IsCommutative (DegenerateCliffordAlgebras p q r R) :=
  Blade.isCommutative_of_two_eq_zero _ tensor_eq h2

/-- `Cl_{p,q,r}(R)` is not commutative for `p + q + r ≥ 2` over every commutative ring in which
`2 ≠ 0`: `e_1 e_2 = -e_2 e_1`, whatever the squares of the generators. -/
theorem not_isCommutative {p q r : ℕ} (hpqr : 2 ≤ p + q + r) {R : Type*} [CommRing R]
    (h2 : (2 : R) ≠ 0) : ¬IsCommutative (DegenerateCliffordAlgebras p q r R) :=
  Blade.not_isCommutative _ hpqr tensor_eq h2

/-- The first generator `e_1` of `Cl_{p,q,r}(R)` squares to `0` when `r ≥ 1`. -/
theorem square_zero {p q r : ℕ} (hr : 1 ≤ r) (R : Type*) [CommRing R] :
    square p q r R ⟨0, by omega⟩ = 0 := by
  simp only [square]
  exact ite_eq_left (show (0 : ℕ) < r by omega)

/-- `Cl_{p,q,r}(R)` is not simple for `r ≥ 1`, over every nonzero commutative ring, in particular
over every field. -/
theorem not_isSimple {p q r : ℕ} (hr : 1 ≤ r) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsSimple (DegenerateCliffordAlgebras p q r R) :=
  Blade.not_isSimple _ (square_zero hr R) tensor_eq

/-- `Cl_{p,q,r}(R)` is not semisimple for `r ≥ 1`, over every nonzero commutative ring, in
particular over every field. -/
theorem not_isSemisimple {p q r : ℕ} (hr : 1 ≤ r) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsSemisimple (DegenerateCliffordAlgebras p q r R) :=
  Blade.not_isSemisimple _ (square_zero hr R) tensor_eq _ _ _

/-- `Cl_{p,q,r}(F)` is Frobenius over every field `F`: the coefficient of the pseudoscalar
`e_{1, …, p+q+r}` is a linear form `φ` for which `(a, b) ↦ φ(ab)` is nondegenerate. -/
theorem isFrobenius (p q r : ℕ) (F : Type*) [Field F] :
    IsFrobenius F (DegenerateCliffordAlgebras p q r F) :=
  Blade.isFrobenius _ tensor_eq

end DegenerateCliffordAlgebras

end Catalogue
