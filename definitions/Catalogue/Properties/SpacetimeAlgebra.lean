import Catalogue.SpacetimeAlgebra
import Catalogue.Properties.CliffordAlgebras

/-! The properties of the spacetime algebra `Cl_{1,3}(R)` that the record O000343 asserts.

* The spacetime algebra is unital, with identity `1 = γ_∅` (`isUnital`), and associative
  (`isAssociative`), over every commutative ring.
* It is not commutative over every commutative ring in which `2 ≠ 0` (`not_isCommutative`), and
  commutative over every commutative ring in which `2 = 0` (`isCommutative_of_two_eq_zero`).
* It is not a division algebra over any nonzero commutative ring (`not_isDivisionAlgebra`), since
  `(1 + γ_0)(1 - γ_0) = 1 - γ_0^2 = 0`.
* It is simple over every field in which `2 ≠ 0` (`isSimple`).

The spacetime algebra is the Clifford algebra `Cl_{1,3}(R)`, so these properties are those of
`Catalogue.Properties.CliffordAlgebras`, with `1 + 3 = 4` generators for simplicity. -/

namespace Catalogue

open OpenTanuki Properties

namespace SpacetimeAlgebra

/-- The spacetime algebra is unital: `1 = γ_∅` is a two-sided identity. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (SpacetimeAlgebra R) :=
  CliffordAlgebras.isUnital 1 3 R

/-- The spacetime algebra is associative, over every commutative ring. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (SpacetimeAlgebra R) :=
  CliffordAlgebras.isAssociative 1 3 R

/-- The spacetime algebra is not commutative over every commutative ring in which `2 ≠ 0`:
`γ_0 γ_1 = γ_{01} = -γ_1 γ_0`. -/
theorem not_isCommutative {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬IsCommutative (SpacetimeAlgebra R) :=
  CliffordAlgebras.not_isCommutative (by norm_num) h2

/-- The spacetime algebra is commutative over every commutative ring in which `2 = 0`, such as a
ring of characteristic `2`. -/
theorem isCommutative_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    IsCommutative (SpacetimeAlgebra R) :=
  CliffordAlgebras.isCommutative_of_two_eq_zero 1 3 h2

/-- The spacetime algebra is not a division algebra over any nonzero commutative ring:
`(1 + γ_0)(1 - γ_0) = 1 - γ_0^2 = 0`. -/
theorem not_isDivisionAlgebra (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsDivisionAlgebra (SpacetimeAlgebra R) :=
  Blade.not_isDivisionAlgebra_of_square_one _ (i := ⟨0, by norm_num⟩) (by simp)
    CliffordAlgebras.tensor_eq_blade

/-- The spacetime algebra is simple over every field in which `2 ≠ 0`. -/
theorem isSimple (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) : IsSimple (SpacetimeAlgebra F) :=
  CliffordAlgebras.isSimple (by decide) F h2

end SpacetimeAlgebra

end Catalogue
