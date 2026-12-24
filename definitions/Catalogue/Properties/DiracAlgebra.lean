import Catalogue.DiracAlgebra
import Catalogue.Properties.CliffordAlgebras

/-! The properties of the Dirac algebra `Cl_{1,3}(R)` that the record O000344 asserts.

* The Dirac algebra is unital, with identity `1 = γ^∅` (`isUnital`), and associative
  (`isAssociative`), over every commutative ring.
* It is not commutative over every commutative ring in which `2 ≠ 0` (`not_isCommutative`), and
  commutative over every commutative ring in which `2 = 0` (`isCommutative_of_two_eq_zero`).
* It is not a division algebra over any nonzero commutative ring (`not_isDivisionAlgebra`), since
  `(1 + γ^0)(1 - γ^0) = 1 - (γ^0)^2 = 0`.
* It is simple over every field in which `2 ≠ 0` (`isSimple`).

The Dirac algebra is the Clifford algebra `Cl_{1,3}(R)`, so these properties are those of
`Catalogue.Properties.CliffordAlgebras`, with `1 + 3 = 4` generators for simplicity. The record
asks the base ring to contain an element `i` with `i^2 = -1`; none of these properties needs it,
so the theorems hold over every commutative ring or field with the stated conditions. -/

namespace Catalogue

open OpenTanuki Properties

namespace DiracAlgebra

/-- The Dirac algebra is unital: `1 = γ^∅` is a two-sided identity. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (DiracAlgebra R) :=
  CliffordAlgebras.isUnital 1 3 R

/-- The Dirac algebra is associative, over every commutative ring. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (DiracAlgebra R) :=
  CliffordAlgebras.isAssociative 1 3 R

/-- The Dirac algebra is not commutative over every commutative ring in which `2 ≠ 0`:
`γ^0 γ^1 = γ^{01} = -γ^1 γ^0`. -/
theorem not_isCommutative {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬IsCommutative (DiracAlgebra R) :=
  CliffordAlgebras.not_isCommutative (by norm_num) h2

/-- The Dirac algebra is commutative over every commutative ring in which `2 = 0`, such as a
ring of characteristic `2`. -/
theorem isCommutative_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    IsCommutative (DiracAlgebra R) :=
  CliffordAlgebras.isCommutative_of_two_eq_zero 1 3 h2

/-- The Dirac algebra is not a division algebra over any nonzero commutative ring:
`(1 + γ^0)(1 - γ^0) = 1 - (γ^0)^2 = 0`. -/
theorem not_isDivisionAlgebra (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsDivisionAlgebra (DiracAlgebra R) :=
  Blade.not_isDivisionAlgebra_of_square_one _ (i := ⟨0, by norm_num⟩) (by simp)
    CliffordAlgebras.tensor_eq_blade

/-- The Dirac algebra is simple over every field in which `2 ≠ 0`. -/
theorem isSimple (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) : IsSimple (DiracAlgebra F) :=
  CliffordAlgebras.isSimple (by decide) F h2

end DiracAlgebra

end Catalogue
