import Catalogue.ElementaryAbelian2GroupAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras

/-! The properties of the group algebras `R[C_2^n]` of the elementary abelian groups of order `2^n`
that the record O000009 asserts: over every commutative ring `R`, `R[C_2^n]` is unital
(`isUnital`), associative (`isAssociative`), and commutative (`isCommutative`). Each statement is
the corresponding lemma of the family, for `R[C_2^n] = MonoidAlgebra R (Multiplicative 𝔽_2^n)`. -/

namespace Catalogue.ElementaryAbelian2GroupAlgebras

open Properties GroupAndRepresentationAlgebras

/-- For every `n` and every commutative ring `R`, the group algebra `R[C_2^n]` is unital, with
identity `e_0`. -/
theorem isUnital (n : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (ElementaryAbelian2GroupAlgebras n R) :=
  monoidAlgebra_isUnital R _

/-- For every `n` and every commutative ring `R`, the group algebra `R[C_2^n]` is associative. -/
theorem isAssociative (n : ℕ) (R : Type*) [CommRing R] :
    IsAssociative (ElementaryAbelian2GroupAlgebras n R) :=
  monoidAlgebra_isAssociative R _

/-- For every `n` and every commutative ring `R`, the group algebra `R[C_2^n]` is commutative, since
the group `C_2^n` is abelian. -/
theorem isCommutative (n : ℕ) (R : Type*) [CommRing R] :
    IsCommutative (ElementaryAbelian2GroupAlgebras n R) :=
  monoidAlgebra_isCommutative R _ mul_comm

end Catalogue.ElementaryAbelian2GroupAlgebras
