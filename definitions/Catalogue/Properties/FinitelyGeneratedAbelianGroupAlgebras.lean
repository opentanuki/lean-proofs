import Catalogue.FinitelyGeneratedAbelianGroupAlgebras
import Catalogue.FreeAbelianGroups
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Catalogue.Properties.Support.GroupFamilies

/-! The properties of the group algebras `R[A]` of the finitely generated abelian groups
`A ≔ ℤ^r ⊕ ℤ/d_1 ⊕ ⋯ ⊕ ℤ/d_k` that the record O000760 asserts: each is unital, associative, and
commutative over every commutative ring. The algebra is the framework's `FGAbAlgebra R r d`,
Mathlib's `MonoidAlgebra R A` of the group of record O000701 (`algebraOf`), and for `k = 0` it is the
group algebra of the free abelian group `ℤ^r` of record O000703 (`algebraOf_free`). -/

namespace Catalogue.FinitelyGeneratedAbelianGroupAlgebras

open Catalogue.Properties GroupAndRepresentationAlgebras OpenTanuki.GroupTheory

variable {k : ℕ} (r : ℕ) (d : Fin k → ℕ)

/-- Let `R` be a commutative ring. Then the algebra `R[A]` of record O000760 is, as an `R`-algebra,
the group algebra of the finitely generated abelian group `A = ℤ^r ⊕ ℤ/d_1 ⊕ ⋯ ⊕ ℤ/d_k` of record
O000701. -/
theorem algebraOf (R : Type*) [CommRing R] :
    Nonempty (FGAbAlgebra R r d ≃ₐ[R] MonoidAlgebra R (FinitelyGeneratedAbelianGroups r d)) :=
  ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then for `k = 0` the algebra `R[A]` of record O000760 is, as an
`R`-algebra, the group algebra of the free abelian group `ℤ^r` of record O000703. -/
theorem algebraOf_free (d : Fin 0 → ℕ) (R : Type*) [CommRing R] :
    Nonempty (FGAbAlgebra R r d ≃ₐ[R] MonoidAlgebra R (FreeAbelianGroups r)) :=
  ⟨MonoidAlgebra.domCongr R R (AddEquiv.prodUnique : FGAb r d ≃+ (Fin r → ℤ)).toMultiplicative⟩

/-- Let `R` be a commutative ring. Then `R[A]` is unital, with identity `e_0`. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (FGAbAlgebra R r d) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then `R[A]` is associative. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (FGAbAlgebra R r d) :=
  monoidAlgebra_isAssociative R _

/-- Let `R` be a commutative ring. Then `R[A]` is commutative, since `A` is abelian. -/
theorem isCommutative (R : Type*) [CommRing R] : IsCommutative (FGAbAlgebra R r d) :=
  monoidAlgebra_isCommutative R _ mul_comm

end Catalogue.FinitelyGeneratedAbelianGroupAlgebras
