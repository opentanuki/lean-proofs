import Catalogue.ExceptionalCoxeterGroupAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Catalogue.Properties.CoxeterGroupE6
import Catalogue.Properties.CoxeterGroupE7
import Catalogue.Properties.CoxeterGroupE8
import Catalogue.Properties.CoxeterGroupF4
import Catalogue.Properties.CoxeterGroupH3
import Catalogue.Properties.CoxeterGroupH4
import Catalogue.Properties.Support.CoxeterTablesE8
import Catalogue.Properties.Support.CoxeterTablesF4
import Catalogue.Properties.Support.CoxeterTablesH4

/-! The properties of the group algebras `R[W]` of the exceptional finite Coxeter groups
`W ∈ {W(E_6), W(E_7), W(E_8), W(F_4), W(H_3), W(H_4)}` that the record O000767 asserts and that hold
for every group: each is unital and associative over every commutative ring, and not commutative over a
nonzero commutative ring, since two simple reflections do not commute. The algebra is
Mathlib's `MonoidAlgebra R W` of the group of the records O000721-O000724, O000726, and O000727
(`algebraOf_*`). Each group is finite, by the coset tables of `CoxeterTablesE8`, `CoxeterTablesF4`,
and `CoxeterTablesH4` (which import those of `W(E_6)` and `W(E_7)`), so over a field the algebra is
Frobenius, and semisimple when the order of the group is not zero in the field, by Maschke's
theorem. -/

namespace Catalogue.ExceptionalCoxeterGroupAlgebras

open Catalogue.Properties GroupAndRepresentationAlgebras

/-- Let `R` be a commutative ring. Then the algebra `R[W(E_6)]` of record O000767 is the group algebra
of the Coxeter group `W(E_6)` of record O000721. -/
theorem algebraOf_E6 (R : Type*) [CommRing R] :
    Nonempty (ExceptionalCoxeterGroupAlgebras .E6 R ≃ₐ[R] MonoidAlgebra R CoxeterGroupE6) := ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the algebra `R[W(E_7)]` of record O000767 is the group algebra
of the Coxeter group `W(E_7)` of record O000722. -/
theorem algebraOf_E7 (R : Type*) [CommRing R] :
    Nonempty (ExceptionalCoxeterGroupAlgebras .E7 R ≃ₐ[R] MonoidAlgebra R CoxeterGroupE7) := ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the algebra `R[W(E_8)]` of record O000767 is the group algebra
of the Coxeter group `W(E_8)` of record O000723. -/
theorem algebraOf_E8 (R : Type*) [CommRing R] :
    Nonempty (ExceptionalCoxeterGroupAlgebras .E8 R ≃ₐ[R] MonoidAlgebra R CoxeterGroupE8) := ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the algebra `R[W(F_4)]` of record O000767 is the group algebra
of the Coxeter group `W(F_4)` of record O000724. -/
theorem algebraOf_F4 (R : Type*) [CommRing R] :
    Nonempty (ExceptionalCoxeterGroupAlgebras .F4 R ≃ₐ[R] MonoidAlgebra R CoxeterGroupF4) := ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the algebra `R[W(H_3)]` of record O000767 is the group algebra
of the Coxeter group `W(H_3)` of record O000726. -/
theorem algebraOf_H3 (R : Type*) [CommRing R] :
    Nonempty (ExceptionalCoxeterGroupAlgebras .H3 R ≃ₐ[R] MonoidAlgebra R CoxeterGroupH3) := ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the algebra `R[W(H_4)]` of record O000767 is the group algebra
of the Coxeter group `W(H_4)` of record O000727. -/
theorem algebraOf_H4 (R : Type*) [CommRing R] :
    Nonempty (ExceptionalCoxeterGroupAlgebras .H4 R ≃ₐ[R] MonoidAlgebra R CoxeterGroupH4) := ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[W]` of each exceptional Coxeter group `W`
is unital, with identity `e_1`. -/
theorem isUnital (W : Name) (R : Type*) [CommRing R] :
    Properties.IsUnital (ExceptionalCoxeterGroupAlgebras W R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[W]` of each exceptional Coxeter group `W`
is associative. -/
theorem isAssociative (W : Name) (R : Type*) [CommRing R] :
    IsAssociative (ExceptionalCoxeterGroupAlgebras W R) :=
  monoidAlgebra_isAssociative R _

/-- Let `R` be a nonzero commutative ring. Then the group algebra `R[W]` of each exceptional Coxeter
group `W` is not commutative, since two simple reflections of `W` do not commute. -/
theorem not_isCommutative (W : Name) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (ExceptionalCoxeterGroupAlgebras W R) := by
  cases W
  · exact monoidAlgebra_not_isCommutative R CoxeterGroupE6 CoxeterGroupE6.s_mul_ne
  · exact monoidAlgebra_not_isCommutative R CoxeterGroupE7 CoxeterGroupE7.s_mul_ne
  · exact monoidAlgebra_not_isCommutative R CoxeterGroupE8 CoxeterGroupE8.s_mul_ne
  · exact monoidAlgebra_not_isCommutative R CoxeterGroupF4 CoxeterGroupF4.s_mul_ne
  · exact monoidAlgebra_not_isCommutative R CoxeterGroupH3 CoxeterGroupH3.s_mul_ne
  · exact monoidAlgebra_not_isCommutative R CoxeterGroupH4 CoxeterGroupH4.s_mul_ne

/-- Each exceptional Coxeter group `W` of the record is finite, by its coset tables. -/
instance instFinite (W : Name) : Finite (group W) := by
  cases W
  · exact CoxeterGroupE6.instFinite
  · exact CoxeterGroupE7.instFinite
  · exact CoxeterGroupE8.instFinite
  · exact CoxeterGroupF4.instFinite
  · exact CoxeterGroupH3.instFinite
  · exact CoxeterGroupH4.instFinite

/-- Let `F` be a field in which the order of the exceptional Coxeter group `W` is not zero. Then the
group algebra `F[W]` is semisimple, by Maschke's theorem, since `W` is finite. -/
theorem isSemisimple (W : Name) (F : Type*) [Field F] (h : (Nat.card (group W) : F) ≠ 0) :
    IsSemisimple (ExceptionalCoxeterGroupAlgebras W F) := by
  have : Fintype (group W) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `F` be a field. Then the group algebra `F[W]` of each exceptional Coxeter group `W` is
Frobenius, with the linear form taking the coefficient of `e_1`, since `W` is finite. -/
theorem isFrobenius (W : Name) (F : Type*) [Field F] :
    IsFrobenius F (ExceptionalCoxeterGroupAlgebras W F) :=
  monoidAlgebra_isFrobenius F _

end Catalogue.ExceptionalCoxeterGroupAlgebras
