import Catalogue.ProjectiveGeneralLinearGroupAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Catalogue.Properties.Support.GroupFamilies
import Catalogue.Properties.Support.GroupFamiliesAffine
import Catalogue.Properties.ProjectiveGeneralLinearGroups

/-! The properties of the group algebras `R[\mathrm{PGL}_n(K)]` that the record O000771 asserts, for the projective general linear group `PGL_n(K)` over a field `K`: each is
unital and associative over every commutative ring, semisimple over a field in which the order of
the group is not zero, by Maschke's theorem, and Frobenius over every field. The
group algebra is Mathlib's `MonoidAlgebra R G` of the group of record O000732, which is the
relationship `algebra-of` (`algebraOf`). -/

namespace Catalogue.ProjectiveGeneralLinearGroupAlgebras

open Catalogue.Properties Catalogue.Properties.GroupFamilies GroupAndRepresentationAlgebras

variable (n : ℕ) (K : Type) [Field K]

/-- Let `R` be a commutative ring. Then the algebra `R[\mathrm{PGL}_n(K)]` of record O000771 is, as an `R`-algebra,
the group algebra of the group `\mathrm{PGL}_n(K)` of record O000732. -/
theorem algebraOf (R : Type*) [CommRing R] :
    Nonempty (ProjectiveGeneralLinearGroupAlgebras n K R ≃ₐ[R] MonoidAlgebra R (ProjectiveGeneralLinearGroups n K)) :=
  ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{PGL}_n(K)]` is unital, with identity
`e_1`. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (ProjectiveGeneralLinearGroupAlgebras n K R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{PGL}_n(K)]` is associative. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (ProjectiveGeneralLinearGroupAlgebras n K R) :=
  monoidAlgebra_isAssociative R _

/-- Let `K` be a finite field, and let `F` be a field in which the order of the group `\mathrm{PGL}_n(K)` is not zero. Then the
group algebra `F[\mathrm{PGL}_n(K)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple [Finite K] (F : Type*) [Field F] (h : (Nat.card (ProjectiveGeneralLinearGroups n K) : F) ≠ 0) :
    IsSemisimple (ProjectiveGeneralLinearGroupAlgebras n K F) := by
  have : Fintype (ProjectiveGeneralLinearGroups n K) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `K` be a finite field, and let `F` be a field. Then the group algebra `F[\mathrm{PGL}_n(K)]` is Frobenius, with the linear
form taking the coefficient of `e_1`. -/
theorem isFrobenius [Finite K] (F : Type*) [Field F] : IsFrobenius F (ProjectiveGeneralLinearGroupAlgebras n K F) :=
  monoidAlgebra_isFrobenius F _

/-- Let `K` be a field and `R` a commutative ring. Then the group algebra `R[PGL_1(K)]` is
commutative, since `PGL_1(K)` is a quotient of the abelian group `GL_1(K)`. -/
theorem isCommutative_one (R : Type*) [CommRing R] :
    IsCommutative (ProjectiveGeneralLinearGroupAlgebras 1 K R) :=
  monoidAlgebra_isCommutative R _ fun a b => by
    induction a using QuotientGroup.induction_on with
    | H x =>
      induction b using QuotientGroup.induction_on with
      | H y => rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, GroupFamiliesAffine.gl_one_comm]

/-- Let `n ≥ 2`, let `K` be a field, and let `R` be a nonzero commutative ring. Then the group algebra
`R[PGL_n(K)]` is not commutative. -/
theorem not_isCommutative (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (ProjectiveGeneralLinearGroupAlgebras n K R) :=
  monoidAlgebra_not_isCommutative R _ (ProjectiveGeneralLinearGroups.mk_mul_ne n K hn)

end Catalogue.ProjectiveGeneralLinearGroupAlgebras
