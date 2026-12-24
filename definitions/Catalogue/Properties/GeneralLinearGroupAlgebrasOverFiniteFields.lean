import Catalogue.GeneralLinearGroupAlgebrasOverFiniteFields
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Catalogue.Properties.Support.GroupFamilies
import Catalogue.Properties.Support.GroupFamiliesMatrices
import Catalogue.Properties.Support.GroupFamiliesAffine

/-! The properties of the group algebras `R[\mathrm{GL}_n(K)]` that the record O000768 asserts, for the general linear group `GL_n(K)` over a field `K`: each is
unital and associative over every commutative ring, semisimple over a field in which the order of
the group is not zero, by Maschke's theorem, and Frobenius over every field. The
group algebra is Mathlib's `MonoidAlgebra R G` of the group of record O000729, which is the
relationship `algebra-of` (`algebraOf`). -/

namespace Catalogue.GeneralLinearGroupAlgebrasOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies GroupAndRepresentationAlgebras

variable (n : ℕ) (K : Type) [Field K]

/-- Let `R` be a commutative ring. Then the algebra `R[\mathrm{GL}_n(K)]` of record O000768 is, as an `R`-algebra,
the group algebra of the group `\mathrm{GL}_n(K)` of record O000729. -/
theorem algebraOf (R : Type*) [CommRing R] :
    Nonempty (GeneralLinearGroupAlgebrasOverFiniteFields n K R ≃ₐ[R] MonoidAlgebra R (GeneralLinearGroupsOverFiniteFields n K)) :=
  ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{GL}_n(K)]` is unital, with identity
`e_1`. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (GeneralLinearGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{GL}_n(K)]` is associative. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (GeneralLinearGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_isAssociative R _

/-- Let `K` be a finite field, and let `F` be a field in which the order of the group `\mathrm{GL}_n(K)` is not zero. Then the
group algebra `F[\mathrm{GL}_n(K)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple [Finite K] (F : Type*) [Field F] (h : (Nat.card (GeneralLinearGroupsOverFiniteFields n K) : F) ≠ 0) :
    IsSemisimple (GeneralLinearGroupAlgebrasOverFiniteFields n K F) := by
  have : Fintype (GeneralLinearGroupsOverFiniteFields n K) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `K` be a finite field, and let `F` be a field. Then the group algebra `F[\mathrm{GL}_n(K)]` is Frobenius, with the linear
form taking the coefficient of `e_1`. -/
theorem isFrobenius [Finite K] (F : Type*) [Field F] : IsFrobenius F (GeneralLinearGroupAlgebrasOverFiniteFields n K F) :=
  monoidAlgebra_isFrobenius F _

/-- Let `K` be a field and `R` a commutative ring. Then the group algebra `R[GL_1(K)]` is
commutative. -/
theorem isCommutative_one (R : Type*) [CommRing R] :
    IsCommutative (GeneralLinearGroupAlgebrasOverFiniteFields 1 K R) :=
  monoidAlgebra_isCommutative R _ GroupFamiliesAffine.gl_one_comm

/-- Let `n ≥ 2`, let `K` be a field, and let `R` be a nonzero commutative ring. Then the group algebra
`R[GL_n(K)]` is not commutative, since the transvections `1 + e_{12}` and `1 + e_{21}` do not
commute. -/
theorem not_isCommutative (hn : 2 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (GeneralLinearGroupAlgebrasOverFiniteFields n K R) :=
  monoidAlgebra_not_isCommutative R _
    (GroupFamiliesMatrices.transvectionGL_mul_ne (K := K) (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩
      (by simp [Fin.ext_iff]))

end Catalogue.GeneralLinearGroupAlgebrasOverFiniteFields
