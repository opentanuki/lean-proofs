import Catalogue.UnitaryGroupAlgebrasOverFiniteFields
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Catalogue.Properties.Support.GroupFamilies
import Catalogue.Properties.Support.GroupFamiliesAffine
import Catalogue.Properties.UnitaryGroupsOverFiniteFields

/-! The properties of the group algebras `R[\mathrm{U}_n(q)]` that the record O000776 asserts, for the unitary group `U_n(q)` over `𝔽_{q^2}`, `q = p^f`: each is
unital and associative over every commutative ring, semisimple over a field in which the order of
the group is not zero, by Maschke's theorem, and Frobenius over every field. The
group algebra is Mathlib's `MonoidAlgebra R G` of the group of record O000737, which is the
relationship `algebra-of` (`algebraOf`). -/

namespace Catalogue.UnitaryGroupAlgebrasOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies GroupAndRepresentationAlgebras

variable (n p f : ℕ) [Fact p.Prime]

/-- Let `R` be a commutative ring. Then the algebra `R[\mathrm{U}_n(q)]` of record O000776 is, as an `R`-algebra,
the group algebra of the group `\mathrm{U}_n(q)` of record O000737. -/
theorem algebraOf (R : Type*) [CommRing R] :
    Nonempty (UnitaryGroupAlgebrasOverFiniteFields n p f R ≃ₐ[R] MonoidAlgebra R (UnitaryGroupsOverFiniteFields n p f)) :=
  ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{U}_n(q)]` is unital, with identity
`e_1`. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (UnitaryGroupAlgebrasOverFiniteFields n p f R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[\mathrm{U}_n(q)]` is associative. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (UnitaryGroupAlgebrasOverFiniteFields n p f R) :=
  monoidAlgebra_isAssociative R _

/-- Let `p` be a prime and `q ≔ p^f`, and let `F` be a field in which the order of the group `\mathrm{U}_n(q)` is not zero. Then the
group algebra `F[\mathrm{U}_n(q)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple (F : Type*) [Field F] (h : (Nat.card (UnitaryGroupsOverFiniteFields n p f) : F) ≠ 0) :
    IsSemisimple (UnitaryGroupAlgebrasOverFiniteFields n p f F) := by
  have : Fintype (UnitaryGroupsOverFiniteFields n p f) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `p` be a prime and `q ≔ p^f`, and let `F` be a field. Then the group algebra `F[\mathrm{U}_n(q)]` is Frobenius, with the linear
form taking the coefficient of `e_1`. -/
theorem isFrobenius (F : Type*) [Field F] : IsFrobenius F (UnitaryGroupAlgebrasOverFiniteFields n p f F) :=
  monoidAlgebra_isFrobenius F _

/-- Let `p` be a prime and `R` a commutative ring. Then the group algebra `R[U_1(q)]` is commutative,
since `U_1(q)` is a subgroup of the abelian group `GL_1(𝔽_{q^2})`. -/
theorem isCommutative_one (R : Type*) [CommRing R] :
    IsCommutative (UnitaryGroupAlgebrasOverFiniteFields 1 p f R) :=
  monoidAlgebra_isCommutative R _ fun a b => Subtype.ext (GroupFamiliesAffine.gl_one_comm a.1 b.1)

/-- Let `n ≥ 2`, `p` a prime, `f ≥ 1`, and `R` a nonzero commutative ring. Then the group algebra
`R[U_n(q)]` is not commutative. -/
theorem not_isCommutative (hn : 2 ≤ n) (hf : 1 ≤ f) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (UnitaryGroupAlgebrasOverFiniteFields n p f R) := by
  obtain ⟨u, hu, hu1⟩ := UnitaryGroupsOverFiniteFields.exists_norm_one p f hf
  exact monoidAlgebra_not_isCommutative R _ (UnitaryGroupsOverFiniteFields.d_mul_s_ne n hn u hu hu1)

end Catalogue.UnitaryGroupAlgebrasOverFiniteFields
