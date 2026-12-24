import Catalogue.Properties.Families.ExceptionalLieGroups

/-! The properties of the compact form of `G₂`, the automorphism group of the octonions, that the
record O000876 asserts.

* The compact form of `G₂` is not abelian over every nonzero commutative ring
  (`not_isAbelianAlgGroup`): the permutations `(e_2 e_4 e_7)(e_3 e_5 e_6)` and
  `(e_1 e_2 e_3)(e_5 e_6 e_7)` of the basis of the octonions are automorphisms that do not
  commute. The record states this over a field of characteristic other than `2`.
* Its real points are compact (`isCompactAlgGroup`): every automorphism of the real octonions
  fixes `e_0` and preserves the norm, since `x² = 2x_0 x - N(x) e_0`, so it is an orthogonal
  matrix, and the orthogonal automorphisms form a closed and bounded set.

The claims that it is connected and reductive over a field of characteristic other than `2` are
not proved here. -/

namespace Catalogue.CompactG2

open OpenTanuki.AlgebraicGroups Catalogue.Properties Catalogue.ExceptionalLieGroups

universe u

/-- Let `R` be a nonzero commutative ring. Then the compact form of `G₂` over `R`, the
automorphism group of the octonions over `R`, is not abelian. -/
theorem not_isAbelianAlgGroup (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsAbelianAlgGroup (CompactG2.{u, u} R) :=
  not_isAbelianAlgGroup_of_mem (octonionAut₁ R).2 (octonionAut₂ R).2 (octonionAut_mul_ne R)

/-- The compact form of `G₂` over `ℝ` is compact: its real points, the automorphisms of the real
octonions, form a compact set of real `8 × 8` matrices. -/
theorem isCompactAlgGroup : IsCompactAlgGroup (CompactG2.{0, 0} ℝ) :=
  isCompactAlgGroup_compactG2

end Catalogue.CompactG2
