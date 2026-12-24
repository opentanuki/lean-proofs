import Catalogue.Properties.Families.ExceptionalLieGroups

/-! The properties of the split form of `G₂`, the automorphism group of the split octonions, that
the record O000877 asserts, and the Lie-algebra relationship of the record O000202.

* The split form of `G₂` is not abelian over every nonzero commutative ring
  (`not_isAbelianAlgGroup`): the automorphisms `(a, u; v, b) ↦ (a, Au; A^{-T}v, b)` for the
  transvections `A = I + E_{12}` and `A = I + E_{21}` of the copy of `SL_3` do not commute.
* Its real points are not compact (`not_isCompactAlgGroup`): the automorphisms for
  `A = I + tE_{12}`, `t ∈ ℝ`, have the unbounded entry `t`.
* Its Lie algebra over a field of characteristic zero is the split simple Lie algebra of type
  `G₂` (`nonempty_lieAlgebraEquiv`), from the framework's `lieAlgebraEquiv_splitG2_catalogue`.

The claims that it is connected and reductive over a field are not proved here. -/

namespace Catalogue.SplitG2

open OpenTanuki.AlgebraicGroups Catalogue.Properties Catalogue.ExceptionalLieGroups

universe u

/-- Let `R` be a nonzero commutative ring. Then the split form of `G₂` over `R` is not abelian. -/
theorem not_isAbelianAlgGroup (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsAbelianAlgGroup (SplitG2.{u, u} R) :=
  not_isAbelianAlgGroup_of_mem (splitAut₁ R 1).2 (splitAut₂ R 1).2 (splitAut_mul_ne R)

/-- The split form of `G₂` over `ℝ` is not compact: its real points are not a compact set of real
`8 × 8` matrices. -/
theorem not_isCompactAlgGroup : ¬ IsCompactAlgGroup (SplitG2.{0, 0} ℝ) := by
  refine not_isCompactAlgGroup_of_unbounded 1 2 fun C => ?_
  refine ⟨splitMatrix₁ (C + 1), ⟨(splitAut₁ ℝ (C + 1)).val, (splitAut₁ ℝ (C + 1)).2, rfl⟩, ?_⟩
  simp [splitMatrix₁]

/-- Let `F` be a field of characteristic zero. Then the Lie algebra of the split form of `G₂` over
`F` is isomorphic to the split simple Lie algebra of type `G₂` over `F`. -/
theorem nonempty_lieAlgebraEquiv (F : Type u) [Field F] [CharZero F] :
    Nonempty ((SplitG2.{u, u} F).lieAlgebra F ≃ₗ⁅F⁆ SplitSimpleLieAlgebras .G2 F) :=
  ⟨lieAlgebraEquiv_splitG2_catalogue F⟩

end Catalogue.SplitG2
