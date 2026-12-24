import Catalogue.Properties.Families.EuclideanAndAffineGroups
import Catalogue.Properties.Support.UnprovedFoundations

/-! The properties of the special Euclidean groups `SE(n)` that the record O000869 asserts. The
group `SE(n)` consists of the matrices `[[A, b], [0, 1]]` of degree `n + 1` with `A` in `SO_n`.

* `SE(n)` is not abelian for `n ≥ 2` over a nonzero ring (`not_isAbelianAlgGroup`): the quarter
  turn `A` of the first two coordinates and the translation by `e_1` do not commute.
* The real group `SE(n)` is not compact for `n ≥ 1` (`not_isCompactAlgGroup`), since its real
  points contain all translations.
* `SE(n)` over a field is not reductive for `n ≥ 1` (`not_isReductiveAlgGroup`): the translations
  form a connected unipotent normal subgroup. -/

namespace Catalogue.SpecialEuclideanGroups

open OpenTanuki.AlgebraicGroups Catalogue.Properties

universe u v

/-- Let `n ≥ 2` and let `R` be a nonzero commutative ring. Then the special Euclidean group
`SE(n)` over `R` is not abelian, since the quarter turn `A` of the first two coordinates, with
`Ae_1 = e_2`, and the translation by `e_1` do not commute. -/
theorem not_isAbelianAlgGroup {n : ℕ} (hn : 2 ≤ n) (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsAbelianAlgGroup (SpecialEuclideanGroups.{u, u} n R) :=
  not_isAbelianAlgGroup_affine_of_quarterTurn (S := R) hn _ (quarterTurnGL (by simp)) rfl
    (quarterTurnGL_mem _)

/-- Let `n ≥ 1`. Then the special Euclidean group `SE(n)` over `ℝ` is not compact: its real points
contain the translations by `t e_1` for every real `t`. -/
theorem not_isCompactAlgGroup {n : ℕ} (hn : 1 ≤ n) :
    ¬ IsCompactAlgGroup (SpecialEuclideanGroups.{0, 0} n ℝ) :=
  not_isCompactAlgGroup_affine hn _

/-- Let `n ≥ 1` and let `F` be a field. Then the special Euclidean group `SE(n)` over `F` is not
reductive: over an algebraic closure of `F` the translations form a connected unipotent normal
subgroup with a point other than the identity. -/
theorem not_isReductiveAlgGroup {n : ℕ} (hn : 1 ≤ n) (F : Type u) [Field F] :
    ¬ IsReductiveAlgGroup (SpecialEuclideanGroups.{u, u} n F) :=
  not_isReductiveAlgGroup_affine hn _

end Catalogue.SpecialEuclideanGroups
