import Catalogue.Properties.Families.TriangularAndHeisenbergGroups
import Catalogue.Properties.Support.UnprovedFoundations

/-! The properties of the Borel subgroups of the special linear groups that the record O000873
asserts, and the Lie-algebra relationship of the trace-zero upper triangular Lie algebras
O000212 with them. The group consists of the upper triangular matrices of determinant `1`.

* It is solvable over every commutative ring (`isSolvableAlgGroup`), as a subgroup of the Borel
  subgroup `B_n` of `GL_n`.
* It is not abelian for `n ≥ 3` over a nonzero ring (`not_isAbelianAlgGroup`).
* It is connected over every integral domain, more generally than over a field
  (`isConnectedAlgGroup`).
* Its Lie algebra over a field `F` is the Lie algebra `𝔟_n(F)` of trace-zero upper triangular
  matrices (`nonempty_lieAlgebraEquiv`).
* Over a field it is not reductive for `n ≥ 2` (`not_isReductiveAlgGroup`): the unitriangular
  group `UT_n` is a connected unipotent normal subgroup. -/

namespace Catalogue.SpecialLinearBorelSubgroups

open OpenTanuki.AlgebraicGroups Catalogue.Properties

universe u v

/-- Let `n ≥ 1` and let `R` be a commutative ring. Then the Borel subgroup of `SL_n` over `R` is
solvable: its points over every commutative `R`-algebra form a solvable group. -/
theorem isSolvableAlgGroup (n : ℕ) (R : Type u) [CommRing R] :
    IsSolvableAlgGroup (SpecialLinearBorelSubgroups.{u, v} n R) := fun S _ _ => by
  have := borel_isSolvable R S n
  exact isSolvable_of_le (borelSpecialLinear_le_borel R S n)

/-- Let `n ≥ 3` and let `R` be a nonzero commutative ring. Then the Borel subgroup of `SL_n` over
`R` is not abelian, since the transvections `1 + E_12` and `1 + E_23` have determinant `1` and do
not commute. -/
theorem not_isAbelianAlgGroup {n : ℕ} (hn : 3 ≤ n) (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsAbelianAlgGroup (SpecialLinearBorelSubgroups.{u, u} n R) :=
  not_isAbelianAlgGroup_of_transvections hn _ fun i j hij =>
    (MatrixAlgGroup.mem_points_borelSpecialLinear R n R _).mpr
      ⟨(transvection_unitriangular hij 1).1, Matrix.det_transvection_of_ne i j (ne_of_lt hij) 1⟩

/-- Let `n ≥ 1` and let `R` be an integral domain. Then the Borel subgroup of `SL_n` over `R` is
connected: its coordinate ring embeds into a localization of the polynomial ring in the entries on
and above the diagonal, the last diagonal entry being the inverse of the product of the others. -/
theorem isConnectedAlgGroup {n : ℕ} (hn : 1 ≤ n) (R : Type u) [CommRing R] [IsDomain R] :
    IsConnectedAlgGroup (SpecialLinearBorelSubgroups.{u, u} n R) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact borelSpecialLinear_isConnectedAlgGroup m

/-- Let `n ≥ 1` and let `F` be a field. Then the Lie algebra of the Borel subgroup of `SL_n` over
`F` is isomorphic to the Lie algebra `𝔟_n(F)` of trace-zero upper triangular `n × n` matrices. -/
theorem nonempty_lieAlgebraEquiv (n : ℕ) (F : Type u) [Field F] :
    Nonempty ((SpecialLinearBorelSubgroups.{u, u} n F).lieAlgebra F ≃ₗ⁅F⁆
      TriangularLieAlgebras n false F) :=
  ⟨MatrixAlgGroup.lieAlgebraEquiv_borelSpecialLinear n F⟩

/-- Let `n ≥ 2` and let `F` be a field. Then the Borel subgroup of `SL_n` over `F` is not
reductive: over an algebraic closure of `F` the unitriangular group `UT_n`, whose points have
determinant `1`, is a connected unipotent normal subgroup with a point other than the identity. -/
theorem not_isReductiveAlgGroup {n : ℕ} (hn : 2 ≤ n) (F : Type u) [Field F] :
    ¬ IsReductiveAlgGroup (SpecialLinearBorelSubgroups.{u, u} n F) :=
  not_isReductiveAlgGroup_of_unipotent_le hn _
    (fun S _ _ g hg => (MatrixAlgGroup.mem_points_borelSpecialLinear F n S g).mpr
      ⟨((MatrixAlgGroup.mem_points_unipotent F S g).mp hg).1,
        MatrixAlgGroup.det_eq_one_of_mem_points_unipotent F S g hg⟩)
    (fun S _ _ => borelSpecialLinear_le_borel F S n)

end Catalogue.SpecialLinearBorelSubgroups
