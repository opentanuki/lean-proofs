import Catalogue.Properties.Families.TriangularAndHeisenbergGroups
import Catalogue.Properties.Support.UnprovedFoundations

/-! The properties of the Borel subgroups `B_n` of `GL_n` that the record O000872 asserts. The
group `B_n` consists of the invertible upper triangular matrices.

* `B_n` is solvable over every commutative ring (`isSolvableAlgGroup`): the diagonal is a
  homomorphism to `(Sˣ)ⁿ` whose kernel is the nilpotent group `UT_n`.
* `B_1` is abelian (`isAbelianAlgGroup`), and `B_n` is not abelian for `n ≥ 3` over a nonzero
  ring (`not_isAbelianAlgGroup`).
* `B_n` is connected over every integral domain, more generally than over a field
  (`isConnectedAlgGroup`): its coordinate ring embeds into a localization of a polynomial ring.
* `B_n` over a field is not reductive for `n ≥ 2` (`not_isReductiveAlgGroup`): the unitriangular
  group `UT_n` is a connected unipotent normal subgroup. -/

namespace Catalogue.BorelSubgroups

open OpenTanuki.AlgebraicGroups Catalogue.Properties

universe u v

/-- Let `n ≥ 1` and let `R` be a commutative ring. Then the Borel subgroup `B_n` over `R` is
solvable: its points over every commutative `R`-algebra form a solvable group. -/
theorem isSolvableAlgGroup (n : ℕ) (R : Type u) [CommRing R] :
    IsSolvableAlgGroup (BorelSubgroups.{u, v} n R) := fun S _ _ =>
  borel_isSolvable R S n

/-- Let `R` be a commutative ring. Then the Borel subgroup `B_1` over `R` is abelian. -/
theorem isAbelianAlgGroup (R : Type u) [CommRing R] :
    IsAbelianAlgGroup (BorelSubgroups.{u, v} 1 R) :=
  isAbelianAlgGroup_of_one _

/-- Let `n ≥ 3` and let `R` be a nonzero commutative ring. Then the Borel subgroup `B_n` over `R`
is not abelian, since the transvections `1 + E_12` and `1 + E_23` do not commute. -/
theorem not_isAbelianAlgGroup {n : ℕ} (hn : 3 ≤ n) (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsAbelianAlgGroup (BorelSubgroups.{u, u} n R) :=
  not_isAbelianAlgGroup_of_transvections hn _ fun _ _ hij =>
    (MatrixAlgGroup.mem_points_borel R R _).mpr (transvection_unitriangular hij 1).1

/-- Let `n ≥ 1` and let `R` be an integral domain. Then the Borel subgroup `B_n` over `R` is
connected. -/
theorem isConnectedAlgGroup (n : ℕ) (R : Type u) [CommRing R] [IsDomain R] :
    IsConnectedAlgGroup (BorelSubgroups.{u, u} n R) :=
  borel_isConnectedAlgGroup

/-- Let `n ≥ 2` and let `F` be a field. Then the Borel subgroup `B_n` over `F` is not reductive:
over an algebraic closure of `F` the unitriangular group `UT_n` is a connected unipotent normal
subgroup with a point other than the identity. -/
theorem not_isReductiveAlgGroup {n : ℕ} (hn : 2 ≤ n) (F : Type u) [Field F] :
    ¬ IsReductiveAlgGroup (BorelSubgroups.{u, u} n F) :=
  not_isReductiveAlgGroup_of_unipotent_le hn _ (fun S _ _ => unipotent_le_borel F S n)
    (fun _ _ _ => le_rfl)

end Catalogue.BorelSubgroups
