import Catalogue.SpecialLinearGroups
import Catalogue.SpecialLinearLieAlgebras
import Catalogue.Sl2LieAlgebra
import Catalogue.Sl3LieAlgebra
import Catalogue.Sl4LieAlgebra
import Catalogue.Properties.Families.LinearGroups
import OpenTanuki.AlgebraicGroups.ClassicalLie
import Catalogue.Properties.Support.UnprovedFoundations

/-! The properties of the special linear groups `SL_n` that the record O000851 asserts, and the
identification of their Lie algebras with the records O000200, O000300, O000301, and O000302.

* `SL_1` is abelian (`isAbelianAlgGroup`), and `SL_n` is not abelian over a nonzero commutative
  ring for `n ≥ 2` (`not_isAbelianAlgGroup`).
* The Lie algebra of `SL_n` over a field `F` is `sl_n(F)` (`nonempty_lieAlgebraEquiv`), and for
  `n = 2, 3, 4` it is the catalogue's `sl_2(F)`, `sl_3(F)`, `sl_4(F)`
  (`nonempty_lieAlgebraEquiv_sl2`, `nonempty_lieAlgebraEquiv_sl3`, `nonempty_lieAlgebraEquiv_sl4`).

* `SL_n` over a field is connected for `n ≥ 1` (`isConnectedAlgGroup`).
* `SL_n` over a field is reductive (`isReductiveAlgGroup`): over an algebraically closed field the
  transvections act irreducibly on column vectors, so by Kolchin's theorem every unipotent normal
  subgroup is trivial. -/

namespace Catalogue.SpecialLinearGroups

open OpenTanuki.AlgebraicGroups Catalogue.Properties Catalogue.Properties.LinearGroups Matrix

universe u v

/-- Let `F` be a field and `n ≥ 1`. Then the special linear group `SL_n` over `F` is connected. -/
theorem isConnectedAlgGroup {n : ℕ} (hn : 1 ≤ n) (F : Type u) [Field F] :
    IsConnectedAlgGroup (SpecialLinearGroups.{u, u} n F) :=
  isConnectedAlgGroup_specialLinear n F hn

/-- Let `R` be a commutative ring. Then the special linear group `SL_1` over `R` is abelian. -/
theorem isAbelianAlgGroup (R : Type u) [CommRing R] :
    IsAbelianAlgGroup (SpecialLinearGroups.{u, v} 1 R) :=
  isAbelianAlgGroup_of_one _

/-- Let `n ≥ 2`, and let `R` be a nonzero commutative ring. Then the special linear group `SL_n`
over `R` is not abelian: the elementary matrices `I + E_12` and `I + E_21` have determinant `1`
and do not commute. -/
theorem not_isAbelianAlgGroup {n : ℕ} (hn : 2 ≤ n) (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsAbelianAlgGroup (SpecialLinearGroups.{u, u} n R) := by
  have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have hmem : ∀ {i j : Fin n} (h : i ≠ j),
      transvectionGL (S := R) h ∈ (SpecialLinearGroups.{u, u} n R).points R := fun h => by
    rw [SpecialLinearGroups, MatrixAlgGroup.mem_points_specialLinear, LinearGroups.transvectionGL_val]
    exact det_transvection_of_ne _ _ h 1
  refine not_isAbelianAlgGroup_of_mem (hmem hij) (hmem hij.symm)
    fun h => transvection_mul_transvection_ne (S := R) hij ?_
  simpa using congrArg (fun g : GL (Fin n) R => (g : Matrix (Fin n) (Fin n) R)) h

/-- Let `F` be a field. Then the Lie algebra of the special linear group `SL_n` over `F` is
isomorphic to the special linear Lie algebra `sl_n(F)`. -/
theorem nonempty_lieAlgebraEquiv (n : ℕ) (F : Type u) [Field F] :
    Nonempty ((SpecialLinearGroups.{u, u} n F).lieAlgebra F ≃ₗ⁅F⁆ SpecialLinearLieAlgebras n F) :=
  ⟨MatrixAlgGroup.lieAlgebraEquiv_specialLinear n F⟩

/-- Let `F` be a field. Then the Lie algebra of the special linear group `SL_2` over `F` is
isomorphic to the Lie algebra `sl_2(F)`. -/
theorem nonempty_lieAlgebraEquiv_sl2 (F : Type u) [Field F] :
    Nonempty ((SpecialLinearGroups.{u, u} 2 F).lieAlgebra F ≃ₗ⁅F⁆ Sl2LieAlgebra F) :=
  ⟨MatrixAlgGroup.lieAlgebraEquiv_specialLinear_two F⟩

/-- Let `F` be a field. Then the Lie algebra of the special linear group `SL_3` over `F` is
isomorphic to the Lie algebra `sl_3(F)`. -/
theorem nonempty_lieAlgebraEquiv_sl3 (F : Type u) [Field F] :
    Nonempty ((SpecialLinearGroups.{u, u} 3 F).lieAlgebra F ≃ₗ⁅F⁆ Sl3LieAlgebra F) :=
  ⟨MatrixAlgGroup.lieAlgebraEquiv_specialLinear_three F⟩

/-- Let `F` be a field. Then the Lie algebra of the special linear group `SL_4` over `F` is
isomorphic to the Lie algebra `sl_4(F)`. -/
theorem nonempty_lieAlgebraEquiv_sl4 (F : Type u) [Field F] :
    Nonempty ((SpecialLinearGroups.{u, u} 4 F).lieAlgebra F ≃ₗ⁅F⁆ Sl4LieAlgebra F) :=
  ⟨MatrixAlgGroup.lieAlgebraEquiv_specialLinear_four F⟩

/-- Let `n ≥ 0` and let `F` be a field. Then the special linear group `SL_n` over `F` is
reductive: over every algebraically closed field `K` containing `F` the transvections, of
determinant `1`, leave no subspace of `Kⁿ` invariant other than `0` and `Kⁿ`, so by Kolchin's
theorem every unipotent normal subgroup is trivial. -/
theorem isReductiveAlgGroup (n : ℕ) (F : Type u) [Field F] :
    IsReductiveAlgGroup (SpecialLinearGroups.{u, u} n F) :=
  isReductiveAlgGroup_of_irreducible _ fun K _ _ _ W hW =>
    eq_bot_or_eq_top_of_transvections W fun i j hij v hv =>
      hW (Properties.transvectionGL i j hij 1)
        ((MatrixAlgGroup.mem_points_specialLinear F n K).mpr
          (Matrix.det_transvection_of_ne _ _ hij 1)) v hv

end Catalogue.SpecialLinearGroups
