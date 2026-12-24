import Catalogue.GeneralLinearGroups
import Catalogue.GeneralLinearLieAlgebras
import Catalogue.Properties.Families.LinearGroups
import OpenTanuki.AlgebraicGroups.ClassicalLie
import Catalogue.Properties.Support.UnprovedFoundations

/-! The properties of the general linear groups `GL_n` that the record O000850 asserts, and the
identification of their Lie algebra with the record O000320.

* `GL_1` is abelian (`isAbelianAlgGroup`), and `GL_n` is not abelian over a nonzero commutative
  ring for `n ≥ 2` (`not_isAbelianAlgGroup`).
* `GL_n` over a field is connected (`isConnectedAlgGroup`).
* The Lie algebra of `GL_n` over a commutative ring `R` is `gl_n(R)` (`nonempty_lieAlgebraEquiv`).
* `GL_n` over a field is reductive (`isReductiveAlgGroup`): over an algebraically closed field it
  acts irreducibly on column vectors, so by Kolchin's theorem every unipotent normal subgroup is
  trivial. -/

namespace Catalogue.GeneralLinearGroups

open OpenTanuki.AlgebraicGroups Catalogue.Properties Catalogue.Properties.LinearGroups Matrix

universe u v

/-- Let `R` be a commutative ring. Then the general linear group `GL_1` over `R` is abelian. -/
theorem isAbelianAlgGroup (R : Type u) [CommRing R] :
    IsAbelianAlgGroup (GeneralLinearGroups.{u, v} 1 R) :=
  isAbelianAlgGroup_of_one _

/-- Let `n ≥ 2`, and let `R` be a nonzero commutative ring. Then the general linear group `GL_n`
over `R` is not abelian: the elementary matrices `I + E_12` and `I + E_21` do not commute. -/
theorem not_isAbelianAlgGroup {n : ℕ} (hn : 2 ≤ n) (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsAbelianAlgGroup (GeneralLinearGroups.{u, u} n R) := by
  have hij : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have htop : ∀ g : GL (Fin n) R, g ∈ (GeneralLinearGroups.{u, u} n R).points R := fun g => by
    rw [GeneralLinearGroups, MatrixAlgGroup.points_generalLinear]
    trivial
  refine not_isAbelianAlgGroup_of_mem (htop (transvectionGL hij)) (htop (transvectionGL hij.symm))
    fun h => transvection_mul_transvection_ne (S := R) hij ?_
  simpa using congrArg (fun g : GL (Fin n) R => (g : Matrix (Fin n) (Fin n) R)) h

/-- Let `F` be a field. Then the general linear group `GL_n` over `F` is connected. -/
theorem isConnectedAlgGroup (n : ℕ) (F : Type u) [Field F] :
    IsConnectedAlgGroup (GeneralLinearGroups.{u, u} n F) :=
  isConnectedAlgGroup_generalLinear n F

/-- Let `R` be a commutative ring. Then the Lie algebra of the general linear group `GL_n` over
`R` is isomorphic to the general linear Lie algebra `gl_n(R)`. -/
theorem nonempty_lieAlgebraEquiv (n : ℕ) (R : Type u) [CommRing R] :
    Nonempty ((GeneralLinearGroups.{u, u} n R).lieAlgebra R ≃ₗ⁅R⁆ GeneralLinearLieAlgebras n R) :=
  ⟨MatrixAlgGroup.lieAlgebraEquiv_generalLinear n R⟩

/-- Let `n ≥ 0` and let `F` be a field. Then the general linear group `GL_n` over `F` is
reductive: over every algebraically closed field `K` containing `F` the transvections leave no
subspace of `Kⁿ` invariant other than `0` and `Kⁿ`, so by Kolchin's theorem the vectors fixed by a
unipotent normal subgroup form all of `Kⁿ`, and the subgroup is trivial. -/
theorem isReductiveAlgGroup (n : ℕ) (F : Type u) [Field F] :
    IsReductiveAlgGroup (GeneralLinearGroups.{u, u} n F) :=
  isReductiveAlgGroup_of_irreducible _ fun K _ _ _ W hW =>
    eq_bot_or_eq_top_of_transvections W fun i j hij v hv =>
      hW (Properties.transvectionGL i j hij 1)
        (by rw [MatrixAlgGroup.points_generalLinear]; exact Subgroup.mem_top _) v hv

end Catalogue.GeneralLinearGroups
