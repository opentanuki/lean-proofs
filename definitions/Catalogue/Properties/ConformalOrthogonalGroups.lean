import Catalogue.ConformalOrthogonalGroups
import Catalogue.Properties.Families.OrthogonalGroups
import Catalogue.Properties.Support.UnprovedFoundations

/-! The properties of the conformal orthogonal groups `CO_n`, the invertible matrices `A` with
`AᵀA = c 1` for a scalar `c`, that the record O000867 asserts.

* `CO_1` is abelian (`isAbelianAlgGroup`), and `CO_n` is not abelian over a nonzero commutative
  ring for `n ≥ 3` (`not_isAbelianAlgGroup`).
* `CO_n` over a field of characteristic other than `2` is reductive (`isReductiveAlgGroup`): the
  coordinate reflections and the quarter turns act irreducibly over an algebraically closed field,
  so by Kolchin's theorem every unipotent normal subgroup is trivial. -/

namespace Catalogue.ConformalOrthogonalGroups

open OpenTanuki.AlgebraicGroups Catalogue.Properties Catalogue.Properties.OrthogonalGroups Matrix

universe u v

/-- Let `R` be a commutative ring. Then the conformal orthogonal group `CO_1` over `R` is
abelian. -/
theorem isAbelianAlgGroup (R : Type u) [CommRing R] :
    IsAbelianAlgGroup (ConformalOrthogonalGroups.{u, v} 1 R) :=
  isAbelianAlgGroup_of_one _

/-- Let `n ≥ 3`, and let `R` be a nonzero commutative ring. Then the conformal orthogonal group
`CO_n` over `R` is not abelian: the quarter turns in the planes of the first two and of the second
and third coordinates are orthogonal, so they lie in `CO_n`, and they do not commute. -/
theorem not_isAbelianAlgGroup {n : ℕ} (hn : 3 ≤ n) (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsAbelianAlgGroup (ConformalOrthogonalGroups.{u, u} n R) := by
  have h1 : ∀ k : Fin n, (fun _ => (1 : R)) k * (fun _ => (1 : R)) k = 1 := fun _ => one_mul 1
  obtain ⟨i, j, k, -, -, -, hij, hjk, hik⟩ := exists_three_distinct hn
  have hmem : ∀ {a b : Fin n},
      formUnit _ h1 (OrthogonalGroups.quarterTurn a b) (quarterTurn_form a b _ rfl) ∈
        (ConformalOrthogonalGroups.{u, u} n R).points R := fun {a b} => by
    rw [ConformalOrthogonalGroups, MatrixAlgGroup.points_conformalOrthogonal]
    refine ⟨1, ?_⟩
    have := quarterTurn_form (S := R) a b (fun _ => 1) rfl
    rw [← one_eq_diagonal, Matrix.mul_one] at this
    rw [formUnit_val, this, one_smul]
  refine not_isAbelianAlgGroup_of_mem (hmem (a := i) (b := j)) (hmem (a := j) (b := k))
    fun h => quarterTurn_mul_quarterTurn_ne (S := R) hij hjk hik ?_
  simpa using congrArg (fun g : GL (Fin n) R => (g : Matrix (Fin n) (Fin n) R)) h

/-- Let `n ≥ 0` and let `F` be a field of characteristic other than `2`. Then the conformal
orthogonal group `CO_n` over `F` is reductive: over every algebraically closed field `K` containing
`F` the coordinate reflections and the quarter turns, which are orthogonal, leave no subspace of
`Kⁿ` invariant other than `0` and `Kⁿ`, so by Kolchin's theorem every unipotent normal subgroup is
trivial. -/
theorem isReductiveAlgGroup (n : ℕ) (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    IsReductiveAlgGroup (ConformalOrthogonalGroups.{u, u} n F) :=
  isReductiveAlgGroup_of_irreducible _ fun K _ _ _ W hW =>
    eq_bot_or_eq_top_of_reflections (two_ne_zero_of_algebra h2) W
      (fun i v hv => by
        have hmem : reflDiagGL i ∈ (ConformalOrthogonalGroups.{u, u} n F).points K := by
          rw [MatrixAlgGroup.points_conformalOrthogonal]
          exact ⟨1, by rw [reflDiagGL_val, transpose_reflDiag, reflDiag_mul_self, one_smul]⟩
        exact hW _ hmem v hv)
      (fun i j hij v hv => hW (quarterTurnGL hij) (quarterTurnGL_mem_conformal hij) v hv)

end Catalogue.ConformalOrthogonalGroups
