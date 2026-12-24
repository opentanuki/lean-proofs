import Catalogue.SpecialLinearGroupsOverTheIntegers
import Catalogue.Properties.Families.InfiniteFinitelyGeneratedGroups

/-! The properties of the special linear groups `SL_n(ℤ)` that the record O000883 asserts.

* `SL_1(ℤ)` is finite (`finite_one`), and `SL_n(ℤ)` is infinite for `n ≥ 2` (`infinite`).
* `SL_n(ℤ)` is not abelian for `n ≥ 2` (`not_isCommutative`).
* `SL_n(ℤ)` is not solvable for `n ≥ 2` (`not_isSolvableGroup`), since the matrices `I + 2E_12` and
  `I + 2E_21` generate a free subgroup of rank `2`.

The statements for `n ≥ 2` are reduced to `n = 2` through the embedding of `SL_2(ℤ)` into
`SL_n(ℤ)` by blocks. -/

namespace Catalogue.SpecialLinearGroupsOverTheIntegers

open Catalogue.Properties Catalogue.Properties.InfiniteGroups

/-- The special linear group `SL_1(ℤ)` is finite, since it consists of the identity alone. -/
theorem finite_one : Finite (SpecialLinearGroupsOverTheIntegers 1) := by
  have : Subsingleton (SpecialLinearGroupsOverTheIntegers 1) := by
    refine ⟨fun A B => Subtype.ext (Matrix.ext fun i j => ?_)⟩
    have hA := A.prop
    have hB := B.prop
    rw [Matrix.det_unique] at hA hB
    fin_cases i
    fin_cases j
    exact hA.trans hB.symm
  exact Finite.of_subsingleton

/-- The upper unitriangular matrix `[[1, m], [0, 1]]` of `SL_2(ℤ)`. -/
def upperTriangular (m : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, m; 0, 1], by simp [Matrix.det_fin_two]⟩

theorem upperTriangular_injective : Function.Injective upperTriangular := by
  intro a b h
  have := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
    (A : Matrix (Fin 2) (Fin 2) ℤ) 0 1) h
  simpa [upperTriangular] using this

/-- Let `n ≥ 2`. Then `SL_n(ℤ)` is infinite, since the matrices `I + mE_12` for `m ∈ ℤ` are
pairwise distinct. -/
theorem infinite {n : ℕ} (hn : 2 ≤ n) : Infinite (SpecialLinearGroupsOverTheIntegers n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
  exact Infinite.of_injective _ ((blockSL_injective k).comp upperTriangular_injective)

/-- Let `n ≥ 2`. Then `SL_n(ℤ)` is not abelian, since the elementary matrices `I + E_12` and
`I + E_21` do not commute. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsCommutative (SpecialLinearGroupsOverTheIntegers n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
  intro h
  let T : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩
  let L : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩
  have hcomm : T * L = L * T := blockSL_injective k (by
    rw [map_mul, map_mul]
    exact h.is_comm.comm _ _)
  have := congrArg (fun A : Matrix.SpecialLinearGroup (Fin 2) ℤ =>
    (A : Matrix (Fin 2) (Fin 2) ℤ) 0 0) hcomm
  change (!![1, 1; 0, 1] * !![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 =
    (!![1, 0; 1, 1] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) 0 0 at this
  simp [Matrix.mul_apply, Fin.sum_univ_two] at this

/-- Let `n ≥ 2`. Then `SL_n(ℤ)` is not solvable, since the matrices `I + 2E_12` and `I + 2E_21`
generate a free subgroup of rank `2`, which is not solvable. -/
theorem not_isSolvableGroup {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsSolvableGroup (SpecialLinearGroupsOverTheIntegers n) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 + k := ⟨n - 2, by omega⟩
  intro h
  have : Group.IsSolvable (Matrix.SpecialLinearGroup (Fin (2 + k)) ℤ) := h
  exact freeGroup_not_isSolvable (le_refl 2)
    (Group.isSolvable_of_isSolvable_injective (f := (blockSL k).comp (FreeGroup.lift pingPongMatrix))
      ((blockSL_injective k).comp pingPong_injective))

end Catalogue.SpecialLinearGroupsOverTheIntegers
