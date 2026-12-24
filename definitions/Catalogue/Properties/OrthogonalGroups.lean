import Catalogue.OrthogonalGroups
import Catalogue.OrthogonalLieAlgebras
import Catalogue.Properties.Families.OrthogonalGroups
import OpenTanuki.AlgebraicGroups.ClassicalLie

/-! The properties of the orthogonal groups `O_n`, the isometry groups of the form `AᵀA = 1`,
that the record O000853 asserts, and the identification of their Lie algebra with the record
O000201.

* `O_1` is abelian (`isAbelianAlgGroup`), and `O_n` is not abelian over a nonzero commutative
  ring for `n ≥ 3` (`not_isAbelianAlgGroup`).
* `O_n` with `n ≥ 1` over a field of characteristic other than `2` is not connected
  (`not_isConnectedAlgGroup`).
* `O_n` over `ℝ` is compact (`isCompactAlgGroup`).
* The Lie algebra of `O_n` over a field of characteristic other than `2` is `so_n(F)`
  (`nonempty_lieAlgebraEquiv`). -/

namespace Catalogue.OrthogonalGroups

open OpenTanuki.AlgebraicGroups Catalogue.Properties Catalogue.Properties.OrthogonalGroups Matrix

universe u v

/-- Let `R` be a commutative ring. Then the orthogonal group `O_1` over `R` is abelian. -/
theorem isAbelianAlgGroup (R : Type u) [CommRing R] :
    IsAbelianAlgGroup (OrthogonalGroups.{u, v} 1 R) :=
  isAbelianAlgGroup_of_one _

/-- Let `n ≥ 3`, and let `R` be a nonzero commutative ring. Then the orthogonal group `O_n` over
`R` is not abelian: the quarter turns in the planes of the first two and of the second and third
coordinates do not commute. -/
theorem not_isAbelianAlgGroup {n : ℕ} (hn : 3 ≤ n) (R : Type u) [CommRing R] [Nontrivial R] :
    ¬ IsAbelianAlgGroup (OrthogonalGroups.{u, u} n R) := by
  have h1 : ∀ k : Fin n, (fun _ => (1 : R)) k * (fun _ => (1 : R)) k = 1 := fun _ => one_mul 1
  obtain ⟨i, j, k, -, -, -, hij, hjk, hik⟩ := exists_three_distinct hn
  rw [OrthogonalGroups, one_eq_diagonal]
  refine not_isAbelianAlgGroup_of_mem
    (formUnit_mem_formIsometry _ h1 _ (quarterTurn_form i j _ rfl))
    (formUnit_mem_formIsometry _ h1 _ (quarterTurn_form j k _ rfl))
    fun h => quarterTurn_mul_quarterTurn_ne (S := R) hij hjk hik ?_
  simpa using congrArg (fun g : GL (Fin n) R => (g : Matrix (Fin n) (Fin n) R)) h

/-- Let `n ≥ 1`, and let `F` be a field of characteristic other than `2`. Then the orthogonal
group `O_n` over `F` is not connected. -/
theorem not_isConnectedAlgGroup {n : ℕ} (hn : 1 ≤ n) (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    ¬ IsConnectedAlgGroup (OrthogonalGroups.{u, u} n F) := by
  have h1 : ∀ k : Fin n, (fun _ => (1 : F)) k * (fun _ => (1 : F)) k = 1 := fun _ => one_mul 1
  rw [OrthogonalGroups, one_eq_diagonal]
  exact not_isConnectedAlgGroup_formIsometry h2 _ (by simp)
    (formUnit _ h1 (diagReflection ⟨0, by omega⟩) (diagReflection_form _ _))
    (formUnit_mem_formIsometry _ h1 _ _) (by rw [formUnit_val, det_diagReflection])

/-- The real points of `O_n` are the real matrices `A` with `AᵀA = 1`. -/
theorem realPoints_eq (n : ℕ) :
    realPoints (OrthogonalGroups.{0, 0} n ℝ) = {A | Aᵀ * A = 1} := by
  ext A
  constructor
  · rintro ⟨g, hg, rfl⟩
    have := (MatrixAlgGroup.mem_points_formIsometry _ ℝ).mp hg
    simpa using this
  · intro hA
    have hA' : Aᵀ * diagonal (fun _ => (1 : ℝ)) * A = diagonal fun _ => 1 := by
      rw [← one_eq_diagonal, Matrix.mul_one]
      exact hA
    refine ⟨formUnit _ (fun _ => one_mul 1) A hA', ?_, rfl⟩
    rw [OrthogonalGroups, one_eq_diagonal]
    exact formUnit_mem_formIsometry _ _ _ _

/-- The orthogonal group `O_n` over `ℝ` is compact. -/
theorem isCompactAlgGroup (n : ℕ) : IsCompactAlgGroup (OrthogonalGroups.{0, 0} n ℝ) := by
  refine isCompactAlgGroup_of_isClosed ?_ 1 ?_
  · rw [realPoints_eq]
    exact isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id) continuous_const
  · rw [realPoints_eq]
    intro A hA i j
    exact abs_apply_le_one hA i j

/-- Let `F` be a field of characteristic other than `2`. Then the Lie algebra of the orthogonal
group `O_n` over `F` is isomorphic to the orthogonal Lie algebra `so_n(F)`. -/
theorem nonempty_lieAlgebraEquiv (n : ℕ) (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    Nonempty ((OrthogonalGroups.{u, u} n F).lieAlgebra F ≃ₗ⁅F⁆ OrthogonalLieAlgebras n F) :=
  ⟨MatrixAlgGroup.lieAlgebraEquiv_orthogonal n F h2⟩

end Catalogue.OrthogonalGroups
