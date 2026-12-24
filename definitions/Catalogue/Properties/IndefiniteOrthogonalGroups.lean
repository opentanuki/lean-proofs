import Catalogue.IndefiniteOrthogonalGroups
import Catalogue.Properties.Families.OrthogonalGroups

/-! The properties of the indefinite orthogonal groups `O(p, q)`, the isometry groups of the form
`η = diag(1^p, (-1)^q)`, that the record O000856 asserts.

* `O(p, q)` is not abelian over a nonzero commutative ring for `p ≥ 3`
  (`not_isAbelianAlgGroup`).
* `O(p, q)` with `p + q ≥ 1` over a field of characteristic other than `2` is not connected
  (`not_isConnectedAlgGroup`).
* `O(p, q)` over `ℝ` with `p, q ≥ 1` is not compact (`not_isCompactAlgGroup`). -/

namespace Catalogue.IndefiniteOrthogonalGroups

open OpenTanuki.AlgebraicGroups Catalogue.Properties Catalogue.Properties.OrthogonalGroups Matrix

universe u

/-- Let `p ≥ 3`, let `q ≥ 0`, and let `R` be a nonzero commutative ring. Then the indefinite
orthogonal group `O(p, q)` over `R` is not abelian: the quarter turns in the planes of the first
two and of the second and third coordinates preserve `η` and do not commute. -/
theorem not_isAbelianAlgGroup {p : ℕ} (hp : 3 ≤ p) (q : ℕ) (R : Type u) [CommRing R]
    [Nontrivial R] : ¬ IsAbelianAlgGroup (IndefiniteOrthogonalGroups.{u, u} p q R) := by
  obtain ⟨i, j, k, hi, hj, hk, hij, hjk, hik⟩ := exists_three_distinct (m := p + q) (by omega)
  have he : ∀ a : Fin (p + q), (a : ℕ) < 3 → indefiniteSigns (S := R) p q a = 1 :=
    fun a ha => by
      unfold indefiniteSigns
      split_ifs with h
      · rfl
      · omega
  rw [IndefiniteOrthogonalGroups, indefiniteForm_eq_diagonal]
  refine not_isAbelianAlgGroup_of_mem
    (formUnit_mem_formIsometry _ (indefiniteSigns_mul_self p q) _
      (quarterTurn_form i j _ (by rw [he i (by omega), he j (by omega)])))
    (formUnit_mem_formIsometry _ (indefiniteSigns_mul_self p q) _
      (quarterTurn_form j k _ (by rw [he j (by omega), he k (by omega)])))
    fun h => quarterTurn_mul_quarterTurn_ne (S := R) hij hjk hik ?_
  simpa using congrArg (fun g : GL (Fin (p + q)) R => (g : Matrix (Fin (p + q)) (Fin (p + q)) R)) h

/-- Let `p + q ≥ 1`, and let `F` be a field of characteristic other than `2`. Then the indefinite
orthogonal group `O(p, q)` over `F` is not connected. -/
theorem not_isConnectedAlgGroup {p q : ℕ} (hpq : 1 ≤ p + q) (F : Type u) [Field F]
    (h2 : (2 : F) ≠ 0) : ¬ IsConnectedAlgGroup (IndefiniteOrthogonalGroups.{u, u} p q F) := by
  rw [IndefiniteOrthogonalGroups, indefiniteForm_eq_diagonal]
  exact not_isConnectedAlgGroup_formIsometry h2 _
    (by rw [← indefiniteForm_eq_diagonal]; exact MatrixAlgGroup.isUnit_det_indefiniteForm p q)
    (formUnit _ (indefiniteSigns_mul_self p q) (diagReflection ⟨0, by omega⟩)
      (diagReflection_form _ _))
    (formUnit_mem_formIsometry _ _ _ _) (by rw [formUnit_val, det_diagReflection])

/-- Let `p, q ≥ 1`. Then the indefinite orthogonal group `O(p, q)` over `ℝ` is not compact: it
contains the boosts in the first and the last coordinate, whose entry `(1, 1)` is unbounded. -/
theorem not_isCompactAlgGroup {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ¬ IsCompactAlgGroup (IndefiniteOrthogonalGroups.{0, 0} p q ℝ) := by
  set i : Fin (p + q) := ⟨0, by omega⟩
  set j : Fin (p + q) := ⟨p + q - 1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]; omega
  have hi : indefiniteSigns (S := ℝ) p q i = 1 := by
    unfold indefiniteSigns
    split_ifs with h
    · rfl
    · exact absurd h (by simp [i]; omega)
  have hj : indefiniteSigns (S := ℝ) p q j = -1 := by
    unfold indefiniteSigns
    split_ifs with h
    · exact absurd h (by simp [j]; omega)
    · rfl
  rw [IndefiniteOrthogonalGroups, indefiniteForm_eq_diagonal]
  refine not_isCompactAlgGroup_of_unbounded i i fun C => ?_
  obtain ⟨c, s, hcs, hC⟩ := exists_hyperbolic C
  obtain ⟨A, hA, -, hAii⟩ := exists_boost (indefiniteSigns p q) hij hi hj c s hcs
  exact ⟨A, ⟨formUnit _ (indefiniteSigns_mul_self p q) A hA, formUnit_mem_formIsometry _ _ _ _,
    rfl⟩, hAii ▸ hC⟩

end Catalogue.IndefiniteOrthogonalGroups
