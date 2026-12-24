import Catalogue.IndefiniteSpecialOrthogonalGroups
import Catalogue.Properties.Families.OrthogonalGroups

/-! The properties of the indefinite special orthogonal groups `SO(p, q)`, the isometries of
determinant `1` of the form `η = diag(1^p, (-1)^q)`, that the record O000857 asserts.

* `SO(p, q)` is not abelian over a nonzero commutative ring for `p ≥ 3`
  (`not_isAbelianAlgGroup`).
* `SO(p, q)` over `ℝ` with `p, q ≥ 1` is not compact (`not_isCompactAlgGroup`). -/

namespace Catalogue.IndefiniteSpecialOrthogonalGroups

open OpenTanuki.AlgebraicGroups Catalogue.Properties Catalogue.Properties.OrthogonalGroups Matrix

universe u

/-- Let `p ≥ 3`, let `q ≥ 0`, and let `R` be a nonzero commutative ring. Then the indefinite
special orthogonal group `SO(p, q)` over `R` is not abelian: the quarter turns in the planes of
the first two and of the second and third coordinates preserve `η`, have determinant `1`, and do
not commute. -/
theorem not_isAbelianAlgGroup {p : ℕ} (hp : 3 ≤ p) (q : ℕ) (R : Type u) [CommRing R]
    [Nontrivial R] : ¬ IsAbelianAlgGroup (IndefiniteSpecialOrthogonalGroups.{u, u} p q R) := by
  obtain ⟨i, j, k, hi, hj, hk, hij, hjk, hik⟩ := exists_three_distinct (m := p + q) (by omega)
  have he : ∀ a : Fin (p + q), (a : ℕ) < 3 → indefiniteSigns (S := R) p q a = 1 :=
    fun a ha => by
      unfold indefiniteSigns
      split_ifs with h
      · rfl
      · omega
  rw [IndefiniteSpecialOrthogonalGroups, indefiniteForm_eq_diagonal]
  refine not_isAbelianAlgGroup_of_mem
    (formUnit_mem_specialFormIsometry _ (indefiniteSigns_mul_self p q) _
      (quarterTurn_form i j _ (by rw [he i (by omega), he j (by omega)])) (det_quarterTurn hij))
    (formUnit_mem_specialFormIsometry _ (indefiniteSigns_mul_self p q) _
      (quarterTurn_form j k _ (by rw [he j (by omega), he k (by omega)])) (det_quarterTurn hjk))
    fun h => quarterTurn_mul_quarterTurn_ne (S := R) hij hjk hik ?_
  simpa using congrArg (fun g : GL (Fin (p + q)) R => (g : Matrix (Fin (p + q)) (Fin (p + q)) R)) h

/-- Let `p, q ≥ 1`. Then the indefinite special orthogonal group `SO(p, q)` over `ℝ` is not
compact: it contains the boosts in the first and the last coordinate, of determinant `1`, whose
entry `(1, 1)` is unbounded. -/
theorem not_isCompactAlgGroup {p q : ℕ} (hp : 1 ≤ p) (hq : 1 ≤ q) :
    ¬ IsCompactAlgGroup (IndefiniteSpecialOrthogonalGroups.{0, 0} p q ℝ) := by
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
  rw [IndefiniteSpecialOrthogonalGroups, indefiniteForm_eq_diagonal]
  refine not_isCompactAlgGroup_of_unbounded i i fun C => ?_
  obtain ⟨c, s, hcs, hC⟩ := exists_hyperbolic C
  obtain ⟨A, hA, hdet, hAii⟩ := exists_boost (indefiniteSigns p q) hij hi hj c s hcs
  exact ⟨A, ⟨formUnit _ (indefiniteSigns_mul_self p q) A hA,
    formUnit_mem_specialFormIsometry _ _ _ _ hdet, rfl⟩, hAii ▸ hC⟩

end Catalogue.IndefiniteSpecialOrthogonalGroups
