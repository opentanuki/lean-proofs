import Catalogue.BorelSubgroupsOverFiniteFields
import Catalogue.RankHelpers.UnitriangularGroups
/-! The order of the Borel subgroup `B_n(q)` of the invertible upper triangular matrices over a
finite field `K` with `q` elements. Such a matrix is determined by its `n` diagonal entries,
which are nonzero because the determinant is their product, and by its `n(n-1)/2` arbitrary
entries above the diagonal, so `|B_n(q)| = (q - 1)^n q^{n(n-1)/2}`. -/

namespace Catalogue.BorelSubgroupsOverFiniteFields

open OpenTanuki.AlgebraicGroups Matrix UnitriangularGroupsOverFiniteFields

/-- Let `K` be a finite field with `q` elements. Then the Borel subgroup `B_n(q)` has
`(q - 1)^n q^{n(n-1)/2}` elements. -/
theorem natCard_eq (n : ℕ) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) :
    Nat.card (BorelSubgroupsOverFiniteFields n K) = (q - 1) ^ n * q ^ (n * (n - 1) / 2) := by
  classical
  have hdiag : ∀ g : BorelSubgroupsOverFiniteFields n K, ∀ i, (g : GL (Fin n) K).val i i ≠ 0 := by
    intro g i hi
    have hb := (MatrixAlgGroup.mem_points_borel _ _ _).mp g.2
    have hdet := (Matrix.isUnit_iff_isUnit_det _).mp (g : GL (Fin n) K).isUnit
    rw [det_of_isUpperTriangular hb] at hdet
    exact hdet.ne_zero (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  let e : BorelSubgroupsOverFiniteFields n K ≃ (Fin n → Kˣ) × (Above n → K) :=
    { toFun := fun g =>
        (fun i => Units.mk0 _ (hdiag g i), fun p => (g : GL (Fin n) K).val p.1.1 p.1.2)
      invFun := fun x => ⟨GeneralLinearGroup.mkOfDetNeZero (upperMatrix (fun i => (x.1 i : K)) x.2)
          (by rw [det_upperMatrix]; exact Finset.prod_ne_zero_iff.mpr fun i _ => (x.1 i).ne_zero),
        (MatrixAlgGroup.mem_points_borel _ _ _).mpr (upperMatrix_blockTriangular _ _)⟩
      left_inv := fun g => by
        have hb := (MatrixAlgGroup.mem_points_borel _ _ _).mp g.2
        apply Subtype.ext
        apply Units.ext
        ext i j
        simp only [GeneralLinearGroup.mkOfDetNeZero, upperMatrix]
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h]
        · simp
        · simp [not_lt.mpr h.le, (ne_of_lt h).symm, hb h]
      right_inv := fun x => by
        refine Prod.ext ?_ ?_
        · funext i
          ext
          simp [GeneralLinearGroup.mkOfDetNeZero, upperMatrix]
        · funext ⟨⟨i, j⟩, h⟩
          simp [GeneralLinearGroup.mkOfDetNeZero, upperMatrix, h] }
  rw [Nat.card_congr e, Nat.card_prod, Nat.card_fun, Nat.card_fun, natCard_above, Nat.card_fin,
    Nat.card_eq_fintype_card (α := K), hq, Nat.card_eq_fintype_card (α := Kˣ),
    Fintype.card_units, hq]

end Catalogue.BorelSubgroupsOverFiniteFields
