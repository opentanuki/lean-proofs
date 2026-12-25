import Catalogue.UnitriangularGroupsOverFiniteFields
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.SetTheory.Cardinal.Finite

/-! The order of the unitriangular group `UT_n(q)` over a finite field `K` with `q` elements. A
unitriangular matrix is determined by its `n(n-1)/2` entries above the diagonal, which are
arbitrary, so `|UT_n(q)| = q^{n(n-1)/2}`. The upper triangular matrices with a given diagonal and
given entries above it are built here once, for this count and for that of the Borel subgroups. -/

namespace Catalogue.UnitriangularGroupsOverFiniteFields

open OpenTanuki.AlgebraicGroups Matrix

/-- The positions `(i, j)` above the diagonal of an `n × n` matrix, those with `i < j`. -/
abbrev Above (n : ℕ) : Type := {p : Fin n × Fin n // p.1 < p.2}

/-- An `n × n` matrix has `n(n-1)/2` positions above the diagonal. -/
theorem natCard_above (n : ℕ) : Nat.card (Above n) = n * (n - 1) / 2 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  have h1 : ∀ i : Fin n, (∑ j : Fin n, if i < j then 1 else 0) = n - 1 - i := by
    intro i
    rw [← Finset.card_filter, ← Fin.card_Ioi]
    congr 1
    ext j
    simp
  simp only [h1]
  rw [Fin.sum_univ_eq_sum_range (fun i => n - 1 - i), ← Finset.sum_range_id]
  exact Finset.sum_range_reflect (fun i => i) n

/-- The upper triangular matrix with the diagonal `d`, the entries `f` above the diagonal, and
zeros below it. -/
def upperMatrix {n : ℕ} {K : Type} [Field K] (d : Fin n → K) (f : Above n → K) :
    Matrix (Fin n) (Fin n) K :=
  Matrix.of fun i j => if h : i < j then f ⟨(i, j), h⟩ else if i = j then d i else 0

/-- The matrix `upperMatrix d f` is upper triangular. -/
theorem upperMatrix_blockTriangular {n : ℕ} {K : Type} [Field K] (d : Fin n → K)
    (f : Above n → K) : (upperMatrix d f).BlockTriangular id := by
  intro i j hij
  simp only [id] at hij
  simp [upperMatrix, not_lt.mpr hij.le, (ne_of_lt hij).symm]

/-- The determinant of `upperMatrix d f` is the product of the diagonal entries `d i`. -/
theorem det_upperMatrix {n : ℕ} {K : Type} [Field K] (d : Fin n → K) (f : Above n → K) :
    (upperMatrix d f).det = ∏ i, d i := by
  rw [det_of_isUpperTriangular (upperMatrix_blockTriangular d f)]
  simp [upperMatrix]

/-- Let `K` be a finite field with `q` elements. Then the unitriangular group `UT_n(q)` has
`q^{n(n-1)/2}` elements. -/
theorem natCard_eq (n : ℕ) (K : Type) [Field K] [Fintype K] {q : ℕ} (hq : Fintype.card K = q) :
    Nat.card (UnitriangularGroupsOverFiniteFields n K) = q ^ (n * (n - 1) / 2) := by
  classical
  let e : UnitriangularGroupsOverFiniteFields n K ≃ (Above n → K) :=
    { toFun := fun g p => (g : GL (Fin n) K).val p.1.1 p.1.2
      invFun := fun f => ⟨GeneralLinearGroup.mkOfDetNeZero (upperMatrix (fun _ => 1) f)
          (by rw [det_upperMatrix]; simp),
        (MatrixAlgGroup.mem_points_unipotent _ _ _).mpr
          ⟨upperMatrix_blockTriangular _ f, fun i => by simp [upperMatrix]⟩⟩
      left_inv := fun g => by
        obtain ⟨hb, hd⟩ := (MatrixAlgGroup.mem_points_unipotent _ _ _).mp g.2
        apply Subtype.ext
        apply Units.ext
        ext i j
        simp only [GeneralLinearGroup.mkOfDetNeZero, upperMatrix]
        rcases lt_trichotomy i j with h | rfl | h
        · simp [h]
        · simp [hd i]
        · simp [not_lt.mpr h.le, (ne_of_lt h).symm, hb h]
      right_inv := fun f => by
        ext ⟨⟨i, j⟩, h⟩
        simp [GeneralLinearGroup.mkOfDetNeZero, upperMatrix, h] }
  rw [Nat.card_congr e, Nat.card_fun, natCard_above, Nat.card_eq_fintype_card, hq]

end Catalogue.UnitriangularGroupsOverFiniteFields
