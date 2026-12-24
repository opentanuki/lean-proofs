import Catalogue.SpecialUnitaryGroups
import Catalogue.Properties.UnitaryGroups
import Catalogue.Properties.Support.UnprovedFoundationsUnitary

/-! The properties of the special unitary groups `SU(n)` that the record O000860 asserts. The group
`SU(n)` is the real algebraic group `SpecialUnitaryGroups n` of degree `n + n` whose points over a
commutative `ℝ`-algebra `S` are the points `g` of `U(n)` whose complex part `A + iB` has determinant
`1`; its real points are the real forms of the complex special unitary matrices.

* `SU(1)` is abelian (`isAbelianAlgGroup_one`).
* `SU(n)` is not abelian for `n ≥ 2` (`not_isAbelianAlgGroup`): the real forms of
  `diag(i, -i, 1, ..., 1)` and of the matrix that maps `e₁ ↦ e₂` and `e₂ ↦ -e₁` and fixes the other
  basis vectors do not commute.
* `SU(n)` is compact (`isCompactAlgGroup`).
* `SU(n)` is reductive (`isReductiveAlgGroup`): over an algebraically closed field its points
  form a group isomorphic to `SL_n`.

The record's claim that `SU(n)` is connected is not proved here. -/

namespace Catalogue.SpecialUnitaryGroups

open OpenTanuki OpenTanuki.AlgebraicGroups Catalogue.Properties Matrix

universe v

/-- Let `S` be a commutative `ℝ`-algebra. Then every point of `SU(n)` over `S` is a point of
`U(n)` over `S`. -/
theorem points_le_unitary (n : ℕ) (S : Type v) [CommRing S] [Algebra ℝ S] :
    (SpecialUnitaryGroups.{v} n).points S ≤ (UnitaryGroups.{v} n).points S := fun g hg =>
  ((MatrixAlgGroup.mem_points_specialUnitary S g).mp hg).1

/-- The special unitary group `SU(1)` is abelian: its points over every commutative `ℝ`-algebra
commute. -/
theorem isAbelianAlgGroup_one : IsAbelianAlgGroup (SpecialUnitaryGroups.{v} 1) :=
  IsAbelianAlgGroup.of_le (points_le_unitary 1) UnitaryGroups.isAbelianAlgGroup_one

/-- The diagonal matrix `diag(i, -i, 1, ..., 1)` of degree `m + 2`. -/
noncomputable def diagonalWitness (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  Matrix.diagonal fun k => if k = 0 then Complex.I else if k = 1 then -Complex.I else 1

/-- The matrix of degree `m + 2` that maps `e₁ ↦ e₂` and `e₂ ↦ -e₁` and fixes the other basis
vectors, the permutation matrix of the transposition of the first two coordinates times
`diag(1, -1, 1, ..., 1)`. -/
noncomputable def rotationWitness (m : ℕ) : Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ :=
  (Equiv.swap (0 : Fin (m + 2)) 1).permMatrix ℂ * Matrix.diagonal fun k => if k = 1 then -1 else 1

theorem diagonalWitness_mem (m : ℕ) :
    diagonalWitness m ∈ Matrix.specialUnitaryGroup (Fin (m + 2)) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨diagonal_mem_unitaryGroup fun k => by split_ifs <;> simp, ?_⟩
  rw [diagonalWitness, Matrix.det_diagonal, Fin.prod_univ_succ, Fin.prod_univ_succ]
  have hrest : ∏ i : Fin m, (if i.succ.succ = (0 : Fin (m + 2)) then Complex.I
      else if i.succ.succ = (1 : Fin (m + 2)) then -Complex.I else 1) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    have h0 : i.succ.succ ≠ (0 : Fin (m + 2)) := Fin.succ_ne_zero _
    have h1 : i.succ.succ ≠ (1 : Fin (m + 2)) := fun h =>
      Fin.succ_ne_zero i (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))
    simp [h0, h1]
  rw [hrest]
  simp

theorem rotationWitness_mem (m : ℕ) :
    rotationWitness m ∈ Matrix.specialUnitaryGroup (Fin (m + 2)) ℂ := by
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨mul_mem (permMatrix_mem_unitaryGroup _)
    (diagonal_mem_unitaryGroup fun k => by split_ifs <;> simp), ?_⟩
  rw [rotationWitness, Matrix.det_mul, Matrix.det_permutation,
    Equiv.Perm.sign_swap (by simp : (0 : Fin (m + 2)) ≠ 1), Matrix.det_diagonal, Fin.prod_univ_succ,
    Fin.prod_univ_succ]
  have hrest : ∏ i : Fin m, (if i.succ.succ = (1 : Fin (m + 2)) then (-1 : ℂ) else 1) = 1 := by
    refine Finset.prod_eq_one fun i _ => ?_
    have h1 : i.succ.succ ≠ (1 : Fin (m + 2)) := fun h =>
      Fin.succ_ne_zero i (Fin.succ_injective _ (h.trans Fin.succ_zero_eq_one.symm))
    simp [h1]
  rw [hrest]
  simp

/-- Let `n ≥ 2`. Then the special unitary group `SU(n)`, as a real algebraic group, is not
abelian: the real forms of the complex special unitary matrices `diag(i, -i, 1, ..., 1)` and of
the matrix that maps `e₁ ↦ e₂` and `e₂ ↦ -e₁` and fixes the other basis vectors are real points
that do not commute. -/
theorem not_isAbelianAlgGroup {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsAbelianAlgGroup (SpecialUnitaryGroups.{0} n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hD := diagonalWitness_mem m
  have hP := rotationWitness_mem m
  have hD' := (Matrix.mem_specialUnitaryGroup_iff.mp hD).1
  have hP' := (Matrix.mem_specialUnitaryGroup_iff.mp hP).1
  refine not_isAbelianAlgGroup_of_mem (S := ℝ) (g := complexRealFormUnit _ hD')
    (h := complexRealFormUnit _ hP')
    ((MatrixAlgGroup.mem_points_specialUnitary_real _).mpr ⟨_, hD, rfl⟩)
    ((MatrixAlgGroup.mem_points_specialUnitary_real _).mpr ⟨_, hP, rfl⟩)
    (complexRealFormUnit_mul_ne hD' hP' fun h => ?_)
  have := congrFun (congrFun h 1) 0
  simp [diagonalWitness, rotationWitness, Matrix.diagonal_mul, Matrix.mul_diagonal,
    PEquiv.toMatrix_apply, Complex.ext_iff] at this
  norm_num at this

/-- The special unitary group `SU(n)`, as a real algebraic group, is compact: its real points are
real orthogonal `2n × 2n` matrices. -/
theorem isCompactAlgGroup (n : ℕ) : IsCompactAlgGroup (SpecialUnitaryGroups.{0} n) :=
  isCompactAlgGroup_of_orthogonal _ fun g hg =>
    ((MatrixAlgGroup.mem_points_unitary ℝ g).mp (points_le_unitary n ℝ hg)).1

/-- Let `n ≥ 0`. Then the special unitary group `SU(n)`, a real algebraic group, is reductive: over
every algebraically closed field `K` containing `ℝ`, with a square root `ι` of `-1`, the map
`[[A, -B], [B, A]] ↦ A + ιB` is an isomorphism of its points onto `SL_n(K)`, which acts irreducibly
on `Kⁿ`, so by Kolchin's theorem every unipotent normal subgroup is trivial. -/
theorem isReductiveAlgGroup (n : ℕ) : IsReductiveAlgGroup (SpecialUnitaryGroups.{0} n) :=
  isReductiveAlgGroup_specialUnitary

end Catalogue.SpecialUnitaryGroups
