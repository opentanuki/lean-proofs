import OpenTanuki.AlgebraicGroups.Classical
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.IsDiag

/-! Matrix groups cut out by prescribing the entries of the identity at a set of positions: the
Borel subgroup of upper triangular matrices, the unipotent subgroup of upper unitriangular
matrices, the maximal torus of diagonal matrices, and the Heisenberg group of degree `m + 2`, the
unitriangular matrices whose entries above the diagonal lie in the first row or the last column.
Their points are Mathlib's block-triangular and diagonal matrices, and their Lie algebras consist
of the matrices vanishing at the prescribed positions. The matrix units `E_{0,i}`, `E_{i,m+1}`, and
`E_{0,m+1}` form a basis of the Lie algebra of the Heisenberg group whose only nonzero products are
`E_{0,i} E_{i,m+1} = E_{0,m+1}`. -/

namespace OpenTanuki.AlgebraicGroups

open Matrix MvPolynomial TrivSqZeroExt GroupTheory.Coordinates

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

namespace MatrixAlgGroup

section Pattern

variable {R : Type u} [CommRing R] {n : ℕ} (P : Fin n → Fin n → Prop) [DecidableRel P]

/-- The equations prescribing the entries of the identity matrix at the positions where `P`
holds. -/
noncomputable def patternEquations : Fin (n * n) → MvPolynomial (Fin (n * n + 1)) R :=
  vecOfMatrix (Matrix.of fun i j =>
    if P i j then matrixVariables R Fin.castSucc i j - C ((1 : Matrix (Fin n) (Fin n) R) i j)
    else 0)

/-- The property of agreeing with the identity at the positions where `P` holds. -/
def AgreesWithOne {S : Type*} [CommRing S] (A : Matrix (Fin n) (Fin n) S) : Prop :=
  ∀ i j, P i j → A i j = (1 : Matrix (Fin n) (Fin n) S) i j

theorem satisfies_patternEquations_iff {S : Type*} [CommRing S] [Algebra R S]
    (g : GL (Fin n) S) : Satisfies (patternEquations (R := R) P) g ↔ AgreesWithOne P g.val := by
  have hv : ∀ i j, aeval (coordinates g) (matrixVariables R (n := n) Fin.castSucc i j) =
      g.val i j := fun i j => congrFun (congrFun (aeval_matrixVariables_coordinates g) i) j
  have h1 : ∀ i j, algebraMap R S ((1 : Matrix (Fin n) (Fin n) R) i j) =
      (1 : Matrix (Fin n) (Fin n) S) i j := fun i j => by
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  have key : (aeval (coordinates g) : _ →ₐ[R] S).mapMatrix (Matrix.of fun i j =>
      if P i j then matrixVariables R Fin.castSucc i j - C ((1 : Matrix (Fin n) (Fin n) R) i j)
      else 0) = Matrix.of fun i j => if P i j then g.val i j - (1 : Matrix _ _ S) i j else 0 := by
    ext i j
    simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply]
    split_ifs
    · rw [map_sub, aeval_C, hv, h1]
    · exact map_zero _
  rw [patternEquations, satisfies_vecOfMatrix_iff, key]
  constructor
  · intro h i j hij
    have := congrFun (congrFun h i) j
    simpa only [Matrix.of_apply, hij, ite_true, Matrix.zero_apply, sub_eq_zero] using this
  · intro h
    ext i j
    simp only [Matrix.of_apply, Matrix.zero_apply]
    split_ifs with hij
    · rw [h i j hij, sub_self]
    · rfl

omit [DecidableRel P] in
/-- `1 + εX` agrees with the identity at the positions where `P` holds exactly when `X` vanishes
there. -/
theorem agreesWithOne_tangentMatrix_iff {S : Type*} [CommRing S] (X : Matrix (Fin n) (Fin n) S) :
    AgreesWithOne P (tangentMatrix X) ↔ ∀ i j, P i j → X i j = 0 := by
  have h1 : ∀ i j, (1 : Matrix (Fin n) (Fin n) (DualNumber S)) i j =
      inl ((1 : Matrix (Fin n) (Fin n) S) i j) := fun i j => by
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
  rw [tangentMatrix_apply, h1, add_eq_left]
  exact ⟨fun h => inr_injective (h.trans (inr_zero S).symm), fun h => by rw [h, inr_zero]⟩

/-- The subgroup of invertible matrices agreeing with the identity at the positions where `P`
holds, given closure under products and inverses. -/
def patternSubgroup (S : Type*) [CommRing S]
    (hmul : ∀ A B : Matrix (Fin n) (Fin n) S, AgreesWithOne P A → AgreesWithOne P B →
      AgreesWithOne P (A * B))
    (hinv : ∀ g : GL (Fin n) S, AgreesWithOne P g.val → AgreesWithOne P (g⁻¹).val) :
    Subgroup (GL (Fin n) S) where
  carrier := {g | AgreesWithOne P g.val}
  one_mem' := fun _ _ _ => rfl
  mul_mem' := fun hg hh => hmul _ _ hg hh
  inv_mem' := fun hg => hinv _ hg

/-- The matrix group of invertible matrices agreeing with the identity at the positions where `P`
holds, given closure under products and inverses over every coefficient algebra. -/
noncomputable def patternGroup
    (hmul : ∀ (S : Type v) [CommRing S] (A B : Matrix (Fin n) (Fin n) S), AgreesWithOne P A →
      AgreesWithOne P B → AgreesWithOne P (A * B))
    (hinv : ∀ (S : Type v) [CommRing S] (g : GL (Fin n) S), AgreesWithOne P g.val →
      AgreesWithOne P (g⁻¹).val) : MatrixAlgGroup.{u, v} R n :=
  ofSubgroups (patternEquations (R := R) P)
    (fun S _ _ => patternSubgroup P S (hmul S) (hinv S))
    (fun S _ _ g => by rw [satisfies_patternEquations_iff]; rfl)

variable {P}
variable (hmul : ∀ (S : Type v) [CommRing S] (A B : Matrix (Fin n) (Fin n) S), AgreesWithOne P A →
      AgreesWithOne P B → AgreesWithOne P (A * B))
    (hinv : ∀ (S : Type v) [CommRing S] (g : GL (Fin n) S), AgreesWithOne P g.val →
      AgreesWithOne P (g⁻¹).val)
    (S : Type v) [CommRing S] [Algebra R S]

theorem mem_points_patternGroup (g : GL (Fin n) S) :
    g ∈ (patternGroup (R := R) P hmul hinv).points S ↔ AgreesWithOne P g.val := by
  rw [patternGroup, points_ofSubgroups]
  rfl

/-- The Lie algebra of a pattern group consists of the matrices vanishing at the prescribed
positions. -/
theorem mem_lieAlgebra_patternGroup (X : Matrix (Fin n) (Fin n) S) :
    X ∈ (patternGroup (R := R) P hmul hinv).lieAlgebra S ↔ ∀ i j, P i j → X i j = 0 := by
  rw [mem_lieAlgebra, mem_points_patternGroup, tangentUnit_val, agreesWithOne_tangentMatrix_iff]

end Pattern

section Borel

variable {n : ℕ}

private theorem agrees_lt_iff {S : Type*} [CommRing S] (A : Matrix (Fin n) (Fin n) S) :
    AgreesWithOne (fun i j : Fin n => j < i) A ↔ A.BlockTriangular id := by
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun h => ?_
  rw [Matrix.one_apply_ne (ne_of_gt h)]

private theorem borel_mul (S : Type*) [CommRing S] (A B : Matrix (Fin n) (Fin n) S)
    (hA : AgreesWithOne (fun i j : Fin n => j < i) A)
    (hB : AgreesWithOne (fun i j : Fin n => j < i) B) :
    AgreesWithOne (fun i j : Fin n => j < i) (A * B) := by
  rw [agrees_lt_iff] at hA hB ⊢
  exact hA.mul hB

private theorem borel_inv (S : Type*) [CommRing S] (g : GL (Fin n) S)
    (hg : AgreesWithOne (fun i j : Fin n => j < i) g.val) :
    AgreesWithOne (fun i j : Fin n => j < i) (g⁻¹).val := by
  rw [agrees_lt_iff] at hg ⊢
  have := g.invertible
  rw [coe_units_inv]
  exact Matrix.blockTriangular_inv_of_blockTriangular hg

variable (R : Type u) [CommRing R]

/-- The Borel subgroup of upper triangular matrices. -/
noncomputable def borel (n : ℕ) : MatrixAlgGroup.{u, v} R n :=
  patternGroup (fun i j : Fin n => j < i) (fun S _ => borel_mul S) (fun S _ => borel_inv S)

variable (S : Type v) [CommRing S] [Algebra R S]

/-- The points of the Borel subgroup are the invertible upper triangular matrices, Mathlib's
block-triangular matrices for the identity order. -/
theorem mem_points_borel (g : GL (Fin n) S) :
    g ∈ (borel.{u, v} R n).points S ↔ g.val.BlockTriangular id := by
  rw [borel, mem_points_patternGroup, agrees_lt_iff]

/-- The Lie algebra of the Borel subgroup consists of the upper triangular matrices. -/
theorem mem_lieAlgebra_borel (X : Matrix (Fin n) (Fin n) S) :
    X ∈ (borel.{u, v} R n).lieAlgebra S ↔ X.BlockTriangular id := by
  rw [borel, mem_lieAlgebra_patternGroup]
  rfl

end Borel

section Unipotent

variable {n : ℕ}

private theorem agrees_le_iff {S : Type*} [CommRing S] (A : Matrix (Fin n) (Fin n) S) :
    AgreesWithOne (fun i j : Fin n => j ≤ i) A ↔ A.BlockTriangular id ∧ ∀ i, A i i = 1 := by
  constructor
  · intro h
    exact ⟨fun i j hij => (h i j hij.le).trans (Matrix.one_apply_ne (ne_of_gt hij)),
      fun i => (h i i le_rfl).trans (Matrix.one_apply_eq i)⟩
  · rintro ⟨ht, hd⟩ i j hij
    rcases hij.lt_or_eq with hlt | rfl
    · rw [ht hlt, Matrix.one_apply_ne (ne_of_gt hlt)]
    · rw [hd, Matrix.one_apply_eq]

private theorem unipotent_mul (S : Type*) [CommRing S] (A B : Matrix (Fin n) (Fin n) S)
    (hA : AgreesWithOne (fun i j : Fin n => j ≤ i) A)
    (hB : AgreesWithOne (fun i j : Fin n => j ≤ i) B) :
    AgreesWithOne (fun i j : Fin n => j ≤ i) (A * B) := by
  rw [agrees_le_iff] at hA hB ⊢
  refine ⟨hA.1.mul hB.1, fun i => ?_⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · rw [hA.2, hB.2, mul_one]
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [hA.1 h, zero_mul]
    · rw [hB.1 h, mul_zero]
  · simp

private theorem unipotent_inv (S : Type*) [CommRing S] (g : GL (Fin n) S)
    (hg : AgreesWithOne (fun i j : Fin n => j ≤ i) g.val) :
    AgreesWithOne (fun i j : Fin n => j ≤ i) (g⁻¹).val := by
  rw [agrees_le_iff] at hg ⊢
  have ht : (g⁻¹).val.BlockTriangular id := by
    have := g.invertible
    rw [coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hg.1
  refine ⟨ht, fun i => ?_⟩
  have h1 : ((g⁻¹).val * g.val) i i = (1 : Matrix (Fin n) (Fin n) S) i i := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  rw [Matrix.mul_apply, Matrix.one_apply_eq, Finset.sum_eq_single i] at h1
  · rwa [hg.2, mul_one] at h1
  · intro k _ hk
    rcases lt_or_gt_of_ne hk with h | h
    · rw [ht h, zero_mul]
    · rw [hg.1 h, mul_zero]
  · simp

variable (R : Type u) [CommRing R]

/-- The unipotent subgroup of upper unitriangular matrices. -/
noncomputable def unipotent (n : ℕ) : MatrixAlgGroup.{u, v} R n :=
  patternGroup (fun i j : Fin n => j ≤ i) (fun S _ => unipotent_mul S) (fun S _ => unipotent_inv S)

variable (S : Type v) [CommRing S] [Algebra R S]

/-- The points of the unipotent subgroup are the upper triangular matrices with ones on the
diagonal. -/
theorem mem_points_unipotent (g : GL (Fin n) S) :
    g ∈ (unipotent.{u, v} R n).points S ↔ g.val.BlockTriangular id ∧ ∀ i, g.val i i = 1 := by
  rw [unipotent, mem_points_patternGroup, agrees_le_iff]

/-- The Lie algebra of the unipotent subgroup consists of the strictly upper triangular
matrices. -/
theorem mem_lieAlgebra_unipotent (X : Matrix (Fin n) (Fin n) S) :
    X ∈ (unipotent.{u, v} R n).lieAlgebra S ↔ X.BlockTriangular id ∧ ∀ i, X i i = 0 := by
  rw [unipotent, mem_lieAlgebra_patternGroup]
  exact ⟨fun h => ⟨fun i j hij => h i j hij.le, fun i => h i i le_rfl⟩,
    fun h i j hij => (hij.lt_or_eq).elim (fun hlt => h.1 hlt) (fun he => he ▸ h.2 i)⟩

/-- The points of the unipotent subgroup have determinant one. -/
theorem det_eq_one_of_mem_points_unipotent (g : GL (Fin n) S)
    (hg : g ∈ (unipotent.{u, v} R n).points S) : g.val.det = 1 := by
  rw [mem_points_unipotent] at hg
  rw [Matrix.det_of_isUpperTriangular hg.1]
  simp [hg.2]

end Unipotent

section Torus

variable {n : ℕ}

private theorem agrees_ne_iff {S : Type*} [CommRing S] (A : Matrix (Fin n) (Fin n) S) :
    AgreesWithOne (fun i j : Fin n => i ≠ j) A ↔ A.IsDiag := by
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun h => ?_
  rw [Matrix.one_apply_ne h]

private theorem torus_mul (S : Type*) [CommRing S] (A B : Matrix (Fin n) (Fin n) S)
    (hA : AgreesWithOne (fun i j : Fin n => i ≠ j) A)
    (hB : AgreesWithOne (fun i j : Fin n => i ≠ j) B) :
    AgreesWithOne (fun i j : Fin n => i ≠ j) (A * B) := by
  rw [agrees_ne_iff] at hA hB ⊢
  rw [← hA.diagonal_diag, ← hB.diagonal_diag, diagonal_mul_diagonal]
  exact isDiag_diagonal _

private theorem torus_inv (S : Type*) [CommRing S] (g : GL (Fin n) S)
    (hg : AgreesWithOne (fun i j : Fin n => i ≠ j) g.val) :
    AgreesWithOne (fun i j : Fin n => i ≠ j) (g⁻¹).val := by
  rw [agrees_ne_iff] at hg ⊢
  have := g.invertible
  have hu : g.val.BlockTriangular id := fun i j h => hg (ne_of_gt h)
  have hl : g.val.BlockTriangular OrderDual.toDual := fun i j h => hg (fun e => by
    rw [e] at h
    exact lt_irrefl _ h)
  have hu' := Matrix.blockTriangular_inv_of_blockTriangular hu
  have hl' := Matrix.blockTriangular_inv_of_blockTriangular hl
  rw [coe_units_inv]
  intro i j hij
  rcases lt_or_gt_of_ne hij with h | h
  · exact hl' (show OrderDual.toDual j < OrderDual.toDual i from h)
  · exact hu' h

variable (R : Type u) [CommRing R]

/-- The maximal torus of diagonal matrices. -/
noncomputable def torus (n : ℕ) : MatrixAlgGroup.{u, v} R n :=
  patternGroup (fun i j : Fin n => i ≠ j) (fun S _ => torus_mul S) (fun S _ => torus_inv S)

variable (S : Type v) [CommRing S] [Algebra R S]

/-- The points of the torus are the invertible diagonal matrices. -/
theorem mem_points_torus (g : GL (Fin n) S) :
    g ∈ (torus.{u, v} R n).points S ↔ g.val.IsDiag := by
  rw [torus, mem_points_patternGroup, agrees_ne_iff]

/-- The Lie algebra of the torus consists of the diagonal matrices. -/
theorem mem_lieAlgebra_torus (X : Matrix (Fin n) (Fin n) S) :
    X ∈ (torus.{u, v} R n).lieAlgebra S ↔ X.IsDiag := by
  rw [torus, mem_lieAlgebra_patternGroup]
  rfl

end Torus

section Heisenberg

variable {m : ℕ}

/-- The positions above the diagonal in the first row or the last column of a matrix of degree
`m + 2`, where the entries of a Heisenberg matrix are free. -/
def HeisenbergFree (i j : Fin (m + 2)) : Prop :=
  (i : ℕ) < j ∧ ((i : ℕ) = 0 ∨ (j : ℕ) = m + 1)

instance : DecidableRel (HeisenbergFree (m := m)) := fun _ _ => by
  unfold HeisenbergFree
  infer_instance

private theorem free_trans {i k j : Fin (m + 2)} (hik : HeisenbergFree i k)
    (hkj : HeisenbergFree k j) : (i : ℕ) = 0 ∧ (j : ℕ) = m + 1 := by
  unfold HeisenbergFree at hik hkj
  have := j.isLt
  omega

private theorem heisenberg_mul (S : Type*) [CommRing S] (A B : Matrix (Fin (m + 2)) (Fin (m + 2)) S)
    (hA : AgreesWithOne (fun i j => ¬HeisenbergFree i j) A)
    (hB : AgreesWithOne (fun i j => ¬HeisenbergFree i j) B) :
    AgreesWithOne (fun i j => ¬HeisenbergFree i j) (A * B) := by
  intro i j hij
  have key : ∀ k, A i k * B k j = (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) S) i k *
      (1 : Matrix (Fin (m + 2)) (Fin (m + 2)) S) k j := by
    intro k
    by_cases hik : HeisenbergFree i k
    · have hkj : ¬HeisenbergFree k j := fun hkj => hij (by
        obtain ⟨h1, h2⟩ := free_trans hik hkj
        exact ⟨by omega, Or.inl h1⟩)
      have hne : k ≠ j := fun h => hij (h ▸ hik)
      rw [hB k j hkj, Matrix.one_apply_ne hne, mul_zero, mul_zero]
    · rw [hA i k hik]
      by_cases hki : i = k
      · subst hki
        rw [hB i j hij]
      · rw [Matrix.one_apply_ne hki, zero_mul, zero_mul]
  rw [Matrix.mul_apply, Finset.sum_congr rfl fun k _ => key k, ← Matrix.mul_apply, Matrix.one_mul]

private theorem heisenberg_inv (S : Type*) [CommRing S] (g : GL (Fin (m + 2)) S)
    (hg : AgreesWithOne (fun i j => ¬HeisenbergFree i j) g.val) :
    AgreesWithOne (fun i j => ¬HeisenbergFree i j) (g⁻¹).val := by
  set A := g.val - 1 with hAdef
  have hA : ∀ i j, ¬HeisenbergFree i j → A i j = 0 := fun i j h => by
    rw [hAdef, Matrix.sub_apply, hg i j h, sub_self]
  have hA2 : ∀ i j : Fin (m + 2), ¬((i : ℕ) = 0 ∧ (j : ℕ) = m + 1) → (A * A) i j = 0 := by
    intro i j hij
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hik : HeisenbergFree i k
    · by_cases hkj : HeisenbergFree k j
      · exact absurd (free_trans hik hkj) hij
      · rw [hA k j hkj, mul_zero]
    · rw [hA i k hik, zero_mul]
  have hA3 : A * A * A = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (i : ℕ) = 0 ∧ (k : ℕ) = m + 1
    · have : ¬HeisenbergFree k j := by
        unfold HeisenbergFree
        have := j.isLt
        omega
      rw [hA k j this, mul_zero]
    · rw [hA2 i k hk, zero_mul]
  have hg1 : g.val = 1 + A := by rw [hAdef, add_sub_cancel]
  have hC : g.val * (1 - A + A * A) = 1 := by
    rw [hg1]
    have : (1 + A) * (1 - A + A * A) = 1 + A * A * A := by noncomm_ring
    rw [this, hA3, add_zero]
  have hinv : (g⁻¹).val = 1 - A + A * A := by
    calc (g⁻¹).val = (g⁻¹).val * (g.val * (1 - A + A * A)) := by rw [hC, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          Matrix.one_mul]
  intro i j hij
  have hij' : ¬((i : ℕ) = 0 ∧ (j : ℕ) = m + 1) := fun h => hij ⟨by omega, Or.inl h.1⟩
  rw [hinv, Matrix.add_apply, Matrix.sub_apply, hA i j hij, hA2 i j hij', sub_zero, add_zero]

variable (R : Type u) [CommRing R]

/-- The Heisenberg group of degree `m + 2`: the invertible matrices that agree with the identity
except at the positions above the diagonal in the first row or the last column,
`[[1, x, z], [0, I, y], [0, 0, 1]]`. -/
noncomputable def heisenberg (m : ℕ) : MatrixAlgGroup.{u, v} R (m + 2) :=
  patternGroup (fun i j => ¬HeisenbergFree i j) (fun S _ => heisenberg_mul S)
    (fun S _ => heisenberg_inv S)

variable (S : Type v) [CommRing S] [Algebra R S]

theorem mem_points_heisenberg (g : GL (Fin (m + 2)) S) :
    g ∈ (heisenberg.{u, v} R m).points S ↔
      ∀ i j, ¬HeisenbergFree i j → g.val i j = (1 : Matrix _ _ S) i j := by
  rw [heisenberg, mem_points_patternGroup]
  rfl

/-- The Lie algebra of the Heisenberg group consists of the matrices supported on the positions
above the diagonal in the first row or the last column. -/
theorem mem_lieAlgebra_heisenberg (X : Matrix (Fin (m + 2)) (Fin (m + 2)) S) :
    X ∈ (heisenberg.{u, v} R m).lieAlgebra S ↔ ∀ i j, ¬HeisenbergFree i j → X i j = 0 := by
  rw [heisenberg, mem_lieAlgebra_patternGroup]

end Heisenberg

section HeisenbergLie

variable {m : ℕ}

/-- The position of the matrix unit of the `k`-th basis element `x_1, …, x_m, y_1, …, y_m, z` of
the Heisenberg Lie algebra: `x_i` at `(0, i)`, `y_i` at `(i, m + 1)`, and `z` at `(0, m + 1)`. -/
def heisenbergPos (m : ℕ) (k : Fin (2 * m + 1)) : Fin (m + 2) × Fin (m + 2) :=
  if h : (k : ℕ) < m then (⟨0, by omega⟩, ⟨(k : ℕ) + 1, by omega⟩)
  else if (k : ℕ) < 2 * m then (⟨(k : ℕ) - m + 1, by have := k.isLt; omega⟩, ⟨m + 1, by omega⟩)
  else (⟨0, by omega⟩, ⟨m + 1, by omega⟩)

private theorem heisenbergPos_fst (k : Fin (2 * m + 1)) :
    ((heisenbergPos m k).1 : ℕ) = if (k : ℕ) < m then 0 else if (k : ℕ) < 2 * m then (k : ℕ) - m + 1
      else 0 := by
  unfold heisenbergPos
  split_ifs <;> rfl

private theorem heisenbergPos_snd (k : Fin (2 * m + 1)) :
    ((heisenbergPos m k).2 : ℕ) = if (k : ℕ) < m then (k : ℕ) + 1 else m + 1 := by
  unfold heisenbergPos
  split_ifs <;> rfl

private theorem heisenbergPos_free (k : Fin (2 * m + 1)) :
    HeisenbergFree (heisenbergPos m k).1 (heisenbergPos m k).2 := by
  unfold HeisenbergFree
  rw [heisenbergPos_fst, heisenbergPos_snd]
  have := k.isLt
  split_ifs <;> omega

private theorem heisenbergPos_injective : Function.Injective (heisenbergPos m) := by
  intro a b h
  have h1 := congrArg (fun p => (p.1 : ℕ)) h
  have h2 := congrArg (fun p => (p.2 : ℕ)) h
  simp only [heisenbergPos_fst, heisenbergPos_snd] at h1 h2
  have := a.isLt
  have := b.isLt
  apply Fin.ext
  split_ifs at h1 h2 <;> omega

private theorem heisenbergPos_eq_iff {k : Fin (2 * m + 1)} {i j : Fin (m + 2)} :
    heisenbergPos m k = (i, j) ↔
      ((heisenbergPos m k).1 : ℕ) = i ∧ ((heisenbergPos m k).2 : ℕ) = j := by
  rw [Prod.ext_iff, Fin.ext_iff, Fin.ext_iff]

private theorem heisenbergPos_surjective {i j : Fin (m + 2)} (h : HeisenbergFree i j) :
    ∃ k, heisenbergPos m k = (i, j) := by
  unfold HeisenbergFree at h
  have hj := j.isLt
  by_cases hjm : (j : ℕ) = m + 1
  · by_cases hi0 : (i : ℕ) = 0
    · refine ⟨⟨2 * m, by omega⟩, heisenbergPos_eq_iff.mpr ⟨?_, ?_⟩⟩ <;>
        simp only [heisenbergPos_fst, heisenbergPos_snd] <;> split_ifs <;> omega
    · refine ⟨⟨(i : ℕ) - 1 + m, by omega⟩, heisenbergPos_eq_iff.mpr ⟨?_, ?_⟩⟩ <;>
        simp only [heisenbergPos_fst, heisenbergPos_snd] <;> split_ifs <;> omega
  · refine ⟨⟨(j : ℕ) - 1, by omega⟩, heisenbergPos_eq_iff.mpr ⟨?_, ?_⟩⟩ <;>
      simp only [heisenbergPos_fst, heisenbergPos_snd] <;> split_ifs <;> omega

/-- The matrix unit of the `k`-th basis element of the Heisenberg Lie algebra. -/
def heisenbergMatrix (R : Type*) [CommRing R] (m : ℕ) (k : Fin (2 * m + 1)) :
    Matrix (Fin (m + 2)) (Fin (m + 2)) R :=
  Matrix.single (heisenbergPos m k).1 (heisenbergPos m k).2 1

private theorem heisenbergPos_link (a b : Fin (2 * m + 1)) :
    (heisenbergPos m a).2 = (heisenbergPos m b).1 ↔ (a : ℕ) < m ∧ (b : ℕ) = a + m := by
  rw [Fin.ext_iff, heisenbergPos_fst, heisenbergPos_snd]
  have := b.isLt
  by_cases h1 : (a : ℕ) < m <;> by_cases h2 : (b : ℕ) < m <;> by_cases h3 : (b : ℕ) < 2 * m <;>
    simp [h1, h2, h3] <;> omega

/-- The product of two Heisenberg basis matrices is `E_{0,m+1}` for `x_i y_i` and zero otherwise. -/
theorem heisenbergMatrix_mul {R : Type*} [CommRing R] (a b : Fin (2 * m + 1)) :
    heisenbergMatrix R m a * heisenbergMatrix R m b =
      if (a : ℕ) < m ∧ (b : ℕ) = a + m then heisenbergMatrix R m ⟨2 * m, by omega⟩ else 0 := by
  unfold heisenbergMatrix
  split_ifs with hc
  · rw [(heisenbergPos_link a b).mpr hc, Matrix.single_mul_single_same, mul_one]
    congr 1 <;> apply Fin.ext <;> simp only [heisenbergPos_fst, heisenbergPos_snd] <;>
      split_ifs <;> omega
  · apply Matrix.single_mul_single_of_ne
    exact mt (heisenbergPos_link a b).mp hc

/-- The `a`-th Heisenberg basis matrix has entry `δ_ab` at the position of the `b`-th. -/
theorem heisenberg_entries (F : Type*) [Field F] (a b : Fin (2 * m + 1)) :
    heisenbergMatrix F m a (heisenbergPos m b).1 (heisenbergPos m b).2 = if a = b then 1 else 0 := by
  rw [heisenbergMatrix, Matrix.single_apply]
  by_cases h : a = b
  · subst h
    simp
  · have : ¬((heisenbergPos m a).1 = (heisenbergPos m b).1 ∧
        (heisenbergPos m a).2 = (heisenbergPos m b).2) := fun h' =>
      h (heisenbergPos_injective (Prod.ext h'.1 h'.2))
    rw [ite_eq_right this, ite_eq_right h]

/-- The Heisenberg basis matrices lie in the Lie algebra of the Heisenberg group. -/
theorem heisenberg_hmem (F : Type u) [Field F] (c : Fin (2 * m + 1)) :
    heisenbergMatrix F m c ∈ (heisenberg.{u, u} F m).lieAlgebra F := by
  rw [mem_lieAlgebra_heisenberg]
  intro i j hij
  rw [heisenbergMatrix, Matrix.single_apply, ite_eq_right]
  rintro ⟨rfl, rfl⟩
  exact hij (heisenbergPos_free c)

/-- The Heisenberg basis matrices span the Lie algebra of the Heisenberg group. -/
theorem heisenberg_hspan (F : Type u) [Field F] (X : Matrix (Fin (m + 2)) (Fin (m + 2)) F)
    (hX : X ∈ (heisenberg.{u, u} F m).lieAlgebra F) :
    ∃ c : Fin (2 * m + 1) → F, ∑ a, c a • heisenbergMatrix F m a = X := by
  rw [mem_lieAlgebra_heisenberg] at hX
  refine ⟨fun k => X (heisenbergPos m k).1 (heisenbergPos m k).2, ?_⟩
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, heisenbergMatrix,
    Matrix.single_apply, mul_ite, mul_one, mul_zero]
  by_cases hf : HeisenbergFree i j
  · obtain ⟨k, hk⟩ := heisenbergPos_surjective hf
    rw [Finset.sum_eq_single k]
    · rw [hk]
      simp
    · intro b _ hb
      rw [ite_eq_right]
      rintro ⟨h1, h2⟩
      exact hb (heisenbergPos_injective (hk.trans (Prod.ext h1 h2).symm).symm)
    · simp
  · rw [hX i j hf]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [ite_eq_right]
    rintro ⟨rfl, rfl⟩
    exact hf (heisenbergPos_free k)

end HeisenbergLie

end MatrixAlgGroup

end OpenTanuki.AlgebraicGroups
