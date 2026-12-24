import OpenTanuki.AlgebraicGroups.Triangular
import Catalogue.Properties.TriangularLieAlgebras

/-! The catalogue's Lie algebras of upper triangular matrices are Lie algebras of triangular matrix
groups. The strictly upper triangular matrices `𝔫_n(F)` form the Lie algebra of the unipotent
subgroup `U_n`, and the trace-zero upper triangular matrices `𝔟_n(F)` form the Lie algebra of
`B_n ∩ SL_n`, the upper triangular matrices of determinant one. The Lie algebra of the Borel
subgroup `B_n` itself is all upper triangular matrices, one dimension more than `𝔟_n(F)`. Both
identifications send each basis element of the record to its basis matrix: the matrix unit `E_ij`
for `i < j`, and `E_tt - E_{t+1,t+1}`. The Lie ring and Lie algebra structures of the record are
the instances `TriangularLieAlgebras.instLieRing` and `TriangularLieAlgebras.instLieAlgebra` of the
catalogue's property module, built with `StructAlg.lieRing` from this matrix realization. -/

namespace OpenTanuki.AlgebraicGroups

open Matrix Catalogue Catalogue.TriangularLieAlgebras

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

namespace MatrixAlgGroup

section Helpers

variable {n : ℕ} {R : Type*} [CommRing R]

private theorem triEntry_eq (M : Matrix (Fin n) (Fin n) R) {i j : ℕ} (hi : i < n) (hj : j < n) :
    entry M i j = M ⟨i, hi⟩ ⟨j, hj⟩ := by
  rw [entry, Finset.sum_eq_single ⟨i, hi⟩ (fun r _ hr => Finset.sum_eq_zero fun s _ => by
    rw [ite_eq_right fun h => hr (Fin.ext h.1)]) (by simp)]
  rw [Finset.sum_eq_single ⟨j, hj⟩ (fun s _ hs => by
    rw [ite_eq_right fun h => hs (Fin.ext h.2)]) (by simp)]
  simp

private theorem triEntry_add (M N : Matrix (Fin n) (Fin n) R) (i j : ℕ) :
    entry (M + N) i j = entry M i j + entry N i j := by
  simp only [entry, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
    split_ifs <;> simp

private theorem triEntry_smul (c : R) (M : Matrix (Fin n) (Fin n) R) (i j : ℕ) :
    entry (c • M) i j = c * entry M i j := by
  simp only [entry, Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
    split_ifs <;> simp

private theorem triEntry_sub (M N : Matrix (Fin n) (Fin n) R) (i j : ℕ) :
    entry (M - N) i j = entry M i j - entry N i j := by
  simp only [entry, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by
    split_ifs <;> simp

private theorem triCoord_add (c : ℕ) (M N : Matrix (Fin n) (Fin n) R) :
    coord c (M + N) = coord c M + coord c N := by
  unfold coord
  split_ifs
  · exact triEntry_add M N _ _
  · simp only [triEntry_add, Finset.sum_add_distrib]

private theorem triCoord_smul (c : ℕ) (r : R) (M : Matrix (Fin n) (Fin n) R) :
    coord c (r • M) = r * coord c M := by
  unfold coord
  split_ifs
  · exact triEntry_smul r M _ _
  · simp only [triEntry_smul, Finset.mul_sum]

private theorem triCoord_sub (c : ℕ) (M N : Matrix (Fin n) (Fin n) R) :
    coord c (M - N) = coord c M - coord c N := by
  unfold coord
  split_ifs
  · exact triEntry_sub M N _ _
  · simp only [triEntry_sub, Finset.sum_sub_distrib]

private theorem triCoord_sum {ι : Type*} (c : ℕ) (s : Finset ι) (g : ι → R)
    (M : ι → Matrix (Fin n) (Fin n) R) :
    coord c (∑ a ∈ s, g a • M a) = ∑ a ∈ s, g a * coord c (M a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h0 := triCoord_smul (n := n) c (0 : R) 0
    simp only [zero_smul, zero_mul] at h0
    simpa using h0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, triCoord_add, triCoord_smul, ih]

private theorem triDim_false : dim n false = n * (n - 1) / 2 + (n - 1) := by
  rcases n with _ | k
  · rfl
  · have e : (k + 1) * (k + 1 + 1) = (k + 1) * (k + 1 - 1) + (k + 1) * 2 := by
      rw [Nat.add_sub_cancel]; ring
    simp only [dim, Bool.false_eq_true, ↓reduceIte, e,
      Nat.add_mul_div_right _ _ (show 0 < 2 by norm_num)]
    omega

private theorem trace_unitMat {t : ℕ} (ht : t < n) : (unitMat n R t t).trace = 1 := by
  rw [Matrix.trace, Finset.sum_eq_single ⟨t, ht⟩]
  · simp [unitMat]
  · intro r _ hr
    simp only [Matrix.diag_apply, unitMat]
    rw [ite_eq_right]
    rintro ⟨h, -⟩
    exact hr (Fin.ext h)
  · simp

/-- The basis matrices of `𝔟_n` have trace zero. -/
private theorem trace_basisMat (a : Fin (dim n false)) : (basisMat n R a).trace = 0 := by
  by_cases ha : (a : ℕ) < n * (n - 1) / 2
  · rw [Matrix.trace]
    exact Finset.sum_eq_zero fun r _ => basisMat_strictUpper ha r r le_rfl
  · have ht : (a : ℕ) - n * (n - 1) / 2 + 1 < n := by
      have := lt_of_lt_of_eq a.isLt (triDim_false (n := n))
      omega
    simp only [basisMat, ha, ↓reduceIte]
    rw [Matrix.trace_sub, trace_unitMat (by omega), trace_unitMat ht, sub_self]

/-- An upper triangular matrix of trace zero whose coordinates along the basis of `𝔟_n` all vanish
is zero. -/
private theorem eq_zero_of_coord_eq_zero (Y : Matrix (Fin n) (Fin n) R)
    (hu : ∀ r s : Fin n, s < r → Y r s = 0) (ht : Y.trace = 0)
    (hc : ∀ c : Fin (dim n false), coord (c : ℕ) Y = 0) : Y = 0 := by
  have hN : ∀ c : ℕ, c < n * (n - 1) / 2 + (n - 1) → coord c Y = 0 := fun c hc' =>
    hc ⟨c, by rw [triDim_false]; exact hc'⟩
  have hoff : ∀ r s : Fin n, (r : ℕ) < s → Y r s = 0 := by
    intro r s hrs
    obtain ⟨c₀, hc₀, hget⟩ := List.getElem_of_mem (mem_pairs.mpr ⟨hrs, s.2⟩ :
      ((r : ℕ), (s : ℕ)) ∈ pairs n)
    have hc₀' : c₀ < n * (n - 1) / 2 := by rw [← length_pairs]; exact hc₀
    have hgd : (pairs n).getD c₀ (0, 0) = ((r : ℕ), (s : ℕ)) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hc₀, Option.getD_some, hget]
    have := hN c₀ (by omega)
    simp only [coord, hc₀', ↓reduceIte, hgd] at this
    rwa [triEntry_eq Y r.2 s.2] at this
  have hpart : ∀ t : ℕ, t + 1 < n → ∑ l ∈ Finset.range (t + 1), entry Y l l = 0 := by
    intro t ht'
    have := hN (n * (n - 1) / 2 + t) (by omega)
    simpa only [coord, show ¬(n * (n - 1) / 2 + t < n * (n - 1) / 2) by omega, ↓reduceIte,
      Nat.add_sub_cancel_left] using this
  have htr : ∑ l ∈ Finset.range n, entry Y l l = 0 := by
    rw [← ht, Finset.sum_range, Matrix.trace]
    exact Finset.sum_congr rfl fun r _ => triEntry_eq Y r.2 r.2
  have hdiag : ∀ r : Fin n, Y r r = 0 := by
    intro r
    have key : entry Y r r = 0 := by
      rcases Nat.lt_or_ge ((r : ℕ) + 1) n with h | h
      · rcases Nat.eq_zero_or_pos (r : ℕ) with h0 | h0
        · have := hpart 0 (by omega)
          rw [Finset.sum_range_one] at this
          rwa [h0]
        · have h1 := hpart r h
          have h2 := hpart ((r : ℕ) - 1) (by omega)
          rw [Finset.sum_range_succ] at h1
          rw [Nat.sub_add_cancel h0] at h2
          rwa [h2, zero_add] at h1
      · have hr : (r : ℕ) + 1 = n := by omega
        have h3 : ∑ l ∈ Finset.range ((r : ℕ) + 1), entry Y l l = 0 := by
          rw [hr]
          exact htr
        rw [Finset.sum_range_succ] at h3
        rcases Nat.eq_zero_or_pos (r : ℕ) with h0 | h0
        · rw [h0, Finset.sum_range_zero, zero_add] at h3
          rwa [h0]
        · have h2 := hpart ((r : ℕ) - 1) (by omega)
          rw [Nat.sub_add_cancel h0] at h2
          rwa [h2, zero_add] at h3
    rwa [triEntry_eq Y r.2 r.2] at key
  ext r s
  rcases lt_trichotomy r s with h | h | h
  · exact hoff r s h
  · subst h
    exact hdiag r
  · exact hu r s h

end Helpers

section Unipotent

private theorem unipotent_hmem (n : ℕ) (F : Type u) [Field F] (a : Fin (dim n true)) :
    basisMat n F a ∈ (unipotent.{u, u} F n).lieAlgebra F := by
  have ha : (a : ℕ) < n * (n - 1) / 2 := by
    have := a.2
    simpa [dim] using this
  rw [mem_lieAlgebra_unipotent]
  exact ⟨fun r s hrs => basisMat_strictUpper ha r s (le_of_lt hrs),
    fun r => basisMat_strictUpper ha r r le_rfl⟩

private theorem unipotent_hspan (n : ℕ) (F : Type u) [Field F] (X : Matrix (Fin n) (Fin n) F)
    (hX : X ∈ (unipotent.{u, u} F n).lieAlgebra F) :
    ∃ c : Fin (dim n true) → F, ∑ a, c a • basisMat n F a = X := by
  rw [mem_lieAlgebra_unipotent] at hX
  refine ⟨fun a => coord a X, sum_coord_smul_basisMat true X fun r s hsr => ?_⟩
  rcases lt_or_eq_of_le hsr with h | h
  · exact hX.1 h
  · rw [h]
    exact hX.2 r

/-- `𝔫_n(F)` in the catalogue's basis of matrix units `E_ij`, `i < j`, is the Lie algebra of the
unipotent subgroup, sending each basis element to its matrix unit. -/
noncomputable def unipotentLieEquiv (n : ℕ) (F : Type u) [Field F] :
    TriangularLieAlgebras n true F ≃ₗ⁅F⁆ (unipotent.{u, u} F n).lieAlgebra F :=
  lieEquivOfCommutators (isLie n true F).1 (isLie n true F).leibniz _ (fun a => basisMat n F a)
    (tensor_commutator true) (basisMat_linearIndependent true) (unipotent_hmem n F)
    (unipotent_hspan n F)

/-- The isomorphism `unipotentLieEquiv` sends the `a`-th basis element of `𝔫_n(F)` to the `a`-th
basis matrix. -/
theorem unipotentLieEquiv_basis (n : ℕ) (F : Type u) [Field F] (a : Fin (dim n true)) :
    ((unipotentLieEquiv n F (TriangularLieAlgebras.basis n true F a) :
      (unipotent.{u, u} F n).lieAlgebra F) : Matrix (Fin n) (Fin n) F) = basisMat n F a :=
  lieEquivOfCommutators_basis _ _ _ _ _ _ _ _ _

/-- The Lie algebra of the unipotent group `U_n` over `F` is `𝔫_n(F)`. -/
noncomputable def lieAlgebraEquiv_unipotent (n : ℕ) (F : Type u) [Field F] :
    (unipotent.{u, u} F n).lieAlgebra F ≃ₗ⁅F⁆ TriangularLieAlgebras n true F :=
  (unipotentLieEquiv n F).symm

end Unipotent

section BorelSpecialLinear

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The upper triangular matrices of determinant one, `B_n ∩ SL_n`. -/
noncomputable def borelSpecialLinear : MatrixAlgGroup.{u, v} R n :=
  (borel.{u, v} R n).inf (specialLinear.{u, v} R n)

variable (S : Type v) [CommRing S] [Algebra R S]

/-- The points of `B_n ∩ SL_n` are the upper triangular matrices of determinant one. -/
theorem mem_points_borelSpecialLinear (g : GL (Fin n) S) :
    g ∈ (borelSpecialLinear.{u, v} R n).points S ↔ g.val.BlockTriangular id ∧ g.val.det = 1 := by
  rw [borelSpecialLinear, points_inf, Subgroup.mem_inf, mem_points_borel, mem_points_specialLinear]

/-- The Lie algebra of `B_n ∩ SL_n` consists of the upper triangular matrices of trace zero. -/
theorem mem_lieAlgebra_borelSpecialLinear (X : Matrix (Fin n) (Fin n) S) :
    X ∈ (borelSpecialLinear.{u, v} R n).lieAlgebra S ↔ X.BlockTriangular id ∧ X.trace = 0 := by
  rw [borelSpecialLinear, lieAlgebra_inf, LieSubalgebra.mem_inf, mem_lieAlgebra_borel,
    lieAlgebra_specialLinear]
  exact Iff.rfl

private theorem borelSpecialLinear_hmem (n : ℕ) (F : Type u) [Field F] (a : Fin (dim n false)) :
    basisMat n F a ∈ (borelSpecialLinear.{u, u} F n).lieAlgebra F := by
  rw [mem_lieAlgebra_borelSpecialLinear]
  exact ⟨fun r s hrs => basisMat_upper _ r s hrs, trace_basisMat a⟩

private theorem borelSpecialLinear_hspan (n : ℕ) (F : Type u) [Field F]
    (X : Matrix (Fin n) (Fin n) F) (hX : X ∈ (borelSpecialLinear.{u, u} F n).lieAlgebra F) :
    ∃ c : Fin (dim n false) → F, ∑ a, c a • basisMat n F a = X := by
  rw [mem_lieAlgebra_borelSpecialLinear] at hX
  refine ⟨fun a => coord a X, ?_⟩
  set Y := X - ∑ a : Fin (dim n false), coord (a : ℕ) X • basisMat n F a with hY
  have hYc : ∀ c : Fin (dim n false), coord (c : ℕ) Y = 0 := fun c => by
    rw [hY, triCoord_sub, triCoord_sum (c : ℕ) Finset.univ
      (fun a : Fin (dim n false) => coord (a : ℕ) X) (fun a : Fin (dim n false) => basisMat n F a)]
    simp only [coord_basisMat, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, sub_self]
  have hYu : ∀ r s : Fin n, s < r → Y r s = 0 := fun r s h => by
    rw [hY, Matrix.sub_apply, Matrix.sum_apply, hX.1 h]
    simp only [Matrix.smul_apply, basisMat_upper _ r s h, smul_zero, Finset.sum_const_zero,
      sub_zero]
  have hYt : Y.trace = 0 := by
    rw [hY, Matrix.trace_sub, Matrix.trace_sum, hX.2]
    simp only [Matrix.trace_smul, trace_basisMat, smul_zero, Finset.sum_const_zero, sub_zero]
  have h0 := eq_zero_of_coord_eq_zero Y hYu hYt hYc
  rw [hY, sub_eq_zero] at h0
  exact h0.symm

/-- `𝔟_n(F)` in the catalogue's basis, the matrix units `E_ij` for `i < j` followed by
`E_tt - E_{t+1,t+1}`, is the Lie algebra of `B_n ∩ SL_n`, sending each basis element to its basis
matrix. -/
noncomputable def borelSpecialLinearLieEquiv (n : ℕ) (F : Type u) [Field F] :
    TriangularLieAlgebras n false F ≃ₗ⁅F⁆ (borelSpecialLinear.{u, u} F n).lieAlgebra F :=
  lieEquivOfCommutators (isLie n false F).1 (isLie n false F).leibniz _ (fun a => basisMat n F a)
    (tensor_commutator false) (basisMat_linearIndependent false) (borelSpecialLinear_hmem n F)
    (borelSpecialLinear_hspan n F)

/-- The isomorphism `borelSpecialLinearLieEquiv` sends the `a`-th basis element of `𝔟_n(F)` to the
`a`-th basis matrix. -/
theorem borelSpecialLinearLieEquiv_basis (n : ℕ) (F : Type u) [Field F] (a : Fin (dim n false)) :
    ((borelSpecialLinearLieEquiv n F (TriangularLieAlgebras.basis n false F a) :
      (borelSpecialLinear.{u, u} F n).lieAlgebra F) : Matrix (Fin n) (Fin n) F) =
        basisMat n F a :=
  lieEquivOfCommutators_basis _ _ _ _ _ _ _ _ _

/-- The Lie algebra of the group `B_n ∩ SL_n` of upper triangular matrices of determinant one over
`F` is `𝔟_n(F)`. -/
noncomputable def lieAlgebraEquiv_borelSpecialLinear (n : ℕ) (F : Type u) [Field F] :
    (borelSpecialLinear.{u, u} F n).lieAlgebra F ≃ₗ⁅F⁆ TriangularLieAlgebras n false F :=
  (borelSpecialLinearLieEquiv n F).symm

end BorelSpecialLinear

end MatrixAlgGroup

end OpenTanuki.AlgebraicGroups
