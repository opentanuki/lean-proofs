import OpenTanuki.Border.ModeFlattening
import OpenTanuki.Tensor.Young

/-! A one-box Young map gives rank and border rank flattenings. Over a field its rank
on nonzero vectors is the rank at a single basis vector. The integral rank at that
vector gives a uniform bound for use in an integer natural flattening. -/

namespace OpenTanuki

open Matrix Module

namespace Young.Extension

variable {shape larger : YoungDiagram} {m n k : ℕ}

/-- The tensor-power realization of the source Schur module. -/
abbrev sourceSchurModule (R : Type*) [CommRing R] (m : ℕ) (shape : YoungDiagram) :
    Submodule R ((↥shape.cells → Fin m) → R) :=
  LinearMap.range (source (m := m) R shape).mulVecLin

/-- The tensor-power realization of the target Schur module. -/
abbrev targetSchurModule (R : Type*) [CommRing R] (m : ℕ) (e : Extension shape larger) :
    Submodule R ((Option ↥shape.cells → Fin m) → R) :=
  LinearMap.range (e.target (m := m) R).mulVecLin

/-- Insertion followed by the target symmetrizer on the image of the source symmetrizer. -/
def schurMap {R : Type*} [CommRing R] (e : Extension shape larger) (a : Vec m R) :
    sourceSchurModule R m shape →ₗ[R] e.targetSchurModule R m :=
  (e.target (m := m) R).mulVecLin.rangeRestrict.comp
    ((insertMatrix (d := ↥shape.cells) a).mulVecLin.comp (sourceSchurModule R m shape).subtype)

private theorem matrix_mulVecLin_eq {R : Type*} [CommRing R] (e : Extension shape larger) (a : Vec m R) :
    (e.matrix a).mulVecLin = (e.targetSchurModule R m).subtype.comp
      ((e.schurMap a).comp (source (m := m) R shape).mulVecLin.rangeRestrict) := by
  rw [matrix, Matrix.mulVecLin_mul, Matrix.mulVecLin_mul]
  rfl

/-- The ambient coordinate matrix has the rank of the induced map on the Schur modules. -/
theorem matrix_rank_eq_schurMap {F : Type*} [Field F] (e : Extension shape larger) (a : Vec m F) :
    (e.matrix a).rank = finrank F (LinearMap.range (e.schurMap a)) := by
  rw [Matrix.rank, e.matrix_mulVecLin_eq, LinearMap.range_comp,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_rangeRestrict _),
    Submodule.finrank_map_subtype_eq]

private theorem exists_changeBasis {F : Type*} [Field F] (a : Vec m F) (ha : a ≠ 0) (i : Fin m) :
    ∃ G H : Matrix (Fin m) (Fin m) F,
      G * H = 1 ∧ H * G = 1 ∧ G.mulVec (Pi.single i 1) = a := by
  classical
  have hs : LinearIndepOn F id ({a} : Set (Vec m F)) :=
    (linearIndepOn_singleton_iff (R := F)).mpr ha
  let I := ↥(hs.extend (Set.subset_univ _))
  let B : Basis I F (Vec m F) := Basis.extend hs
  let : Finite I := Module.Finite.finite_basis B
  let : Fintype I := Fintype.ofFinite I
  let t : I := ⟨a, hs.subset_extend (Set.subset_univ _) (by simp)⟩
  have hI : Fintype.card I = m := by rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
  let b := Fintype.equivFinOfCardEq hI
  let e : Fin m ≃ I := (Equiv.swap i (b t)).trans b.symm
  have he : e i = t := by simp [e]
  let E := (Pi.basisFun F (Fin m)).equiv B e
  refine ⟨E.toLinearMap.toMatrix', E.symm.toLinearMap.toMatrix', ?_, ?_, ?_⟩
  · rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id]
  · rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]
  · rw [← Matrix.mulVecLin_apply, ← Matrix.toLin'_apply', Matrix.toLin'_toMatrix', LinearEquiv.coe_coe,
      ← Pi.basisFun_apply, Basis.equiv_apply, he]
    exact Basis.extend_apply_self hs t

/-- Every nonzero vector gives the same rank in a one-box Young map. -/
theorem matrix_rank_eq {F : Type*} [Field F] (e : Extension shape larger)
    (a : Vec m F) (ha : a ≠ 0) (i : Fin m) :
    (e.matrix a).rank = (e.matrix (Pi.single i (1 : F) : Vec m F)).rank := by
  obtain ⟨G, H, hGH, hHG, hG⟩ := exists_changeBasis a ha i
  have he := e.matrix_mul_tensorPower G (Pi.single i 1)
  rw [hG] at he
  apply le_antisymm
  · have h := congrArg (· * tensorPower ↥shape.cells H) he
    rw [Matrix.mul_assoc, ← tensorPower_mul, hGH, tensorPower_one, Matrix.mul_one] at h
    rw [h]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have h := congrArg (tensorPower (Option ↥shape.cells) H * ·) he
    rw [← Matrix.mul_assoc (tensorPower (Option ↥shape.cells) H) (tensorPower (Option ↥shape.cells) G),
      ← tensorPower_mul, hHG, tensorPower_one, Matrix.one_mul] at h
    rw [← h]
    exact (Matrix.rank_mul_le_right _ _).trans (Matrix.rank_mul_le_left _ _)

/-- The integer Young slices are the one-box maps of the coordinate vectors. -/
def slices (e : Extension shape larger) (i : Fin m) :
    Matrix (↥shape.cells → Fin m) (Option ↥shape.cells → Fin m) ℤ :=
  (e.matrix (Pi.single i (1 : ℤ) : Vec m ℤ)).transpose

private theorem cast_slices {R : Type*} [CommRing R] (e : Extension shape larger) (i : Fin m) :
    (e.slices i).map (Int.castRingHom R) = (e.matrix (Pi.single i (1 : R) : Vec m R)).transpose := by
  have h : (Int.castRingHom R) ∘ (Pi.single i (1 : ℤ) : Vec m ℤ) = (Pi.single i 1 : Vec m R) := by
    funext t
    simp [Pi.single_apply]
  change ((e.matrix (Pi.single i (1 : ℤ) : Vec m ℤ)).map (Int.castRingHom R)).transpose = _
  rw [e.matrix_map, h]

theorem sliceMatrix_eq {R : Type*} [CommRing R] (e : Extension shape larger) (a : Vec m R) :
    Tensor.sliceMatrix (fun j => (e.slices j).map (Int.castRingHom R)) a = (e.matrix a).transpose := by
  conv_rhs => rw [e.matrix_eq_sum a]
  funext u v
  simp only [Tensor.sliceMatrix, cast_slices, Matrix.transpose_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- The rank of a one-box Young map on a basis vector bounds its rank on any vector. -/
theorem matrix_rank_le {F : Type*} [Field F] (e : Extension shape larger) (a : Vec m F) (i : Fin m) :
    (e.matrix a).rank ≤ (e.matrix (Pi.single i (1 : F) : Vec m F)).rank := by
  by_cases ha : a = 0
  · rw [ha, e.matrix_eq_sum]
    simp
  · exact (e.matrix_rank_eq a ha i).le

/-- A Young flattening over a specified field uses the rank of its one-box map over that field. -/
theorem flatteningMethod {F : Type*} [Field F] (e : Extension shape larger) (i : Fin m) :
    FlatteningMethod (Tensor.sliceFlattening (n := n) (k := k)
      (fun j : Fin m => (e.slices j).map (Int.castRingHom F))) (e.matrix (Pi.single i (1 : F) : Vec m F)).rank := by
  refine sliceFlattening_method _ _ fun a => ?_
  rw [e.sliceMatrix_eq, Matrix.rank_transpose]
  exact e.matrix_rank_le a i

universe u

/-- The rational rank of a basis slice bounds each Young slice over every field. -/
theorem sliceMatrix_rank_le {F : Type*} [Field F] (e : Extension shape larger) (i : Fin m) (a : Vec m F) :
    (Tensor.sliceMatrix (fun j => (e.slices j).map (Int.castRingHom F)) a).rank ≤
      ((e.slices i).map (Int.castRingHom ℚ)).rank := by
  rw [e.sliceMatrix_eq, Matrix.rank_transpose]
  refine (e.matrix_rank_le a i).trans ?_
  rw [← Matrix.rank_transpose, ← e.cast_slices, ← matrix_rank_int_eq_rat]
  exact matrix_rank_intCast_le _ F

/-- A Young flattening with an exhibited integral factorization of its basis-vector slice. -/
def naturalFlatteningOfFactorization (e : Extension shape larger) (i : Fin m) {s : ℕ}
    (B : Matrix (↥shape.cells → Fin m) (Fin s) ℤ) (C : Matrix (Fin s) (Option ↥shape.cells → Fin m) ℤ)
    (h : B * C = e.slices i) :
    NaturalFlattening.{u} m n k ((↥shape.cells → Fin m) × Fin n)
      ((Option ↥shape.cells → Fin m) × Fin k) s :=
  NaturalFlattening.ofSlices e.slices s (by
    intro F _ a
    rw [e.sliceMatrix_eq, Matrix.rank_transpose]
    refine (e.matrix_rank_le a i).trans ?_
    rw [← Matrix.rank_transpose, ← e.cast_slices]
    rw [← h, Matrix.map_mul]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa only [Fintype.card_fin] using
      (B.map (Int.castRingHom F)).rank_le_card_width))

/-- A natural Young flattening with the pure-tensor bound given by the rank over the rationals. -/
noncomputable def naturalFlattening (e : Extension shape larger) (i : Fin m) :
    NaturalFlattening.{u} m n k ((↥shape.cells → Fin m) × Fin n)
      ((Option ↥shape.cells → Fin m) × Fin k) ((e.slices i).map (Int.castRingHom ℚ)).rank :=
  NaturalFlattening.ofSlices e.slices _ fun _ _ a => e.sliceMatrix_rank_le i a

/-- The Young flattening with a box added on the first and third modes and deleted on the second. -/
noncomputable def naturalFlatteningThree {β β' γ γ' : YoungDiagram} (e : Extension shape larger)
    (f : Extension β β') (g : Extension γ γ') (i : Fin m) (j : Fin n) (l : Fin k) :
    NaturalFlattening.{u} m n k
      ((↥shape.cells → Fin m) × (Option ↥β.cells → Fin n) × (↥γ.cells → Fin k))
      ((Option ↥shape.cells → Fin m) × (↥β.cells → Fin n) × (Option ↥γ.cells → Fin k))
      (((e.slices i).map (Int.castRingHom ℚ)).rank *
        (((f.slices j).map (Int.castRingHom ℚ)).rank * ((g.slices l).map (Int.castRingHom ℚ)).rank)) :=
  NaturalFlattening.ofModeSlices e.slices (fun t => (f.slices t).transpose) g.slices _ _ _
    (fun _ _ a => e.sliceMatrix_rank_le i a)
    (fun F _ b => by
      change (Tensor.sliceMatrix (fun t => ((f.slices t).map (Int.castRingHom F)).transpose) b).rank ≤ _
      rw [Tensor.sliceMatrix_transpose, Matrix.rank_transpose]
      exact f.sliceMatrix_rank_le j b)
    (fun _ _ c => g.sliceMatrix_rank_le l c)

end Young.Extension

end OpenTanuki
