import Catalogue.Properties.DomainOfCharts
import Catalogue.SymplecticGroups

/-! The symplectic group `Sp_{2n}` is connected over every field, and more generally over every
integral domain: its coordinate ring is an integral domain.

Write a matrix of degree `2n` in blocks `[[A, B], [C, D]]` of size `n`, and the symplectic form
as `J = [[0, -1], [1, 0]]`. For a subset `T` of `{1, …, n}`, given by `T : Fin n → Bool`, let
`E_T` and `F_T` be the diagonal matrices of the indicator functions of the complement of `T` and
of `T`, and let `W_T ≔ [[E_T, F_T], [-F_T, E_T]]`, a symplectic matrix that exchanges the basis
vectors `e_i` and `f_i` up to sign for `i ∈ T`. The upper left block of `W_T g` is
`E_T A + F_T C`, whose rows are the rows of `A` outside `T` and the rows of `C` in `T`.

* `exists_det_ne_zero`: over a field, if `AᵀC = CᵀA` and the only vector killed by `A` and `C` is
  `0`, then some `E_T A + F_T C` is invertible (the column space of `[[A], [C]]` is a Lagrangian
  subspace, transversal to a coordinate Lagrangian subspace). So the elements
  `f_T ≔ det(E_T A + F_T C)` of the coordinate ring generate the unit ideal.
* A symplectic matrix with invertible upper left block `A` is
  `[[1, 0], [Q, 1]] [[A, 0], [0, A⁻ᵀ]] [[1, P], [0, 1]]` with `P ≔ A⁻¹B` and `Q ≔ CA⁻¹`
  symmetric (`factorization`). With the polynomial ring in the entries of symmetric `P`, `Q` and
  of `A`, localized at `det A`, this gives a chart of `Sp_{2n}` on `D(f_T)` for each `T`.
* Two subsets that differ in one element give overlapping charts, at the point
  `W_Tᵀ [[1, 0], [E_ii, 1]]` where both `f_T` and `f_{T ∪ {i}}` take the value `1`. -/

namespace Catalogue.Properties.SymplecticGroupsConnected

open OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup Matrix MvPolynomial
open OpenTanuki.GroupTheory.Coordinates Catalogue.Properties.DomainOfCharts

universe u

/-! ### Block matrices -/

section Blocks

variable {S : Type*} [CommRing S] {n : ℕ}

/-- The indicator function `[i ∈ T]` of a subset `T`. -/
def indF (T : Fin n → Bool) (i : Fin n) : S := if T i then 1 else 0

/-- The indicator function `[i ∉ T]` of the complement of a subset `T`. -/
def indE (T : Fin n → Bool) (i : Fin n) : S := if T i then 0 else 1

theorem indE_mul_indE (T : Fin n → Bool) (i : Fin n) :
    (indE T i : S) * indE T i + indF T i * indF T i = 1 := by
  simp only [indE, indF]
  split_ifs <;> simp

theorem indE_mul_indF (T : Fin n → Bool) (i : Fin n) : (indE T i : S) * indF T i = 0 := by
  simp only [indE, indF]
  split_ifs <;> simp

/-- The symplectic matrix `W_T ≔ [[E_T, F_T], [-F_T, E_T]]`. -/
def weyl (T : Fin n → Bool) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) S :=
  fromBlocks (diagonal (indE T)) (diagonal (indF T)) (-diagonal (indF T)) (diagonal (indE T))

theorem weyl_mul_transpose (T : Fin n → Bool) :
    (weyl T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) S) * (weyl T)ᵀ = 1 := by
  rw [weyl, fromBlocks_transpose, fromBlocks_multiply, ← fromBlocks_one]
  congr 1 <;> ext i j <;> by_cases hij : i = j <;>
    simp [hij, indE, indF, Matrix.one_apply] <;> cases T j <;> simp

theorem transpose_weyl_mul (T : Fin n → Bool) :
    (weyl T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) S)ᵀ * weyl T = 1 :=
  mul_eq_one_comm.mp (weyl_mul_transpose T)

theorem weyl_mem (T : Fin n → Bool) : (weyl T : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) S) ∈
    symplecticGroup (Fin n) S := by
  rw [weyl, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;> by_cases hij : i = j <;>
    simp [hij, indE, indF, Matrix.one_apply] <;> cases T j <;> simp

theorem toBlocks₁₁_weyl_mul (T : Fin n → Bool) (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) S) :
    (weyl T * M).toBlocks₁₁ = diagonal (indE T) * M.toBlocks₁₁ + diagonal (indF T) * M.toBlocks₂₁ := by
  conv_lhs => rw [← fromBlocks_toBlocks M, weyl, fromBlocks_multiply]
  rw [toBlocks_fromBlocks₁₁]

theorem map_weyl {T' : Type*} [CommRing T'] (φ : S →+* T') (T : Fin n → Bool) :
    φ.mapMatrix (weyl T) = weyl T := by
  rw [weyl, weyl, RingHom.mapMatrix_apply, fromBlocks_map, Matrix.map_neg _ (map_neg φ),
    diagonal_map (map_zero φ), diagonal_map (map_zero φ)]
  congr <;> funext i <;> simp only [indE, indF] <;> split_ifs <;> simp

/-- The matrix `[[1, 0], [Q, 1]]`. -/
def lowerM (Q : Matrix (Fin n) (Fin n) S) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) S :=
  fromBlocks 1 0 Q 1

/-- The matrix `[[1, P], [0, 1]]`. -/
def upperM (P : Matrix (Fin n) (Fin n) S) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) S :=
  fromBlocks 1 P 0 1

/-- The matrix `[[A, 0], [0, A⁻ᵀ]]`. -/
noncomputable def diagM (A : Matrix (Fin n) (Fin n) S) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) S :=
  fromBlocks A 0 0 (A⁻¹)ᵀ

theorem lowerM_mem {Q : Matrix (Fin n) (Fin n) S} (hQ : Qᵀ = Q) :
    lowerM Q ∈ symplecticGroup (Fin n) S := by
  rw [lowerM, SymplecticGroup.fromBlocks_mem_iff]
  simp [hQ]

theorem upperM_mem {P : Matrix (Fin n) (Fin n) S} (hP : Pᵀ = P) :
    upperM P ∈ symplecticGroup (Fin n) S := by
  rw [upperM, SymplecticGroup.fromBlocks_mem_iff]
  simp [hP]

theorem diagM_mem {A : Matrix (Fin n) (Fin n) S} (hA : IsUnit A.det) :
    diagM A ∈ symplecticGroup (Fin n) S := by
  rw [diagM, SymplecticGroup.fromBlocks_mem_iff]
  refine ⟨by simp, by simp, ?_⟩
  rw [← transpose_mul, nonsing_inv_mul _ hA, transpose_one, transpose_zero, Matrix.zero_mul,
    sub_zero]

theorem map_nonsing_inv {T' : Type*} [CommRing T'] (φ : S →+* T') {A : Matrix (Fin n) (Fin n) S}
    (hA : IsUnit A.det) : φ.mapMatrix A⁻¹ = (φ.mapMatrix A)⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← map_mul, nonsing_inv_mul _ hA, map_one]

/-- Let `[[A, B], [C, D]]` be a symplectic matrix with `A` invertible. Then `P ≔ A⁻¹B` and
`Q ≔ CA⁻¹` are symmetric, and `[[A, B], [C, D]] = [[1, 0], [Q, 1]] [[A, 0], [0, A⁻ᵀ]] [[1, P], [0, 1]]`. -/
theorem factorization {A B C D : Matrix (Fin n) (Fin n) S}
    (h : fromBlocks A B C D ∈ symplecticGroup (Fin n) S) (hA : IsUnit A.det) :
    (C * A⁻¹)ᵀ = C * A⁻¹ ∧ (A⁻¹ * B)ᵀ = A⁻¹ * B ∧
      lowerM (C * A⁻¹) * diagM A * upperM (A⁻¹ * B) = fromBlocks A B C D := by
  obtain ⟨h1, -, h3⟩ := SymplecticGroup.fromBlocks_mem_iff.mp h
  have ht := SymplecticGroup.transpose_mem h
  rw [fromBlocks_transpose, SymplecticGroup.fromBlocks_mem_iff] at ht
  simp only [transpose_transpose] at ht
  obtain ⟨h2', -, -⟩ := ht
  have hAt : IsUnit Aᵀ.det := by rwa [det_transpose]
  have hQ : (C * A⁻¹)ᵀ = C * A⁻¹ := by
    calc (C * A⁻¹)ᵀ = (A⁻¹)ᵀ * (Cᵀ * A) * A⁻¹ := by
          rw [transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hA,
            Matrix.mul_one]
      _ = C * A⁻¹ := by
          rw [← h1, ← Matrix.mul_assoc, ← transpose_mul, mul_nonsing_inv _ hA, transpose_one,
            Matrix.one_mul]
  have hP : (A⁻¹ * B)ᵀ = A⁻¹ * B := by
    calc (A⁻¹ * B)ᵀ = A⁻¹ * (A * Bᵀ) * (A⁻¹)ᵀ := by
          rw [transpose_mul, ← Matrix.mul_assoc, nonsing_inv_mul _ hA, Matrix.one_mul]
      _ = A⁻¹ * B := by
          rw [h2', Matrix.mul_assoc, Matrix.mul_assoc, ← transpose_mul, nonsing_inv_mul _ hA,
            transpose_one, Matrix.mul_one]
  refine ⟨hQ, hP, ?_⟩
  have hD : D = (A⁻¹)ᵀ + C * A⁻¹ * B := by
    have e : Aᵀ * D = 1 + Cᵀ * B := by rw [← h3]; abel
    calc D = (A⁻¹)ᵀ * (Aᵀ * D) := by
          rw [← Matrix.mul_assoc, ← transpose_mul, mul_nonsing_inv _ hA, transpose_one,
            Matrix.one_mul]
      _ = (A⁻¹)ᵀ + C * A⁻¹ * B := by
          rw [e, Matrix.mul_add, Matrix.mul_one, ← Matrix.mul_assoc, ← transpose_mul, hQ]
  rw [lowerM, diagM, upperM, fromBlocks_multiply, fromBlocks_multiply]
  simp only [Matrix.one_mul, Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]
  rw [Matrix.mul_assoc C, nonsing_inv_mul _ hA, Matrix.mul_one, ← Matrix.mul_assoc,
    mul_nonsing_inv _ hA, Matrix.one_mul, hD]
  congr 1
  rw [Matrix.mul_assoc, add_comm]

end Blocks

/-! ### Transversal coordinate subspaces over a field -/

section Field

variable {K : Type*} [Field K] {n : ℕ}

/-- Let `A` and `C` be square matrices over a field with `AᵀC = CᵀA` such that `0` is the only
vector killed by both. Then for some subset `T` the matrix `E_T A + F_T C`, made of the rows of
`A` outside `T` and the rows of `C` in `T`, is invertible. -/
theorem exists_det_ne_zero (A C : Matrix (Fin n) (Fin n) K) (hsym : Aᵀ * C = Cᵀ * A)
    (hker : ∀ v, A *ᵥ v = 0 → C *ᵥ v = 0 → v = 0) :
    ∃ T : Fin n → Bool, (diagonal (indE T) * A + diagonal (indF T) * C).det ≠ 0 := by
  classical
  obtain ⟨I, hI, hmax⟩ := Finset.exists_max_image
    (Finset.univ.filter fun I : Finset (Fin n) => LinearIndepOn K A (I : Set (Fin n)))
    Finset.card ⟨∅, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.coe_empty]
      exact linearIndepOn_empty K A⟩
  have hIli : LinearIndepOn K A (I : Set (Fin n)) := (Finset.mem_filter.mp hI).2
  have hspan : ∀ k, A k ∈ Submodule.span K (A '' (I : Set (Fin n))) := by
    intro k
    by_cases hk : k ∈ I
    · exact Submodule.subset_span ⟨k, hk, rfl⟩
    · by_contra hns
      have hli : LinearIndepOn K A ((insert k I : Finset (Fin n)) : Set (Fin n)) := by
        rw [Finset.coe_insert]
        exact hIli.insert hns
      have := hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hli⟩)
      rw [Finset.card_insert_of_notMem hk] at this
      omega
  refine ⟨fun i => decide (i ∉ I), fun h0 => ?_⟩
  obtain ⟨v, hv0, hv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
  apply hv0
  have hrow : (diagonal (indE fun i => decide (i ∉ I)) * A +
      diagonal (indF fun i => decide (i ∉ I)) * C) *ᵥ v = fun i =>
        if i ∈ I then (A *ᵥ v) i else (C *ᵥ v) i := by
    funext i
    simp only [add_mulVec, ← mulVec_mulVec, mulVec_diagonal, Pi.add_apply, indE, indF,
      decide_eq_true_eq, ite_not]
    split_ifs <;> simp
  have hAv_I : ∀ i ∈ I, (A *ᵥ v) i = 0 := fun i hi => by
    have := congrFun (hrow.symm.trans hv) i
    simpa [hi] using this
  have hCv : ∀ i, i ∉ I → (C *ᵥ v) i = 0 := fun i hi => by
    have := congrFun (hrow.symm.trans hv) i
    simpa [hi] using this
  have hAv : A *ᵥ v = 0 := by
    funext k
    have hle : Submodule.span K (A '' (I : Set (Fin n))) ≤
        LinearMap.ker (dotProductBilin K K |>.flip v) := by
      rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      simpa [dotProductBilin, mulVec] using hAv_I i hi
    have := hle (hspan k)
    simpa [dotProductBilin, mulVec] using this
  have hc : vecMul (C *ᵥ v) A = 0 := by
    rw [← vecMul_transpose, vecMul_vecMul, ← hsym, ← vecMul_vecMul, vecMul_transpose, hAv,
      zero_vecMul]
  have hcI : ∀ i ∈ I, (C *ᵥ v) i = 0 := by
    have hsum : ∑ x : (I : Set (Fin n)), (C *ᵥ v) x • A x = 0 := by
      rw [← hc]
      funext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vecMul, dotProduct]
      rw [← Finset.sum_subset (f := fun x => (C *ᵥ v) x * A x j) (Finset.subset_univ I)
        (fun x _ hx => by simp only [hCv x hx, zero_mul])]
      exact Finset.sum_coe_sort I (fun x => (C *ᵥ v) x * A x j)
    intro i hi
    exact Fintype.linearIndependent_iff.mp hIli _ hsum ⟨i, hi⟩
  have hCv0 : C *ᵥ v = 0 := by
    funext i
    by_cases hi : i ∈ I
    · exact hcI i hi
    · exact hCv i hi
  exact hker v hAv hCv0

end Field

/-! ### Charts of the symplectic group -/

section Charts

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The symplectic group `Sp_{2n}` over `R`. -/
noncomputable abbrev SpG : MatrixAlgGroup.{u, u} R (n + n) :=
  MatrixAlgGroup.formIsometry.{u, u} (symplecticForm n R)

/-- The block form, indexed by `Fin n ⊕ Fin n`, of a matrix of degree `n + n`. -/
def toB {S : Type*} (M : Matrix (Fin (n + n)) (Fin (n + n)) S) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) S :=
  reindex finSumFinEquiv.symm finSumFinEquiv.symm M

theorem toB_reindex {S : Type*} (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) S) :
    toB n (reindex finSumFinEquiv finSumFinEquiv M) = M := by
  ext i j
  simp [toB]

theorem reindex_toB {S : Type*} (M : Matrix (Fin (n + n)) (Fin (n + n)) S) :
    reindex finSumFinEquiv finSumFinEquiv (toB n M) = M := by
  ext i j
  simp [toB]

theorem map_toB {S T' : Type*} [CommRing S] [CommRing T'] (φ : S →+* T')
    (M : Matrix (Fin (n + n)) (Fin (n + n)) S) : φ.mapMatrix (toB n M) = toB n (φ.mapMatrix M) :=
  rfl

theorem mem_points_SpG {S : Type u} [CommRing S] [Algebra R S] (g : GL (Fin (n + n)) S) :
    g ∈ (SpG R n).points S ↔ toB n g.val ∈ symplecticGroup (Fin n) S :=
  mem_points_formIsometry_symplecticForm n S

/-- The point of `Sp_{2n}` given by a symplectic block matrix. -/
noncomputable def spPointOf {S : Type u} [CommRing S] [Algebra R S]
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) S) (hM : M ∈ symplecticGroup (Fin n) S) :
    (SpG R n).points S :=
  ⟨Matrix.nonsingInvUnit (reindex finSumFinEquiv finSumFinEquiv M)
      (by rw [det_reindex_self]; exact SymplecticGroup.symplectic_det hM),
    (mem_points_SpG R n _).mpr (by
      change toB n (reindex finSumFinEquiv finSumFinEquiv M) ∈ _
      rw [toB_reindex]
      exact hM)⟩

theorem toB_spPointOf {S : Type u} [CommRing S] [Algebra R S]
    (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) S) (hM : M ∈ symplecticGroup (Fin n) S) :
    toB n (spPointOf R n M hM : GL (Fin (n + n)) S).val = M :=
  toB_reindex n M

theorem universal_mem : toB n (universalMatrix (SpG R n)) ∈
    symplecticGroup (Fin n) (SpG R n).coordinateRing := by
  have h := (universalPoint (SpG R n)).property
  rw [mem_points_SpG] at h
  exact h

/-- The upper left block `E_T A + F_T C` of `W_T g`, for the block form `[[A, B], [C, D]]` of
`g`. -/
def topBlock {S : Type*} [CommRing S] (T : Fin n → Bool) (M : Matrix (Fin (n + n)) (Fin (n + n)) S) :
    Matrix (Fin n) (Fin n) S :=
  diagonal (indE T) * (toB n M).toBlocks₁₁ + diagonal (indF T) * (toB n M).toBlocks₂₁

theorem map_topBlock {S T' : Type*} [CommRing S] [CommRing T'] (φ : S →+* T') (T : Fin n → Bool)
    (M : Matrix (Fin (n + n)) (Fin (n + n)) S) :
    φ.mapMatrix (topBlock n T M) = topBlock n T (φ.mapMatrix M) := by
  have hE : φ.mapMatrix (diagonal (indE T)) = diagonal (indE T) := by
    rw [RingHom.mapMatrix_apply, diagonal_map (map_zero φ)]
    congr 1
    funext i
    simp only [indE]
    split_ifs <;> simp
  have hF : φ.mapMatrix (diagonal (indF T)) = diagonal (indF T) := by
    rw [RingHom.mapMatrix_apply, diagonal_map (map_zero φ)]
    congr 1
    funext i
    simp only [indF]
    split_ifs <;> simp
  rw [topBlock, topBlock, map_add, map_mul, map_mul, hE, hF]
  rfl

/-- The element `f_T ≔ det(E_T A + F_T C)` of the coordinate ring of `Sp_{2n}`, for the
universal point `[[A, B], [C, D]]`. -/
noncomputable def chartFun (T : Fin n → Bool) : (SpG R n).coordinateRing :=
  (topBlock n T (universalMatrix (SpG R n))).det

theorem evalPoint_chartFun {S : Type u} [CommRing S] [Algebra R S] (g : (SpG R n).points S)
    (T : Fin n → Bool) :
    (SpG R n).evalPoint g (chartFun R n T) = (topBlock n T (g : GL (Fin (n + n)) S).val).det := by
  change ((SpG R n).evalPoint g).toRingHom (chartFun R n T) = _
  rw [chartFun, RingHom.map_det, map_topBlock, evalPoint_universalMatrix]

/-- The elements `f_T` generate the unit ideal of the coordinate ring of `Sp_{2n}`: at a point
over a field some `E_T A + F_T C` is invertible. -/
theorem span_chartFun : Ideal.span (Set.range (chartFun R n)) = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let _ : Field ((SpG R n).coordinateRing ⧸ m) := Ideal.Quotient.field m
  set π := Ideal.Quotient.mk m
  set UK := toB n (π.mapMatrix (universalMatrix (SpG R n)))
  have hUK : UK ∈ symplecticGroup (Fin n) ((SpG R n).coordinateRing ⧸ m) :=
    SymplecticGroup.map_mem (universal_mem R n) π
  have hfb : fromBlocks UK.toBlocks₁₁ UK.toBlocks₁₂ UK.toBlocks₂₁ UK.toBlocks₂₂ ∈
      symplecticGroup (Fin n) ((SpG R n).coordinateRing ⧸ m) := by
    rwa [fromBlocks_toBlocks]
  have hsym := (SymplecticGroup.fromBlocks_mem_iff.mp hfb).1
  have hdet := SymplecticGroup.symplectic_det hUK
  have hker : ∀ v, UK.toBlocks₁₁ *ᵥ v = 0 → UK.toBlocks₂₁ *ᵥ v = 0 → v = 0 := by
    intro v h1 h2
    have hz : UK *ᵥ Sum.elim v 0 = 0 := by
      rw [← fromBlocks_toBlocks UK, fromBlocks_mulVec]
      simp [h1, h2]
    have := congrArg (UK⁻¹ *ᵥ ·) hz
    simp only [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec, mulVec_zero] at this
    funext i
    exact congrFun this (Sum.inl i)
  obtain ⟨T, hT⟩ := exists_det_ne_zero _ _ hsym hker
  apply hT
  have hmem : chartFun R n T ∈ m := hle (Ideal.subset_span ⟨T, rfl⟩)
  have h0 : π (chartFun R n T) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  rw [chartFun, RingHom.map_det, map_topBlock] at h0
  exact h0

/-! #### The big cell chart -/

/-- The polynomial ring over `R` in three families of `n × n` variables. -/
abbrev ChartPoly := MvPolynomial (Fin 3 × Fin n × Fin n) R

/-- The symmetric matrix of the variables `x_{k, min(i, j), max(i, j)}`. -/
noncomputable def symVar (k : Fin 3) : Matrix (Fin n) (Fin n) (ChartPoly R n) :=
  Matrix.of fun i j => X (k, min i j, max i j)

/-- The matrix of the variables `x_{2, i, j}`. -/
noncomputable def genA : Matrix (Fin n) (Fin n) (ChartPoly R n) :=
  Matrix.of fun i j => X (2, i, j)

/-- The polynomial `det A` of the matrix of the variables `x_{2, i, j}`. -/
noncomputable def chartDen : ChartPoly R n := (genA R n).det

theorem chartDen_ne_zero [Nontrivial R] : chartDen R n ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval fun k : Fin 3 × Fin n × Fin n =>
    if k.2.1 = k.2.2 then (1 : R) else 0) h
  rw [chartDen, RingHom.map_det, map_zero] at this
  have hm : (MvPolynomial.eval fun k : Fin 3 × Fin n × Fin n =>
      if k.2.1 = k.2.2 then (1 : R) else 0).mapMatrix (genA R n) = 1 := by
    ext i j
    simp [genA, Matrix.one_apply]
  rw [hm, det_one] at this
  exact one_ne_zero this

theorem transpose_symVar (k : Fin 3) : (symVar R n k)ᵀ = symVar R n k := by
  ext i j
  simp [symVar, min_comm, max_comm]

/-- The localization of the polynomial ring at `det A`. -/
abbrev ChartRing := Localization.Away (chartDen R n)

instance [IsDomain R] : IsDomain (ChartRing R n) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (chartDen_ne_zero R n))

theorem transpose_map_symVar (k : Fin 3) :
    ((algebraMap (ChartPoly R n) (ChartRing R n)).mapMatrix (symVar R n k))ᵀ =
      (algebraMap (ChartPoly R n) (ChartRing R n)).mapMatrix (symVar R n k) := by
  rw [RingHom.mapMatrix_apply, ← transpose_map, transpose_symVar]

theorem isUnit_det_map_genA :
    IsUnit ((algebraMap (ChartPoly R n) (ChartRing R n)).mapMatrix (genA R n)).det := by
  rw [← RingHom.map_det]
  exact IsLocalization.Away.algebraMap_isUnit (chartDen R n)

/-- The point `W_Tᵀ [[1, 0], [Q, 1]] [[A, 0], [0, A⁻ᵀ]] [[1, P], [0, 1]]` of `Sp_{2n}` over the
localization, with `P`, `Q` the symmetric matrices of variables and `A` the matrix of variables. -/
noncomputable def chartMat (T : Fin n → Bool) :
    Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (ChartRing R n) :=
  (weyl T)ᵀ * (lowerM ((algebraMap (ChartPoly R n) (ChartRing R n)).mapMatrix (symVar R n 1)) *
    diagM ((algebraMap (ChartPoly R n) (ChartRing R n)).mapMatrix (genA R n)) *
    upperM ((algebraMap (ChartPoly R n) (ChartRing R n)).mapMatrix (symVar R n 0)))

theorem chartMat_mem (T : Fin n → Bool) : chartMat R n T ∈ symplecticGroup (Fin n) (ChartRing R n) :=
  Submonoid.mul_mem _ (SymplecticGroup.transpose_mem (weyl_mem T))
    (Submonoid.mul_mem _ (Submonoid.mul_mem _ (lowerM_mem (transpose_map_symVar R n 1))
      (diagM_mem (isUnit_det_map_genA R n))) (upperM_mem (transpose_map_symVar R n 0)))

/-- The chart point of `Sp_{2n}` for the subset `T`. -/
noncomputable def chartPoint (T : Fin n → Bool) : (SpG R n).points (ChartRing R n) :=
  spPointOf R n (chartMat R n T) (chartMat_mem R n T)

theorem map_lowerM {S T' : Type*} [CommRing S] [CommRing T'] (φ : S →+* T')
    (Q : Matrix (Fin n) (Fin n) S) : φ.mapMatrix (lowerM Q) = lowerM (φ.mapMatrix Q) := by
  rw [lowerM, lowerM, RingHom.mapMatrix_apply, fromBlocks_map, Matrix.map_one _ (map_zero φ)
    (map_one φ), Matrix.map_zero _ (map_zero φ)]
  rfl

theorem map_upperM {S T' : Type*} [CommRing S] [CommRing T'] (φ : S →+* T')
    (P : Matrix (Fin n) (Fin n) S) : φ.mapMatrix (upperM P) = upperM (φ.mapMatrix P) := by
  rw [upperM, upperM, RingHom.mapMatrix_apply, fromBlocks_map, Matrix.map_one _ (map_zero φ)
    (map_one φ), Matrix.map_zero _ (map_zero φ)]
  rfl

theorem map_diagM {S T' : Type*} [CommRing S] [CommRing T'] (φ : S →+* T')
    {A : Matrix (Fin n) (Fin n) S} (hA : IsUnit A.det) :
    φ.mapMatrix (diagM A) = diagM (φ.mapMatrix A) := by
  rw [diagM, diagM, RingHom.mapMatrix_apply, fromBlocks_map, Matrix.map_zero _ (map_zero φ),
    transpose_map, ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, map_nonsing_inv φ hA]

theorem map_transpose_weyl {S T' : Type*} [CommRing S] [CommRing T'] (φ : S →+* T')
    (T : Fin n → Bool) : φ.mapMatrix (weyl T)ᵀ = (weyl T)ᵀ := by
  rw [RingHom.mapMatrix_apply, transpose_map, ← RingHom.mapMatrix_apply, map_weyl]

/-- Every element of the coordinate ring of `Sp_{2n}` that vanishes at the chart point of `T` is
killed by a power of `f_T`: the homomorphism `P ↦ A⁻¹B`, `Q ↦ CA⁻¹`, `A ↦ A` to the localization at
`f_T`, for the block form `[[A, B], [C, D]]` of `W_T U`, sends the chart point to `U`. -/
theorem chart_ker (T : Fin n → Bool) (a : (SpG R n).coordinateRing)
    (ha : (SpG R n).evalPoint (chartPoint R n T) a = 0) :
    ∃ N : ℕ, chartFun R n T ^ N * a = 0 := by
  set f := chartFun R n T
  set L := Localization.Away f
  set φ := algebraMap (SpG R n).coordinateRing L
  set UL := toB n (φ.mapMatrix (universalMatrix (SpG R n)))
  have hUL : UL ∈ symplecticGroup (Fin n) L := SymplecticGroup.map_mem (universal_mem R n) φ
  set h := weyl T * UL
  have hh : h ∈ symplecticGroup (Fin n) L := Submonoid.mul_mem _ (weyl_mem T) hUL
  have hAL : h.toBlocks₁₁ = φ.mapMatrix (topBlock n T (universalMatrix (SpG R n))) := by
    rw [map_topBlock, toBlocks₁₁_weyl_mul]
    rfl
  have hALu : IsUnit h.toBlocks₁₁.det := by
    rw [hAL, ← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit f
  have hfb : fromBlocks h.toBlocks₁₁ h.toBlocks₁₂ h.toBlocks₂₁ h.toBlocks₂₂ ∈
      symplecticGroup (Fin n) L := by
    rwa [fromBlocks_toBlocks]
  obtain ⟨hQ, hP, hfac⟩ := factorization hfb hALu
  set PL := h.toBlocks₁₁⁻¹ * h.toBlocks₁₂
  set QL := h.toBlocks₂₁ * h.toBlocks₁₁⁻¹
  set AL := h.toBlocks₁₁
  let ψ0 : ChartPoly R n →ₐ[R] L := aeval fun k => ![PL, QL, AL] k.1 k.2.1 k.2.2
  have hsymm : ∀ (M : Matrix (Fin n) (Fin n) L), Mᵀ = M → ∀ i j, M (min i j) (max i j) = M i j := by
    intro M hM i j
    rcases le_total i j with hij | hij
    · rw [min_eq_left hij, max_eq_right hij]
    · rw [min_eq_right hij, max_eq_left hij, ← transpose_apply M j i, hM]
  have hψP : ψ0.toRingHom.mapMatrix (symVar R n 0) = PL := by
    ext i j
    simp only [symVar, RingHom.mapMatrix_apply, map_apply, of_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, ψ0, aeval_X]
    exact hsymm PL hP i j
  have hψQ : ψ0.toRingHom.mapMatrix (symVar R n 1) = QL := by
    ext i j
    simp only [symVar, RingHom.mapMatrix_apply, map_apply, of_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, ψ0, aeval_X]
    exact hsymm QL hQ i j
  have hψA : ψ0.toRingHom.mapMatrix (genA R n) = AL := by
    ext i j
    simp only [genA, RingHom.mapMatrix_apply, map_apply, of_apply, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, ψ0, aeval_X]
    rfl
  have hunit : IsUnit (ψ0 (chartDen R n)) := by
    change IsUnit (ψ0.toRingHom (genA R n).det)
    rw [RingHom.map_det, hψA]
    exact hALu
  let ψ : ChartRing R n →ₐ[R] L := IsLocalization.Away.liftAlgHom (chartDen R n) hunit
  have hψ' : ∀ M : Matrix (Fin n) (Fin n) (ChartPoly R n),
      ψ.toRingHom.mapMatrix ((algebraMap (ChartPoly R n) (ChartRing R n)).mapMatrix M) =
        ψ0.toRingHom.mapMatrix M := by
    intro M
    ext i j
    simp only [RingHom.mapMatrix_apply, map_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ψ,
      IsLocalization.Away.coe_liftAlgHom, IsLocalization.Away.lift_eq]
  have hchart : ψ.toRingHom.mapMatrix (chartMat R n T) = UL := by
    rw [chartMat, map_mul, map_mul, map_mul, map_transpose_weyl, map_lowerM, map_upperM,
      map_diagM n _ (isUnit_det_map_genA R n), hψ', hψ', hψ', hψP, hψQ, hψA, hfac,
      fromBlocks_toBlocks, ← Matrix.mul_assoc, transpose_weyl_mul, Matrix.one_mul]
  refine exists_pow_mul_eq_zero_of_localRetraction (SpG R n) f (chartPoint R n T) ψ ?_ a ha
  change ψ.toRingHom.mapMatrix (reindex finSumFinEquiv finSumFinEquiv (chartMat R n T)) = _
  have e : ψ.toRingHom.mapMatrix (reindex finSumFinEquiv finSumFinEquiv (chartMat R n T)) =
      reindex finSumFinEquiv finSumFinEquiv (ψ.toRingHom.mapMatrix (chartMat R n T)) := rfl
  rw [e, hchart, reindex_toB]

/-! #### Overlapping charts -/

/-- Let `T` be a subset not containing `i`. Then `f_{T ∪ {i}}^N f_T ≠ 0` for every `N`: both
take the value `1` at the point `W_Tᵀ [[1, 0], [E_ii, 1]]`. -/
theorem chartFun_pow_mul_ne_zero [Nontrivial R] {T : Fin n → Bool} {i : Fin n} (hTi : T i = false)
    (N : ℕ) : chartFun R n (Function.update T i true) ^ N * chartFun R n T ≠ 0 := by
  set d : Fin n → R := fun k => if k = i then 1 else 0
  have hδ : (diagonal d)ᵀ = diagonal d := diagonal_transpose d
  set g := spPointOf R n ((weyl T)ᵀ * lowerM (diagonal d))
    (Submonoid.mul_mem _ (SymplecticGroup.transpose_mem (weyl_mem T)) (lowerM_mem hδ))
  have hblocks : ∀ T' : Fin n → Bool, topBlock n T' (g : GL (Fin (n + n)) R).val =
      diagonal fun k => indE T' k * (indE T k - indF T k * d k) +
        indF T' k * (indF T k + indE T k * d k) := by
    intro T'
    rw [topBlock, toB_spPointOf, weyl, fromBlocks_transpose, lowerM, fromBlocks_multiply,
      toBlocks_fromBlocks₁₁, toBlocks_fromBlocks₂₁]
    simp only [diagonal_transpose, Matrix.mul_one, diagonal_mul_diagonal, diagonal_neg,
      diagonal_add]
    congr 1
    funext k
    ring
  have h1 : (topBlock n T (g : GL (Fin (n + n)) R).val).det = 1 := by
    rw [hblocks, det_diagonal]
    refine Finset.prod_eq_one fun k _ => ?_
    simp only [d, indE, indF]
    split_ifs <;> simp
  have h1' : (topBlock n (Function.update T i true) (g : GL (Fin (n + n)) R).val).det = 1 := by
    rw [hblocks, det_diagonal]
    refine Finset.prod_eq_one fun k _ => ?_
    by_cases hk : k = i
    · subst hk
      simp [d, indE, indF, hTi]
    · simp only [d, indE, indF, Function.update_of_ne hk, hk]
      split_ifs <;> simp
  intro h0
  have := congrArg ((SpG R n).evalPoint g) h0
  rw [map_mul, map_pow, map_zero, evalPoint_chartFun, evalPoint_chartFun, h1, h1', one_pow,
    one_mul] at this
  exact one_ne_zero this

/-- The number of entries `true` of `T`. -/
def trueCount (T : Fin n → Bool) : ℕ := (Finset.univ.filter fun k => T k = true).card

/-- Let `K` be a set of subsets that contains the empty set and contains `l` whenever it contains
`k` with `f_l^N f_k ≠ 0` for every `N`. Then `K` contains every subset. -/
theorem chart_connected [Nontrivial R] (K : Set (Fin n → Bool)) (hk0 : (fun _ => false) ∈ K)
    (hcl : ∀ k l : Fin n → Bool, (∀ N : ℕ, chartFun R n l ^ N * chartFun R n k ≠ 0) →
      k ∈ K → l ∈ K) : ∀ l, l ∈ K := by
  suffices h : ∀ m, ∀ T : Fin n → Bool, trueCount n T = m → T ∈ K from fun T => h _ T rfl
  intro m
  induction m with
  | zero =>
    intro T hT
    have : T = fun _ => false := by
      funext k
      rw [trueCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at hT
      simpa using hT (Finset.mem_univ k)
    exact this ▸ hk0
  | succ m ih =>
    intro T hT
    have hcard : 0 < (Finset.univ.filter fun k => T k = true).card := by
      change 0 < trueCount n T
      omega
    obtain ⟨i, hi⟩ := Finset.card_pos.mp hcard
    have hTi : T i = true := (Finset.mem_filter.mp hi).2
    set T' := Function.update T i false
    have hfilter : (Finset.univ.filter fun k => T' k = true) =
        (Finset.univ.filter fun k => T k = true).erase i := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, T',
        Function.update_apply]
      by_cases hk : k = i <;> simp [hk]
    have hcount : trueCount n T' = m := by
      rw [trueCount, hfilter, Finset.card_erase_of_mem hi]
      change trueCount n T - 1 = m
      omega
    have hT' : Function.update T' i true = T := by
      rw [Function.update_idem, Function.update_eq_iff]
      exact ⟨hTi.symm, fun _ _ => rfl⟩
    have h := chartFun_pow_mul_ne_zero R n (T := T') (i := i) (by simp [T'])
    rw [hT'] at h
    exact hcl T' T h (ih T' hcount)

/-- Let `R` be an integral domain. Then the coordinate ring of the symplectic group `Sp_{2n}` over
`R` is an integral domain. -/
theorem isDomain_symplectic [IsDomain R] : IsDomain (SpG R n).coordinateRing :=
  isDomain_of_charts (chartFun R n) (span_chartFun R n) (fun _ => ChartRing R n)
    (fun T => ((SpG R n).evalPoint (chartPoint R n T)).toRingHom)
    (fun T a ha => chart_ker R n T a ha) (fun _ => false) (chart_connected R n)

end Charts

/-! ### Connectedness -/

/-- Let `R` be an integral domain. Then the symplectic group `Sp_{2n}` over `R` is connected. -/
theorem isConnectedAlgGroup_symplectic_of_isDomain (n : ℕ) (R : Type u) [CommRing R]
    [IsDomain R] : IsConnectedAlgGroup (Catalogue.SymplecticGroups.{u, u} n R) :=
  have := isDomain_symplectic R n
  isConnectedAlgGroup_of_isDomain _

/-- Let `F` be a field. Then the symplectic group `Sp_{2n}` over `F` is connected. -/
theorem isConnectedAlgGroup_symplectic (n : ℕ) (F : Type u) [Field F] :
    IsConnectedAlgGroup (Catalogue.SymplecticGroups.{u, u} n F) :=
  isConnectedAlgGroup_symplectic_of_isDomain n F

end Catalogue.Properties.SymplecticGroupsConnected
