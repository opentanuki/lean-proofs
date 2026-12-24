import OpenTanuki.AlgebraicGroups.Classical
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Algebra.Quaternion

/-! Unitary groups realized in real matrices. A matrix `A + iB` with entries in the quadratic
algebra `S[i]`, `i² = -1`, has the real form `[[A, -B], [B, A]]` of twice the degree; this is a
ring homomorphism, injective, whose image consists of the matrices commuting with the complex
structure `[[0, -1], [1, 0]]`, and it carries the conjugate transpose to the transpose. Over `ℝ`,
`S[i]` is `ℂ`. The unitary group `U(n)` is the real matrix group of the orthogonal matrices of
degree `n + n` commuting with the complex structure, and the special unitary group `SU(n)` adds the
equations `det (A + iB) = 1`, the real and imaginary parts of a polynomial in the entries. Their
real points are the real forms of Mathlib's unitary and special unitary groups over `ℂ`. The Lie
algebra of `U(n)` consists of the skew-symmetric matrices commuting with the complex structure, and
that of `SU(n)` of those whose complex trace `tr A + i tr B` vanishes; the Cayley transform maps the
Lie algebra of `U(n)` into `U(n)` where defined. The compact symplectic group `Sp(n)` is the real
matrix group of degree `n * 4` of the orthogonal matrices commuting with the block right
multiplications by the quaternions `i` and `j`; its real points are the real forms of the
quaternionic matrices `Q` with `Q* Q = 1`, built from the left multiplications by quaternions in
the basis `1, i, j, k`, and the real points of `Sp(1)` are the unit quaternions. -/

namespace OpenTanuki.AlgebraicGroups

open Matrix MvPolynomial TrivSqZeroExt GroupTheory.Coordinates

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

namespace MatrixAlgGroup

section Gaussian

variable {S T : Type*} [CommRing S] [CommRing T]

/-- The coefficientwise map `S[i] → T[i]` of a ring homomorphism, where `S[i]` is the quadratic
algebra with `i² = -1`. -/
def gaussianMap (f : S →+* T) : QuadraticAlgebra S (-1) 0 →+* QuadraticAlgebra T (-1) 0 where
  toFun z := ⟨f z.re, f z.im⟩
  map_one' := QuadraticAlgebra.ext (map_one f) (map_zero f)
  map_mul' z w := QuadraticAlgebra.ext (by simp) (by simp)
  map_zero' := QuadraticAlgebra.ext (map_zero f) (map_zero f)
  map_add' z w := QuadraticAlgebra.ext (map_add f _ _) (map_add f _ _)

@[simp] theorem gaussianMap_re (f : S →+* T) (z : QuadraticAlgebra S (-1) 0) :
    (gaussianMap f z).re = f z.re := rfl

@[simp] theorem gaussianMap_im (f : S →+* T) (z : QuadraticAlgebra S (-1) 0) :
    (gaussianMap f z).im = f z.im := rfl

theorem re_sum {ι : Type*} (s : Finset ι) (f : ι → QuadraticAlgebra S (-1) 0) :
    (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re :=
  map_sum (QuadraticAlgebra.reₗ (R := S) (a := -1) (b := 0)) f s

theorem im_sum {ι : Type*} (s : Finset ι) (f : ι → QuadraticAlgebra S (-1) 0) :
    (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im :=
  map_sum (QuadraticAlgebra.imₗ (R := S) (a := -1) (b := 0)) f s

end Gaussian

section RealForm

variable {S T : Type*} [CommRing S] [CommRing T] {n : ℕ}

private theorem map_re_mul (Z W : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0)) :
    (Z * W).map QuadraticAlgebra.re = Z.map QuadraticAlgebra.re * W.map QuadraticAlgebra.re -
      Z.map QuadraticAlgebra.im * W.map QuadraticAlgebra.im := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, re_sum, Matrix.sub_apply,
    QuadraticAlgebra.re_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem map_im_mul (Z W : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0)) :
    (Z * W).map QuadraticAlgebra.im = Z.map QuadraticAlgebra.re * W.map QuadraticAlgebra.im +
      Z.map QuadraticAlgebra.im * W.map QuadraticAlgebra.re := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, im_sum, Matrix.add_apply,
    QuadraticAlgebra.im_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => by ring

private theorem reindex_mul' {m : Type*} [Fintype m] {k : ℕ} (e : m ≃ Fin k)
    (A B : Matrix m m S) : reindex e e (A * B) = reindex e e A * reindex e e B := by
  simp only [reindex_apply, submatrix_mul_equiv]

/-- The real form `[[A, -B], [B, A]]` of degree `n + n` of a matrix `A + iB` with entries in
`S[i]`. -/
def realForm : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0) →+*
    Matrix (Fin (n + n)) (Fin (n + n)) S where
  toFun Z := reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks (Z.map QuadraticAlgebra.re) (-Z.map QuadraticAlgebra.im)
      (Z.map QuadraticAlgebra.im) (Z.map QuadraticAlgebra.re))
  map_one' := by
    have h1 : (1 : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0)).map QuadraticAlgebra.re =
        1 := Matrix.map_one _ rfl rfl
    have h0 : (1 : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0)).map QuadraticAlgebra.im =
        0 := by
      ext i j
      simp only [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
      split_ifs <;> rfl
    rw [h1, h0, neg_zero, fromBlocks_one]
    simp only [reindex_apply, submatrix_one_equiv]
  map_mul' Z W := by
    rw [← reindex_mul', fromBlocks_multiply, map_re_mul, map_im_mul]
    congr 2 <;> (try simp only [Matrix.neg_mul, Matrix.mul_neg, neg_add]) <;> abel
  map_zero' := by
    have h0 : (0 : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0)).map QuadraticAlgebra.re =
        0 := Matrix.map_zero _ rfl
    have h0' : (0 : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0)).map QuadraticAlgebra.im =
        0 := Matrix.map_zero _ rfl
    rw [h0, h0', neg_zero, fromBlocks_zero]
    rfl
  map_add' Z W := by
    rw [Matrix.map_add _ (fun _ _ => rfl), Matrix.map_add _ (fun _ _ => rfl), neg_add,
      ← fromBlocks_add]
    rfl

theorem realForm_apply (Z : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0)) :
    realForm Z = reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (Z.map QuadraticAlgebra.re) (-Z.map QuadraticAlgebra.im)
        (Z.map QuadraticAlgebra.im) (Z.map QuadraticAlgebra.re)) := rfl

@[simp] theorem realForm_castAdd_castAdd (Z : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0))
    (i j : Fin n) : realForm Z (Fin.castAdd n i) (Fin.castAdd n j) = (Z i j).re := by
  simp only [realForm_apply, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    fromBlocks_apply₁₁, Matrix.map_apply]

@[simp] theorem realForm_castAdd_natAdd (Z : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0))
    (i j : Fin n) : realForm Z (Fin.castAdd n i) (Fin.natAdd n j) = -(Z i j).im := by
  simp only [realForm_apply, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₁₂, Matrix.neg_apply, Matrix.map_apply]

@[simp] theorem realForm_natAdd_castAdd (Z : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0))
    (i j : Fin n) : realForm Z (Fin.natAdd n i) (Fin.castAdd n j) = (Z i j).im := by
  simp only [realForm_apply, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_castAdd,
    finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₁, Matrix.map_apply]

@[simp] theorem realForm_natAdd_natAdd (Z : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0))
    (i j : Fin n) : realForm Z (Fin.natAdd n i) (Fin.natAdd n j) = (Z i j).re := by
  simp only [realForm_apply, reindex_apply, submatrix_apply, finSumFinEquiv_symm_apply_natAdd,
    fromBlocks_apply₂₂, Matrix.map_apply]

/-- The matrix with entries in `S[i]` read off from the leading and lower left blocks of a matrix
of degree `n + n`. -/
def complexPart (M : Matrix (Fin (n + n)) (Fin (n + n)) S) :
    Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0) :=
  Matrix.of fun i j => ⟨M (Fin.castAdd n i) (Fin.castAdd n j), M (Fin.natAdd n i) (Fin.castAdd n j)⟩

theorem complexPart_realForm (Z : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0)) :
    complexPart (realForm Z) = Z := by
  ext i j
  · simp only [complexPart, realForm_apply, reindex_apply, Matrix.of_apply, submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, fromBlocks_apply₁₁, Matrix.map_apply]
  · simp only [complexPart, realForm_apply, reindex_apply, Matrix.of_apply, submatrix_apply,
      finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd, fromBlocks_apply₂₁,
      Matrix.map_apply]

theorem realForm_injective :
    Function.Injective (realForm : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0) → _) :=
  Function.LeftInverse.injective complexPart_realForm

/-- The complex structure `[[0, -1], [1, 0]]` of degree `n + n`. -/
def complexStructure (n : ℕ) (S : Type*) [CommRing S] : Matrix (Fin (n + n)) (Fin (n + n)) S :=
  reindex finSumFinEquiv finSumFinEquiv (fromBlocks 0 (-1) 1 0)

theorem map_complexStructure (f : S →+* T) :
    (complexStructure n S).map f = complexStructure n T := by
  rw [complexStructure, complexStructure, reindex_apply, reindex_apply, ← submatrix_map,
    fromBlocks_map, Matrix.map_zero _ (map_zero f), Matrix.map_neg _ (map_neg f),
    Matrix.map_one _ (map_zero f) (map_one f)]

/-- The complex structure is the real form of `i`. -/
theorem complexStructure_eq_realForm :
    complexStructure n S = realForm (Matrix.diagonal fun _ => ⟨0, 1⟩) := by
  rw [complexStructure, realForm_apply]
  congr 2
  · ext i j
    simp [Matrix.diagonal_apply]
    split_ifs <;> rfl
  · ext i j
    simp only [Matrix.neg_apply, Matrix.map_apply, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> simp
  · ext i j
    simp only [Matrix.map_apply, Matrix.diagonal_apply, Matrix.one_apply]
    split_ifs <;> rfl
  · ext i j
    simp only [Matrix.map_apply, Matrix.diagonal_apply, Matrix.zero_apply]
    split_ifs <;> rfl

/-- Real forms commute with the complex structure. -/
theorem realForm_mul_complexStructure (Z : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0)) :
    realForm Z * complexStructure n S = complexStructure n S * realForm Z := by
  rw [complexStructure_eq_realForm, ← map_mul, ← map_mul, ← smul_one_eq_diagonal, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

/-- A matrix commuting with the complex structure is the real form of its complex part. -/
theorem realForm_complexPart (M : Matrix (Fin (n + n)) (Fin (n + n)) S)
    (h : M * complexStructure n S = complexStructure n S * M) : realForm (complexPart M) = M := by
  set N := reindex finSumFinEquiv.symm finSumFinEquiv.symm M with hN
  have hM : M = reindex finSumFinEquiv finSumFinEquiv N := by
    rw [hN, ← reindex_symm, Equiv.apply_symm_apply]
  rw [complexStructure, hM, ← reindex_mul', ← reindex_mul',
    (reindex finSumFinEquiv finSumFinEquiv).injective.eq_iff, ← fromBlocks_toBlocks N,
    fromBlocks_multiply, fromBlocks_multiply] at h
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_neg,
    Matrix.neg_mul, zero_add, add_zero, fromBlocks_inj] at h
  obtain ⟨h1, -, h3, -⟩ := h
  have hre : (complexPart M).map QuadraticAlgebra.re = N.toBlocks₁₁ := by
    ext i j
    simp [complexPart, hN, toBlocks₁₁, reindex_apply]
  have him : (complexPart M).map QuadraticAlgebra.im = N.toBlocks₂₁ := by
    ext i j
    simp [complexPart, hN, toBlocks₂₁, reindex_apply]
  rw [realForm_apply, hre, him]
  conv_rhs => rw [hM, ← fromBlocks_toBlocks N]
  rw [h1, ← h3]

/-- The conjugate transpose of a matrix with entries in `S[i]`. -/
def gaussianConjTranspose (Z : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0)) :
    Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0) :=
  Matrix.of fun i j => ⟨(Z j i).re, -(Z j i).im⟩

/-- The real form carries the conjugate transpose to the transpose. -/
theorem realForm_gaussianConjTranspose (Z : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0)) :
    realForm (gaussianConjTranspose Z) = (realForm Z)ᵀ := by
  rw [realForm_apply, realForm_apply, transpose_reindex, fromBlocks_transpose]
  congr 2
  ext i j
  simp [gaussianConjTranspose]

theorem realForm_map (f : S →+* T) (Z : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0)) :
    (realForm Z).map f = realForm (Z.map (gaussianMap f)) := by
  rw [realForm_apply, realForm_apply, reindex_apply, reindex_apply, ← submatrix_map, fromBlocks_map,
    Matrix.map_neg _ (map_neg f)]
  rfl

theorem complexPart_map (f : S →+* T) (M : Matrix (Fin (n + n)) (Fin (n + n)) S) :
    complexPart (M.map f) = (complexPart M).map (gaussianMap f) := rfl

end RealForm

section Commutant

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The invertible matrices commuting with a fixed matrix. -/
def commutantSubgroup {S : Type*} [CommRing S] (C : Matrix (Fin n) (Fin n) S) :
    Subgroup (GL (Fin n) S) where
  carrier := {g | g.val * C = C * g.val}
  one_mem' := by
    change (1 : Matrix (Fin n) (Fin n) S) * C = C * 1
    rw [Matrix.one_mul, Matrix.mul_one]
  mul_mem' {g h} hg hh := by
    change g.val * h.val * C = C * (g.val * h.val)
    rw [Matrix.mul_assoc, hh, ← Matrix.mul_assoc, hg, Matrix.mul_assoc]
  inv_mem' {g} hg := by
    change (g⁻¹).val * C = C * (g⁻¹).val
    have h1 : (g⁻¹).val * g.val = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
    have h2 : g.val * (g⁻¹).val = 1 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
    have hg' : g.val * C = C * g.val := hg
    calc (g⁻¹).val * C = (g⁻¹).val * (C * g.val) * (g⁻¹).val := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, h2, Matrix.mul_one]
      _ = (g⁻¹).val * g.val * C * (g⁻¹).val := by
          rw [← hg']
          simp only [Matrix.mul_assoc]
      _ = C * (g⁻¹).val := by rw [h1, Matrix.one_mul]

private theorem commutant_iff (C : Matrix (Fin n) (Fin n) R) {S : Type*} [CommRing S]
    [Algebra R S] (g : GL (Fin n) S) :
    Satisfies (vecOfMatrix (matrixVariables R Fin.castSucc * C.map MvPolynomial.C -
      C.map MvPolynomial.C * matrixVariables R Fin.castSucc)) g ↔
        g ∈ commutantSubgroup (C.map (algebraMap R S)) := by
  rw [satisfies_vecOfMatrix_iff, map_sub, map_mul, map_mul, aeval_mapMatrix_C,
    aeval_matrixVariables_coordinates, sub_eq_zero]
  rfl

/-- The matrix group of invertible matrices commuting with a fixed matrix `C`. -/
noncomputable def commutant (C : Matrix (Fin n) (Fin n) R) : MatrixAlgGroup.{u, v} R n :=
  ofSubgroups (vecOfMatrix (matrixVariables R Fin.castSucc * C.map MvPolynomial.C -
      C.map MvPolynomial.C * matrixVariables R Fin.castSucc))
    (fun S _ _ => commutantSubgroup (C.map (algebraMap R S))) (fun _ _ _ g => commutant_iff C g)

variable (C : Matrix (Fin n) (Fin n) R) (S : Type v) [CommRing S] [Algebra R S]

theorem mem_points_commutant (g : GL (Fin n) S) :
    g ∈ (commutant.{u, v} C).points S ↔
      g.val * C.map (algebraMap R S) = C.map (algebraMap R S) * g.val := by
  rw [commutant, points_ofSubgroups]
  rfl

/-- The Lie algebra of the commutant of `C` consists of the matrices commuting with `C`. -/
theorem mem_lieAlgebra_commutant (X : Matrix (Fin n) (Fin n) S) :
    X ∈ (commutant.{u, v} C).lieAlgebra S ↔
      X * C.map (algebraMap R S) = C.map (algebraMap R S) * X := by
  rw [mem_lieAlgebra, mem_points_commutant, tangentUnit_val, tangentMatrix]
  have hC : C.map (algebraMap R (DualNumber S)) = (C.map (algebraMap R S)).map inl :=
    Matrix.ext fun _ _ => rfl
  rw [hC, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, map_inr_mul_map_inl,
    map_inl_mul_map_inr, add_right_inj]
  constructor
  · intro h
    ext i j
    exact inr_injective (congrFun (congrFun h i) j)
  · intro h
    rw [h]

end Commutant

section ComplexForm

/-- The quadratic algebra `ℝ[i]` with `i² = -1` is the field of complex numbers. -/
def gaussianRealEquiv : QuadraticAlgebra ℝ (-1) 0 ≃+* ℂ where
  toFun z := ⟨z.re, z.im⟩
  invFun z := ⟨z.re, z.im⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' z w := Complex.ext (by simp [sub_eq_add_neg]) (by simp)
  map_add' z w := Complex.ext (by simp) (by simp)

variable {n : ℕ}

/-- The real form `[[A, -B], [B, A]]` of a complex matrix `A + iB`, a ring homomorphism from
complex matrices of degree `n` to real matrices of degree `n + n`. -/
noncomputable def complexRealForm (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →+* Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
  realForm.comp gaussianRealEquiv.symm.toRingHom.mapMatrix

theorem complexRealForm_apply (U : Matrix (Fin n) (Fin n) ℂ) :
    complexRealForm n U = reindex finSumFinEquiv finSumFinEquiv
      (fromBlocks (U.map Complex.re) (-U.map Complex.im) (U.map Complex.im) (U.map Complex.re)) :=
  rfl

theorem complexRealForm_injective : Function.Injective (complexRealForm n) := fun U V h => by
  have := realForm_injective h
  ext i j
  have hij := congrFun (congrFun this i) j
  exact gaussianRealEquiv.symm.injective hij

/-- The real form carries the conjugate transpose to the transpose. -/
theorem complexRealForm_star (U : Matrix (Fin n) (Fin n) ℂ) :
    complexRealForm n (star U) = (complexRealForm n U)ᵀ := by
  rw [complexRealForm, RingHom.comp_apply, RingHom.comp_apply, ← realForm_gaussianConjTranspose]
  congr 1

theorem complexRealForm_mul_complexStructure (U : Matrix (Fin n) (Fin n) ℂ) :
    complexRealForm n U * complexStructure n ℝ = complexStructure n ℝ * complexRealForm n U :=
  realForm_mul_complexStructure _

/-- A real matrix commuting with the complex structure is the real form of a complex matrix. -/
theorem exists_complexRealForm (M : Matrix (Fin (n + n)) (Fin (n + n)) ℝ)
    (h : M * complexStructure n ℝ = complexStructure n ℝ * M) :
    ∃ U, complexRealForm n U = M :=
  ⟨gaussianRealEquiv.toRingHom.mapMatrix (complexPart M), by
    have hc : gaussianRealEquiv.symm.toRingHom.mapMatrix
        (gaussianRealEquiv.toRingHom.mapMatrix (complexPart M)) = complexPart M :=
      Matrix.ext fun i j => gaussianRealEquiv.symm_apply_apply _
    rw [complexRealForm, RingHom.comp_apply, hc]
    exact realForm_complexPart M h⟩

end ComplexForm

section UnitaryGroup

/-- The unitary group `U(n)` as a real matrix group of degree `n + n`: the orthogonal matrices
commuting with the complex structure. Its real points are the real forms of the complex unitary
matrices. -/
noncomputable def unitary (n : ℕ) : MatrixAlgGroup.{0, v} ℝ (n + n) :=
  (formIsometry.{0, v} (1 : Matrix (Fin (n + n)) (Fin (n + n)) ℝ)).inf
    (commutant.{0, v} (complexStructure n ℝ))

variable {n : ℕ} (S : Type v) [CommRing S] [Algebra ℝ S]

theorem mem_points_unitary (g : GL (Fin (n + n)) S) :
    g ∈ (unitary.{v} n).points S ↔ g.valᵀ * g.val = 1 ∧
      g.val * complexStructure n S = complexStructure n S * g.val := by
  rw [unitary, points_inf, Subgroup.mem_inf, mem_points_formIsometry, mem_points_commutant,
    map_complexStructure, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]

/-- The Lie algebra of the unitary group consists of the skew-symmetric matrices commuting with
the complex structure. -/
theorem mem_lieAlgebra_unitary (X : Matrix (Fin (n + n)) (Fin (n + n)) S) :
    X ∈ (unitary.{v} n).lieAlgebra S ↔ Xᵀ = -X ∧
      X * complexStructure n S = complexStructure n S * X := by
  rw [unitary, lieAlgebra_inf, LieSubalgebra.mem_inf, lieAlgebra_formIsometry_one,
    LieAlgebra.Orthogonal.mem_so, mem_lieAlgebra_commutant, map_complexStructure]

/-- The real points of the unitary group are the real forms of Mathlib's complex unitary
matrices. -/
theorem mem_points_unitary_real (g : GL (Fin (n + n)) ℝ) :
    g ∈ (unitary.{0} n).points ℝ ↔
      ∃ U ∈ Matrix.unitaryGroup (Fin n) ℂ, complexRealForm n U = g.val := by
  rw [mem_points_unitary]
  constructor
  · rintro ⟨hO, hJ⟩
    obtain ⟨U, hU⟩ := exists_complexRealForm g.val hJ
    refine ⟨U, ?_, hU⟩
    rw [Matrix.mem_unitaryGroup_iff']
    apply complexRealForm_injective
    rw [map_mul, complexRealForm_star, hU, map_one, hO]
  · rintro ⟨U, hU, hUg⟩
    rw [← hUg]
    refine ⟨?_, complexRealForm_mul_complexStructure U⟩
    rw [← complexRealForm_star, ← map_mul, (Matrix.mem_unitaryGroup_iff').mp hU, map_one]

/-- The Cayley transform `(1 - X)(1 + X)⁻¹` maps each element `X` of the Lie algebra of the
unitary group with `1 + X` invertible to a point of the unitary group. -/
theorem exists_mem_points_unitary_cayley {X : Matrix (Fin (n + n)) (Fin (n + n)) S}
    (hX : X ∈ (unitary.{v} n).lieAlgebra S) (h : IsUnit (1 + X).det) :
    ∃ g ∈ (unitary.{v} n).points S, g.val = cayley X := by
  have hX' := hX
  rw [unitary, lieAlgebra_inf, LieSubalgebra.mem_inf] at hX'
  obtain ⟨g, hg, hgv⟩ := exists_mem_points_formIsometry_cayley (1 : Matrix (Fin (n + n)) _ ℝ)
    (by rw [Matrix.det_one]; exact isUnit_one) hX'.1 h
  refine ⟨g, ?_, hgv⟩
  rw [unitary, points_inf, Subgroup.mem_inf, mem_points_commutant, map_complexStructure]
  refine ⟨hg, ?_⟩
  rw [mem_lieAlgebra_commutant, map_complexStructure] at hX'
  obtain ⟨-, hJ⟩ := hX'
  set J := complexStructure n S
  have hP : (1 + X) * J = J * (1 + X) := by rw [add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hJ]
  have hQ : (1 - X) * J = J * (1 - X) := by rw [sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hJ]
  have hPi : (1 + X)⁻¹ * J = J * (1 + X)⁻¹ := by
    calc (1 + X)⁻¹ * J = (1 + X)⁻¹ * (J * (1 + X)) * (1 + X)⁻¹ := by
          rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ h, Matrix.mul_one]
      _ = (1 + X)⁻¹ * ((1 + X) * J) * (1 + X)⁻¹ := by rw [hP]
      _ = J * (1 + X)⁻¹ := by rw [← Matrix.mul_assoc, nonsing_inv_mul _ h, Matrix.one_mul]
  rw [hgv, cayley, Matrix.mul_assoc, hPi, ← Matrix.mul_assoc, hQ, Matrix.mul_assoc]

/-- The real form `[[η, 0], [0, η]]` of the indefinite Hermitian form `η = diag(1^p, (-1)^q)`. -/
def indefiniteRealForm (p q : ℕ) : Matrix (Fin (p + q + (p + q))) (Fin (p + q + (p + q))) ℝ :=
  reindex finSumFinEquiv finSumFinEquiv
    (fromBlocks (indefiniteForm p q ℝ) 0 0 (indefiniteForm p q ℝ))

theorem complexRealForm_indefiniteForm (p q : ℕ) :
    complexRealForm (p + q) (indefiniteForm p q ℂ) = indefiniteRealForm p q := by
  have hη : indefiniteForm p q ℂ = (indefiniteForm p q ℝ).map Complex.ofRealHom :=
    (map_indefiniteForm p q Complex.ofRealHom).symm
  rw [complexRealForm_apply, indefiniteRealForm, hη, Matrix.map_map, Matrix.map_map]
  congr 2
  ext i j
  simp

/-- The indefinite unitary group `U(p, q)` as a real matrix group of degree `2(p + q)`: the
isometries of the real form of `diag(1^p, (-1)^q)` commuting with the complex structure. Its real
points are the real forms of the complex matrices `U` with `Uᴴ η U = η`. -/
noncomputable def unitaryIndefinite (p q : ℕ) : MatrixAlgGroup.{0, v} ℝ (p + q + (p + q)) :=
  (formIsometry.{0, v} (indefiniteRealForm p q)).inf (commutant.{0, v} (complexStructure (p + q) ℝ))

/-- The real points of `U(p, q)` are the real forms of the complex matrices preserving the
Hermitian form `diag(1^p, (-1)^q)`. -/
theorem mem_points_unitaryIndefinite_real (p q : ℕ) (g : GL (Fin (p + q + (p + q))) ℝ) :
    g ∈ (unitaryIndefinite.{0} p q).points ℝ ↔
      ∃ U : Matrix (Fin (p + q)) (Fin (p + q)) ℂ,
        star U * indefiniteForm p q ℂ * U = indefiniteForm p q ℂ ∧ complexRealForm _ U = g.val := by
  have hm : (indefiniteRealForm p q).map (algebraMap ℝ ℝ) = indefiniteRealForm p q :=
    Matrix.ext fun _ _ => rfl
  have hJ : (complexStructure (p + q) ℝ).map (algebraMap ℝ ℝ) = complexStructure (p + q) ℝ :=
    Matrix.ext fun _ _ => rfl
  rw [unitaryIndefinite, points_inf, Subgroup.mem_inf, mem_points_formIsometry, hm,
    mem_points_commutant, hJ]
  constructor
  · rintro ⟨hO, hC⟩
    obtain ⟨U, hU⟩ := exists_complexRealForm g.val hC
    refine ⟨U, complexRealForm_injective ?_, hU⟩
    rw [map_mul, map_mul, complexRealForm_star, hU, complexRealForm_indefiniteForm, hO]
  · rintro ⟨U, hU, hUg⟩
    rw [← hUg]
    refine ⟨?_, complexRealForm_mul_complexStructure U⟩
    rw [← complexRealForm_indefiniteForm, ← complexRealForm_star, ← map_mul, ← map_mul, hU]

variable (p q : ℕ) in
/-- The Lie algebra of `U(p, q)` consists of the matrices skew-adjoint for the real form of
`diag(1^p, (-1)^q)` that commute with the complex structure. -/
theorem mem_lieAlgebra_unitaryIndefinite
    (X : Matrix (Fin (p + q + (p + q))) (Fin (p + q + (p + q))) S) :
    X ∈ (unitaryIndefinite.{v} p q).lieAlgebra S ↔
      Matrix.IsSkewAdjoint ((indefiniteRealForm p q).map (algebraMap ℝ S)) X ∧
        X * complexStructure (p + q) S = complexStructure (p + q) S * X := by
  rw [unitaryIndefinite, lieAlgebra_inf, LieSubalgebra.mem_inf, lieAlgebra_formIsometry,
    mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule, mem_lieAlgebra_commutant,
    map_complexStructure]

end UnitaryGroup

section SpecialUnitary

variable {n : ℕ}

theorem complexPart_mul_of_commute {S : Type*} [CommRing S] (M N : Matrix (Fin (n + n)) (Fin (n + n)) S)
    (hM : M * complexStructure n S = complexStructure n S * M)
    (hN : N * complexStructure n S = complexStructure n S * N) :
    complexPart (M * N) = complexPart M * complexPart N := by
  conv_lhs => rw [← realForm_complexPart M hM, ← realForm_complexPart N hN, ← map_mul]
  exact complexPart_realForm _

theorem complexPart_one {S : Type*} [CommRing S] :
    complexPart (1 : Matrix (Fin (n + n)) (Fin (n + n)) S) = 1 := by
  rw [← map_one realForm, complexPart_realForm]

/-- The points of the unitary group whose complex determinant is one. -/
def specialUnitarySubgroup (S : Type v) [CommRing S] [Algebra ℝ S] : Subgroup (GL (Fin (n + n)) S) where
  carrier := {g | g ∈ (unitary.{v} n).points S ∧ (complexPart g.val).det = 1}
  one_mem' := ⟨Subgroup.one_mem _, by rw [Units.val_one, complexPart_one, det_one]⟩
  mul_mem' := by
    rintro g h ⟨hg, hdg⟩ ⟨hh, hdh⟩
    refine ⟨Subgroup.mul_mem _ hg hh, ?_⟩
    rw [Units.val_mul, complexPart_mul_of_commute _ _ ((mem_points_unitary S g).mp hg).2
      ((mem_points_unitary S h).mp hh).2, det_mul, hdg, hdh, mul_one]
  inv_mem' := by
    rintro g ⟨hg, hdg⟩
    have hgi := Subgroup.inv_mem _ hg
    refine ⟨hgi, ?_⟩
    have h1 := complexPart_mul_of_commute _ _ ((mem_points_unitary S g⁻¹).mp hgi).2
      ((mem_points_unitary S g).mp hg).2
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one, complexPart_one] at h1
    have h2 := congrArg det h1
    rw [det_one, det_mul, hdg, mul_one] at h2
    exact h2.symm

/-- The complex determinant of the matrix of entry variables, with real and imaginary parts
polynomials in the entries. -/
private noncomputable def complexDetPoly (n : ℕ) :
    QuadraticAlgebra (MvPolynomial (Fin ((n + n) * (n + n) + 1)) ℝ) (-1) 0 :=
  (complexPart (matrixVariables ℝ (n := n + n) Fin.castSucc)).det

private theorem gaussianMap_complexDetPoly {S : Type*} [CommRing S] [Algebra ℝ S]
    (g : GL (Fin (n + n)) S) :
    gaussianMap (aeval (coordinates g) : MvPolynomial _ ℝ →ₐ[ℝ] S).toRingHom (complexDetPoly n) =
      (complexPart g.val).det := by
  rw [complexDetPoly, RingHom.map_det, RingHom.mapMatrix_apply, ← complexPart_map]
  congr 2
  exact aeval_matrixVariables_coordinates g

private theorem specialUnitary_iff (S : Type v) [CommRing S] [Algebra ℝ S]
    (g : GL (Fin (n + n)) S) :
    Satisfies (Fin.append (unitary.{v} n).equations
      ![(complexDetPoly n).re - 1, (complexDetPoly n).im]) g ↔
        g ∈ specialUnitarySubgroup (n := n) S := by
  rw [satisfies_append]
  refine and_congr Iff.rfl ?_
  have hre := congrArg QuadraticAlgebra.re (gaussianMap_complexDetPoly g)
  have him := congrArg QuadraticAlgebra.im (gaussianMap_complexDetPoly g)
  simp only [gaussianMap_re, gaussianMap_im, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hre him
  simp only [Satisfies, Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, map_sub, map_one, hre, him, sub_eq_zero]
  exact ⟨fun h => QuadraticAlgebra.ext h.1 h.2, fun h => ⟨by rw [h]; rfl, by rw [h]; rfl⟩⟩

/-- The special unitary group `SU(n)` as a real matrix group of degree `n + n`: the points of the
unitary group whose complex determinant `det (A + iB)` is one, cut out by the real and imaginary
parts of that determinant. -/
noncomputable def specialUnitary (n : ℕ) : MatrixAlgGroup.{0, v} ℝ (n + n) :=
  ofSubgroups (Fin.append (unitary.{v} n).equations
      ![(complexDetPoly n).re - 1, (complexDetPoly n).im])
    (fun S _ _ => specialUnitarySubgroup S) (fun S _ _ g => specialUnitary_iff S g)

variable (S : Type v) [CommRing S] [Algebra ℝ S]

theorem mem_points_specialUnitary (g : GL (Fin (n + n)) S) :
    g ∈ (specialUnitary.{v} n).points S ↔
      g ∈ (unitary.{v} n).points S ∧ (complexPart g.val).det = 1 := by
  rw [specialUnitary, points_ofSubgroups]
  rfl

/-- The real points of the special unitary group are the real forms of Mathlib's complex special
unitary matrices. -/
theorem mem_points_specialUnitary_real (g : GL (Fin (n + n)) ℝ) :
    g ∈ (specialUnitary.{0} n).points ℝ ↔
      ∃ U ∈ Matrix.specialUnitaryGroup (Fin n) ℂ, complexRealForm n U = g.val := by
  rw [mem_points_specialUnitary, mem_points_unitary_real]
  have hdet : ∀ U : Matrix (Fin n) (Fin n) ℂ,
      (complexPart (complexRealForm n U)).det = gaussianRealEquiv.symm U.det := fun U => by
    rw [complexRealForm, RingHom.comp_apply, complexPart_realForm, ← RingHom.map_det]
    rfl
  constructor
  · rintro ⟨⟨U, hU, hUg⟩, hd⟩
    refine ⟨U, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨hU, ?_⟩, hUg⟩
    rw [← hUg, hdet] at hd
    rw [← gaussianRealEquiv.symm.injective.eq_iff, hd, map_one]
  · rintro ⟨U, hU, hUg⟩
    obtain ⟨hU1, hU2⟩ := Matrix.mem_specialUnitaryGroup_iff.mp hU
    refine ⟨⟨U, hU1, hUg⟩, ?_⟩
    rw [← hUg, hdet, hU2, map_one]

private theorem one_castAdd_castAdd {S : Type*} [CommRing S] (i j : Fin n) :
    (1 : Matrix (Fin (n + n)) (Fin (n + n)) S) (Fin.castAdd n i) (Fin.castAdd n j) =
      (1 : Matrix (Fin n) (Fin n) S) i j := by
  simp only [Matrix.one_apply, Fin.castAdd_inj]

private theorem one_natAdd_castAdd {S : Type*} [CommRing S] (i j : Fin n) :
    (1 : Matrix (Fin (n + n)) (Fin (n + n)) S) (Fin.natAdd n i) (Fin.castAdd n j) = 0 :=
  Matrix.one_apply_ne fun h => by
    have := congrArg Fin.val h
    simp only [Fin.val_natAdd, Fin.val_castAdd] at this
    omega

/-- The Lie algebra of the special unitary group consists of the elements of the Lie algebra of
the unitary group whose complex trace `tr A + i tr B` vanishes. -/
theorem mem_lieAlgebra_specialUnitary (X : Matrix (Fin (n + n)) (Fin (n + n)) S) :
    X ∈ (specialUnitary.{v} n).lieAlgebra S ↔
      X ∈ (unitary.{v} n).lieAlgebra S ∧ (complexPart X).trace = 0 := by
  rw [mem_lieAlgebra, mem_points_specialUnitary, ← mem_lieAlgebra]
  refine and_congr Iff.rfl ?_
  let e : QuadraticAlgebra (DualNumber S) (-1) 0 := ⟨DualNumber.eps, 0⟩
  let W := (complexPart X).map (gaussianMap (TrivSqZeroExt.inlHom S S))
  have heps : ∀ x : S, (DualNumber.eps : DualNumber S) * inl x = inr x := fun x => by
    simp only [DualNumber.eps, TrivSqZeroExt.inr_mul_inl, op_smul_eq_mul, one_mul]
  have hcp : complexPart (tangentUnit X).val = 1 + e • W := by
    refine Matrix.ext fun i j => QuadraticAlgebra.ext ?_ ?_
    · show tangentMatrix X (Fin.castAdd n i) (Fin.castAdd n j) = _
      rw [tangentMatrix_apply, one_castAdd_castAdd, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, QuadraticAlgebra.re_add, QuadraticAlgebra.re_mul]
      simp only [W, e, Matrix.map_apply, gaussianMap_re, gaussianMap_im, TrivSqZeroExt.inlHom_apply,
        mul_zero, zero_mul, add_zero, heps]
      rw [Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp only [inl_one, inl_zero, QuadraticAlgebra.re_one, QuadraticAlgebra.re_zero] <;>
        rfl
    · show tangentMatrix X (Fin.natAdd n i) (Fin.castAdd n j) = _
      rw [tangentMatrix_apply, one_natAdd_castAdd, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, QuadraticAlgebra.im_add, QuadraticAlgebra.im_mul]
      simp only [W, e, Matrix.map_apply, gaussianMap_re, gaussianMap_im, TrivSqZeroExt.inlHom_apply,
        mul_zero, zero_mul, add_zero, zero_add, heps, inl_zero]
      rw [Matrix.one_apply]
      split_ifs <;> simp only [QuadraticAlgebra.im_one, QuadraticAlgebra.im_zero, zero_add] <;> rfl
  have he : e ^ 2 = 0 := by
    ext <;> simp [e, pow_two, DualNumber.eps_mul_eps]
  have htr : W.trace = gaussianMap (TrivSqZeroExt.inlHom S S) (complexPart X).trace :=
    (AddMonoidHom.map_trace (gaussianMap (TrivSqZeroExt.inlHom S S)) _).symm
  rw [hcp, det_one_add_smul, he, mul_zero, add_zero, add_eq_left, htr]
  constructor
  · intro h
    have hre := congrArg QuadraticAlgebra.re h
    have him := congrArg QuadraticAlgebra.im h
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, gaussianMap_re, gaussianMap_im,
      e, TrivSqZeroExt.inlHom_apply, mul_zero, add_zero, zero_mul, QuadraticAlgebra.re_zero,
      QuadraticAlgebra.im_zero, DualNumber.eps, TrivSqZeroExt.inl_mul_inr, smul_eq_mul,
      mul_one, zero_add] at hre him
    exact QuadraticAlgebra.ext (inr_injective (hre.trans (inr_zero S).symm))
      (inr_injective (him.trans (inr_zero S).symm))
  · intro h
    rw [h, map_zero, zero_mul]

end SpecialUnitary

section Quaternion

open Quaternion

variable {R : Type*} [CommRing R]

/-- The matrix of left multiplication by a quaternion in the basis `1, i, j, k`. -/
def quaternionLeftMatrix (q : ℍ[R]) : Matrix (Fin 4) (Fin 4) R :=
  !![q.re, -q.imI, -q.imJ, -q.imK; q.imI, q.re, -q.imK, q.imJ; q.imJ, q.imK, q.re, -q.imI;
    q.imK, -q.imJ, q.imI, q.re]

/-- The matrix `quaternionLeftMatrix q` sends the coordinates of `p` in the basis `1, i, j, k` to
those of `q p`. -/
theorem quaternionLeftMatrix_mulVec (q p : ℍ[R]) :
    quaternionLeftMatrix q *ᵥ ![p.re, p.imI, p.imJ, p.imK] =
      ![(q * p).re, (q * p).imI, (q * p).imJ, (q * p).imK] := by
  ext i
  fin_cases i <;>
    simp [quaternionLeftMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> ring

/-- Left multiplication by quaternions as a ring homomorphism to real `4 × 4` matrices. -/
def quaternionLeftHom : ℍ[R] →+* Matrix (Fin 4) (Fin 4) R where
  toFun := quaternionLeftMatrix
  map_one' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionLeftMatrix]
  map_mul' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [quaternionLeftMatrix, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  map_zero' := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionLeftMatrix]
  map_add' p q := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [quaternionLeftMatrix] <;> ring

theorem quaternionLeftMatrix_star (q : ℍ[R]) :
    quaternionLeftMatrix (star q) = (quaternionLeftMatrix q)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionLeftMatrix]

theorem quaternionLeftMatrix_injective :
    Function.Injective (quaternionLeftMatrix : ℍ[R] → Matrix (Fin 4) (Fin 4) R) := by
  intro p q h
  have h0 := congrFun (congrFun h 0) 0
  have h1 := congrFun (congrFun h 1) 0
  have h2 := congrFun (congrFun h 2) 0
  have h3 := congrFun (congrFun h 3) 0
  simp [quaternionLeftMatrix] at h0 h1 h2 h3
  exact QuaternionAlgebra.ext h0 h1 h2 h3

/-- The matrix of right multiplication by `i` in the basis `1, i, j, k`. -/
def quaternionRightI (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

/-- The matrix of right multiplication by `j` in the basis `1, i, j, k`. -/
def quaternionRightJ (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0]

/-- The real `4 × 4` matrices commuting with the right multiplications by `i` and `j` are the
left multiplications. -/
theorem eq_quaternionLeftMatrix (M : Matrix (Fin 4) (Fin 4) R)
    (hi : M * quaternionRightI R = quaternionRightI R * M)
    (hj : M * quaternionRightJ R = quaternionRightJ R * M) :
    M = quaternionLeftMatrix (⟨M 0 0, M 1 0, M 2 0, M 3 0⟩ : ℍ[R]) := by
  have ci : ∀ a b, (M * quaternionRightI R) a b = (quaternionRightI R * M) a b := fun a b => by
    rw [hi]
  have cj : ∀ a b, (M * quaternionRightJ R) a b = (quaternionRightJ R * M) a b := fun a b => by
    rw [hj]
  have e1 : M 0 1 = -M 1 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_four, quaternionRightI] using ci 0 0
  have e2 : M 1 1 = M 0 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_four, quaternionRightI] using (ci 0 1).symm
  have e3 : M 2 1 = M 3 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_four, quaternionRightI] using ci 2 0
  have e4 : M 3 1 = -M 2 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_four, quaternionRightI] using ci 3 0
  have e5 : M 0 3 = M 1 2 := by simpa [Matrix.mul_apply, Fin.sum_univ_four, quaternionRightI] using ci 0 2
  have e6 : M 0 2 = -M 2 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_four, quaternionRightJ] using cj 0 0
  have e7 : M 1 2 = -M 3 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_four, quaternionRightJ] using cj 1 0
  have e8 : M 2 2 = M 0 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_four, quaternionRightJ] using cj 2 0
  have e9 : M 3 2 = M 1 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_four, quaternionRightJ] using cj 3 0
  have e10 : M 1 3 = -M 3 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_four, quaternionRightJ] using cj 1 1
  have e11 : M 2 3 = M 0 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_four, quaternionRightJ] using cj 2 1
  have e12 : M 3 3 = M 1 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_four, quaternionRightJ] using cj 3 1
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [quaternionLeftMatrix, e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12]

end Quaternion

section CompactSymplectic

open Quaternion

variable {R T : Type*} [CommRing R] [CommRing T] {n : ℕ}

/-- The real form of degree `n * 4` of a quaternionic matrix of degree `n`: the block matrix whose
block `(i, j)` of size four is the left multiplication by the entry `(i, j)`, with the index
`(i, a)` at `finProdFinEquiv (i, a)`. -/
noncomputable def quaternionRealForm (n : ℕ) :
    Matrix (Fin n) (Fin n) ℍ[R] →+* Matrix (Fin (n * 4)) (Fin (n * 4)) R :=
  ((reindexRingEquiv R finProdFinEquiv).toRingHom.comp
    (compRingEquiv (Fin n) (Fin 4) R).toRingHom).comp quaternionLeftHom.mapMatrix

theorem quaternionRealForm_apply (Q : Matrix (Fin n) (Fin n) ℍ[R]) (i j : Fin n) (a b : Fin 4) :
    quaternionRealForm n Q (finProdFinEquiv (i, a)) (finProdFinEquiv (j, b)) =
      quaternionLeftMatrix (Q i j) a b := by
  simp [quaternionRealForm, coe_reindexRingEquiv, reindex_apply, quaternionLeftHom]

theorem quaternionRealForm_star (Q : Matrix (Fin n) (Fin n) ℍ[R]) :
    quaternionRealForm n (star Q) = (quaternionRealForm n Q)ᵀ := by
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective y
  rw [Matrix.transpose_apply, quaternionRealForm_apply, quaternionRealForm_apply, Matrix.star_apply,
    quaternionLeftMatrix_star, Matrix.transpose_apply]

theorem quaternionRealForm_injective :
    Function.Injective (quaternionRealForm (R := R) n) := by
  intro P Q h
  refine Matrix.ext fun i j => quaternionLeftMatrix_injective ?_
  ext a b
  have := congrFun (congrFun h (finProdFinEquiv (i, a))) (finProdFinEquiv (j, b))
  rwa [quaternionRealForm_apply, quaternionRealForm_apply] at this

/-- The block diagonal matrix of degree `n * 4` with all diagonal blocks equal to `P`. -/
noncomputable def quaternionRightBlock (n : ℕ) (P : Matrix (Fin 4) (Fin 4) R) :
    Matrix (Fin (n * 4)) (Fin (n * 4)) R :=
  reindexRingEquiv R finProdFinEquiv (compRingEquiv (Fin n) (Fin 4) R (Matrix.diagonal fun _ => P))

theorem map_quaternionRightBlock (f : R →+* T) (P : Matrix (Fin 4) (Fin 4) R) :
    (quaternionRightBlock n P).map f = quaternionRightBlock n (P.map f) := by
  ext x y
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨j, b⟩, rfl⟩ := finProdFinEquiv.surjective y
  simp only [quaternionRightBlock, coe_reindexRingEquiv, reindex_apply, Matrix.map_apply,
    submatrix_apply, Equiv.symm_apply_apply, compRingEquiv_apply, comp_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

theorem map_quaternionRightI (f : R →+* T) : (quaternionRightI R).map f = quaternionRightI T := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [quaternionRightI]

theorem map_quaternionRightJ (f : R →+* T) : (quaternionRightJ R).map f = quaternionRightJ T := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [quaternionRightJ]

/-- A block matrix commutes with a block diagonal matrix of blocks `P` exactly when each of its
blocks commutes with `P`. -/
private theorem commute_quaternionRightBlock_iff
    (N : Matrix (Fin n) (Fin n) (Matrix (Fin 4) (Fin 4) R)) (P : Matrix (Fin 4) (Fin 4) R) :
    reindexRingEquiv R finProdFinEquiv (compRingEquiv (Fin n) (Fin 4) R N) *
        quaternionRightBlock n P =
      quaternionRightBlock n P *
        reindexRingEquiv R finProdFinEquiv (compRingEquiv (Fin n) (Fin 4) R N) ↔
      ∀ i j, N i j * P = P * N i j := by
  rw [quaternionRightBlock]
  simp only [← map_mul, EmbeddingLike.apply_eq_iff_eq]
  constructor
  · intro h i j
    have := congrFun (congrFun h i) j
    rwa [Matrix.mul_diagonal, Matrix.diagonal_mul] at this
  · intro h
    refine Matrix.ext fun i j => ?_
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul, h i j]

private theorem exists_block (M : Matrix (Fin (n * 4)) (Fin (n * 4)) R) :
    ∃ N, reindexRingEquiv R finProdFinEquiv (compRingEquiv (Fin n) (Fin 4) R N) = M :=
  ⟨(compRingEquiv (Fin n) (Fin 4) R).symm ((reindexRingEquiv R finProdFinEquiv).symm M), by
    simp only [RingEquiv.apply_symm_apply]⟩

private theorem quaternionRealForm_eq (Q : Matrix (Fin n) (Fin n) ℍ[R]) :
    quaternionRealForm n Q = reindexRingEquiv R finProdFinEquiv
      (compRingEquiv (Fin n) (Fin 4) R (quaternionLeftHom.mapMatrix Q)) := rfl

/-- The real matrices of degree `n * 4` commuting with the block right multiplications by `i` and
`j` are the real forms of quaternionic matrices. -/
theorem exists_quaternionRealForm (M : Matrix (Fin (n * 4)) (Fin (n * 4)) R)
    (hi : M * quaternionRightBlock n (quaternionRightI R) =
      quaternionRightBlock n (quaternionRightI R) * M)
    (hj : M * quaternionRightBlock n (quaternionRightJ R) =
      quaternionRightBlock n (quaternionRightJ R) * M) :
    ∃ Q, quaternionRealForm n Q = M := by
  obtain ⟨N, rfl⟩ := exists_block M
  rw [commute_quaternionRightBlock_iff] at hi hj
  refine ⟨fun i j => ⟨N i j 0 0, N i j 1 0, N i j 2 0, N i j 3 0⟩, ?_⟩
  have hN : quaternionLeftHom.mapMatrix (fun i j => (⟨N i j 0 0, N i j 1 0, N i j 2 0, N i j 3 0⟩ :
      ℍ[R])) = N :=
    Matrix.ext fun i j => (eq_quaternionLeftMatrix (N i j) (hi i j) (hj i j)).symm
  conv_rhs => rw [← hN]
  rfl

end CompactSymplectic

section CompactSymplecticGroup

open Quaternion

/-- The compact symplectic group `Sp(n)`, the quaternionic unitary group, as a real matrix group
of degree `n * 4`: the orthogonal matrices commuting with the block right multiplications by `i`
and `j`, the real forms of the quaternionic matrices `Q` with `Q* Q = 1`. -/
noncomputable def compactSymplectic (n : ℕ) : MatrixAlgGroup.{0, v} ℝ (n * 4) :=
  ((formIsometry.{0, v} (1 : Matrix (Fin (n * 4)) (Fin (n * 4)) ℝ)).inf
    (commutant.{0, v} (quaternionRightBlock n (quaternionRightI ℝ)))).inf
      (commutant.{0, v} (quaternionRightBlock n (quaternionRightJ ℝ)))

variable {n : ℕ} (S : Type v) [CommRing S] [Algebra ℝ S]

theorem mem_points_compactSymplectic (g : GL (Fin (n * 4)) S) :
    g ∈ (compactSymplectic.{v} n).points S ↔ g.valᵀ * g.val = 1 ∧
      g.val * quaternionRightBlock n (quaternionRightI S) =
        quaternionRightBlock n (quaternionRightI S) * g.val ∧
      g.val * quaternionRightBlock n (quaternionRightJ S) =
        quaternionRightBlock n (quaternionRightJ S) * g.val := by
  rw [compactSymplectic, points_inf, points_inf, Subgroup.mem_inf, Subgroup.mem_inf,
    mem_points_formIsometry, mem_points_commutant, mem_points_commutant, map_quaternionRightBlock,
    map_quaternionRightBlock, map_quaternionRightI, map_quaternionRightJ,
    Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one, and_assoc]

/-- The Lie algebra of the compact symplectic group consists of the skew-symmetric matrices
commuting with the block right multiplications by `i` and `j`. -/
theorem mem_lieAlgebra_compactSymplectic (X : Matrix (Fin (n * 4)) (Fin (n * 4)) S) :
    X ∈ (compactSymplectic.{v} n).lieAlgebra S ↔ Xᵀ = -X ∧
      X * quaternionRightBlock n (quaternionRightI S) =
        quaternionRightBlock n (quaternionRightI S) * X ∧
      X * quaternionRightBlock n (quaternionRightJ S) =
        quaternionRightBlock n (quaternionRightJ S) * X := by
  rw [compactSymplectic, lieAlgebra_inf, lieAlgebra_inf, LieSubalgebra.mem_inf,
    LieSubalgebra.mem_inf, lieAlgebra_formIsometry_one, LieAlgebra.Orthogonal.mem_so,
    mem_lieAlgebra_commutant, mem_lieAlgebra_commutant, map_quaternionRightBlock,
    map_quaternionRightBlock, map_quaternionRightI, map_quaternionRightJ, and_assoc]

/-- The real points of the compact symplectic group are the real forms of the quaternionic
matrices `Q` with `Q* Q = 1`. -/
theorem mem_points_compactSymplectic_real (g : GL (Fin (n * 4)) ℝ) :
    g ∈ (compactSymplectic.{0} n).points ℝ ↔
      ∃ Q : Matrix (Fin n) (Fin n) ℍ[ℝ], star Q * Q = 1 ∧ quaternionRealForm n Q = g.val := by
  rw [mem_points_compactSymplectic]
  constructor
  · rintro ⟨hO, hi, hj⟩
    obtain ⟨Q, hQ⟩ := exists_quaternionRealForm g.val hi hj
    refine ⟨Q, quaternionRealForm_injective ?_, hQ⟩
    rw [map_mul, quaternionRealForm_star, hQ, map_one, hO]
  · rintro ⟨Q, hQ, hQg⟩
    rw [← hQg]
    have hc : ∀ P : Matrix (Fin 4) (Fin 4) ℝ,
        (∀ q : ℍ[ℝ], quaternionLeftMatrix q * P = P * quaternionLeftMatrix q) →
        quaternionRealForm n Q * quaternionRightBlock n P =
          quaternionRightBlock n P * quaternionRealForm n Q := fun P hP => by
      rw [quaternionRealForm_eq, commute_quaternionRightBlock_iff]
      intro i j
      exact hP (Q i j)
    refine ⟨?_, hc _ fun q => ?_, hc _ fun q => ?_⟩
    · rw [← quaternionRealForm_star, ← map_mul, hQ, map_one]
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [quaternionLeftMatrix, quaternionRightI, Matrix.mul_apply, Fin.sum_univ_four]
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [quaternionLeftMatrix, quaternionRightJ, Matrix.mul_apply, Fin.sum_univ_four]

/-- The real points of `Sp(1)` are the left multiplications by the unit quaternions. -/
theorem mem_points_compactSymplectic_one (g : GL (Fin (1 * 4)) ℝ) :
    g ∈ (compactSymplectic.{0} 1).points ℝ ↔
      ∃ q ∈ _root_.unitary ℍ[ℝ], quaternionRealForm 1 (Matrix.of fun _ _ => q) = g.val := by
  rw [mem_points_compactSymplectic_real]
  constructor
  · rintro ⟨Q, hQ, hQg⟩
    have h00 : star (Q 0 0) * Q 0 0 = 1 := by
      have := congrFun (congrFun hQ 0) 0
      rwa [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_apply, Matrix.one_apply_eq] at this
    refine ⟨Q 0 0, Unitary.mem_iff.mpr ⟨h00, ?_⟩, ?_⟩
    · rw [Quaternion.self_mul_star, ← Quaternion.star_mul_self, h00]
    · rw [← hQg]
      congr 1
      refine Matrix.ext fun i j => ?_
      rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
      rfl
  · rintro ⟨q, hq, hqg⟩
    refine ⟨Matrix.of fun _ _ => q, Matrix.ext fun i j => ?_, hqg⟩
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.star_apply, Matrix.one_apply_eq]
    exact (Unitary.mem_iff.mp hq).1

end CompactSymplecticGroup

section PolynomialAdjoint

variable {n : ℕ} (S : Type v) [CommRing S] [Algebra ℝ S]

private theorem isUnit_det_one {m : ℕ} : IsUnit (1 : Matrix (Fin m) (Fin m) ℝ).det := by
  rw [Matrix.det_one]
  exact isUnit_one

/-- The points of the unitary group are isometries of the identity form. -/
theorem points_unitary_le (T : Type v) [CommRing T] [Algebra ℝ T] :
    (unitary.{v} n).points T ≤
      (formIsometry.{0, v} (1 : Matrix (Fin (n + n)) (Fin (n + n)) ℝ)).points T := by
  rw [unitary, points_inf]
  exact inf_le_left

/-- The points of the special unitary group are points of the unitary group. -/
theorem points_specialUnitary_le (T : Type v) [CommRing T] [Algebra ℝ T] :
    (specialUnitary.{v} n).points T ≤ (unitary.{v} n).points T :=
  fun g hg => ((mem_points_specialUnitary T g).mp hg).1

/-- The points of `U(p, q)` are isometries of the form `indefiniteRealForm p q`. -/
theorem points_unitaryIndefinite_le (p q : ℕ) (T : Type v) [CommRing T] [Algebra ℝ T] :
    (unitaryIndefinite.{v} p q).points T ≤
      (formIsometry.{0, v} (indefiniteRealForm p q)).points T := by
  rw [unitaryIndefinite, points_inf]
  exact inf_le_left

/-- The points of the compact symplectic group are isometries of the identity form. -/
theorem points_compactSymplectic_le (T : Type v) [CommRing T] [Algebra ℝ T] :
    (compactSymplectic.{v} n).points T ≤
      (formIsometry.{0, v} (1 : Matrix (Fin (n * 4)) (Fin (n * 4)) ℝ)).points T := by
  rw [compactSymplectic, points_inf, points_inf]
  exact inf_le_left.trans inf_le_left

/-- The form `indefiniteRealForm p q` is nondegenerate. -/
theorem isUnit_det_indefiniteRealForm (p q : ℕ) : IsUnit (indefiniteRealForm p q).det := by
  rw [indefiniteRealForm, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁]
  exact (isUnit_det_indefiniteForm p q).mul (isUnit_det_indefiniteForm p q)

/-- The adjoint action of the unitary group `U_n` is the polynomial map `formConjPoly 1`,
`(g, X) ↦ g X gᵀ`, in the entries. -/
theorem aeval_formConjPoly_adjoint_unitary (g : (unitary.{v} n).points S)
    (X : (unitary.{v} n).lieAlgebra S) (i : Fin ((n + n) * (n + n))) :
    aeval (Fin.append (vecOfMatrix g.val.val) (vecOfMatrix X.val))
        (formConjPoly (1 : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) i) =
      vecOfMatrix ((unitary.{v} n).adjoint g X).val i :=
  aeval_formConjPoly_adjoint_of_le _ isUnit_det_one _ points_unitary_le g X i

/-- The adjoint action of the special unitary group `SU_n` is the polynomial map
`formConjPoly 1`, `(g, X) ↦ g X gᵀ`, in the entries. -/
theorem aeval_formConjPoly_adjoint_specialUnitary (g : (specialUnitary.{v} n).points S)
    (X : (specialUnitary.{v} n).lieAlgebra S) (i : Fin ((n + n) * (n + n))) :
    aeval (Fin.append (vecOfMatrix g.val.val) (vecOfMatrix X.val))
        (formConjPoly (1 : Matrix (Fin (n + n)) (Fin (n + n)) ℝ) i) =
      vecOfMatrix ((specialUnitary.{v} n).adjoint g X).val i :=
  aeval_formConjPoly_adjoint_of_le _ isUnit_det_one _
    (fun T _ _ => (points_specialUnitary_le T).trans (points_unitary_le T)) g X i

/-- The adjoint action of the indefinite unitary group `U(p, q)` is the polynomial map
`formConjPoly`, `(g, X) ↦ g X η gᵀ η` for `η = indefiniteRealForm p q`, in the entries. -/
theorem aeval_formConjPoly_adjoint_unitaryIndefinite (p q : ℕ)
    (g : (unitaryIndefinite.{v} p q).points S) (X : (unitaryIndefinite.{v} p q).lieAlgebra S)
    (i : Fin ((p + q + (p + q)) * (p + q + (p + q)))) :
    aeval (Fin.append (vecOfMatrix g.val.val) (vecOfMatrix X.val))
        (formConjPoly (indefiniteRealForm p q) i) =
      vecOfMatrix ((unitaryIndefinite.{v} p q).adjoint g X).val i :=
  aeval_formConjPoly_adjoint_of_le _ (isUnit_det_indefiniteRealForm p q) _
    (points_unitaryIndefinite_le p q) g X i

/-- The adjoint action of the compact symplectic group `Sp(n)` is the polynomial map
`formConjPoly 1`, `(g, X) ↦ g X gᵀ`, in the entries. -/
theorem aeval_formConjPoly_adjoint_compactSymplectic (g : (compactSymplectic.{v} n).points S)
    (X : (compactSymplectic.{v} n).lieAlgebra S) (i : Fin (n * 4 * (n * 4))) :
    aeval (Fin.append (vecOfMatrix g.val.val) (vecOfMatrix X.val))
        (formConjPoly (1 : Matrix (Fin (n * 4)) (Fin (n * 4)) ℝ) i) =
      vecOfMatrix ((compactSymplectic.{v} n).adjoint g X).val i :=
  aeval_formConjPoly_adjoint_of_le _ isUnit_det_one _ points_compactSymplectic_le g X i

end PolynomialAdjoint

end MatrixAlgGroup

end OpenTanuki.AlgebraicGroups
