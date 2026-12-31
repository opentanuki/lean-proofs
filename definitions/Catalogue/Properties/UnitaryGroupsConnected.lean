import Catalogue.Properties.BaseChangeDescent
import Catalogue.Properties.Families.LinearGroups
import Catalogue.UnitaryGroups
import Catalogue.SpecialUnitaryGroups
import Catalogue.SpecialUnitaryGroupSu2
import Catalogue.SpecialUnitaryGroupSu3

/-! The unitary groups `U(n)` and `SU(n)` are connected.

The real algebraic group `U(n)` consists of the orthogonal matrices of degree `n + n` commuting
with the complex structure, the real forms `[[A, -B], [B, A]]` of the complex matrices `A + iB`.
Over a commutative `ℂ`-algebra `S`, with `ι` the image of `i`, the points of `U(n)` correspond to
`GL_n(S)`: a point `g` gives `X := A + ιB` with inverse `(A - ιB)ᵀ`, and an invertible `X` gives
back the real form of `A + iB` with `A := (X + (X⁻¹)ᵀ)/2` and `B := (X - (X⁻¹)ᵀ)/(2ι)`.

* `isDomain_coordinateRing_unitaryC`: the coordinate ring of `U(n)_ℂ` is an integral domain.
  The real form of the generic invertible matrix over the localization `ℂ[x_ij][det⁻¹]` is a point
  of `U(n)_ℂ`, and the homomorphism back that sends `x_ij` to the entries of `A + ιB` for the
  universal point is a retraction.
* `isDomain_coordinateRing_specialUnitaryC`: the same for `SU(n)_ℂ`, `n ≥ 1`, from the generic
  matrix `X diag(det X⁻¹, 1, …, 1)` of determinant `1`.
* `isConnectedAlgGroup_unitaryGroups`, `isConnectedAlgGroup_specialUnitaryGroups`: `U(n)` and
  `SU(n)` are connected, since their coordinate rings embed into those of their base changes to
  `ℂ`; the cases `SU(2)` and `SU(3)` follow. -/

namespace Catalogue.Properties.UnitaryGroupsConnected

open OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup Matrix MvPolynomial
open Catalogue.Properties.LinearGroups

/-! ### Evaluations of `S[i]` at `ι` and `-ι` -/

section Gauss

variable {S : Type*} [CommRing S]

/-- The evaluation `a + bi ↦ a + ιb` of `S[i]`, `i² = -1`, at an element `ι` with `ι² = -1`. -/
def evalAt (ι : S) (hι : ι * ι = -1) : QuadraticAlgebra S (-1) 0 →+* S where
  toFun z := z.re + ι * z.im
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    linear_combination (-(z.im * w.im)) * hι
  map_zero' := by simp
  map_add' z w := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring

theorem evalAt_apply (ι : S) (hι : ι * ι = -1) (z : QuadraticAlgebra S (-1) 0) :
    evalAt ι hι z = z.re + ι * z.im := rfl

variable (S) [Algebra ℂ S]

/-- The image `ι` of `i` in a `ℂ`-algebra. -/
noncomputable def iota : S := algebraMap ℂ S Complex.I

theorem iota_mul_iota : iota S * iota S = -1 := by
  rw [iota, ← map_mul, Complex.I_mul_I, map_neg, map_one]

theorem neg_iota_mul_neg_iota : -iota S * -iota S = -1 := by
  rw [neg_mul_neg, iota_mul_iota]

/-- The evaluation of `S[i]` at `ι`. -/
noncomputable def evP : QuadraticAlgebra S (-1) 0 →+* S := evalAt (iota S) (iota_mul_iota S)

/-- The evaluation of `S[i]` at `-ι`. -/
noncomputable def evM : QuadraticAlgebra S (-1) 0 →+* S :=
  evalAt (-iota S) (neg_iota_mul_neg_iota S)

/-- The element `1/2` of a `ℂ`-algebra. -/
noncomputable def half : S := algebraMap ℂ S (1 / 2)

/-- The element `1/(2i) = -i/2` of a `ℂ`-algebra. -/
noncomputable def halfI : S := algebraMap ℂ S (-Complex.I / 2)

theorem half_mul_two : half S * 2 = 1 := by
  rw [half, show (2 : S) = algebraMap ℂ S 2 from (map_ofNat _ 2).symm, ← map_mul]
  norm_num

theorem iota_mul_halfI : iota S * halfI S = half S := by
  rw [iota, halfI, half, ← map_mul]
  congr 1
  rw [mul_div_assoc', mul_neg, Complex.I_mul_I, neg_neg]

variable {S}

/-- Let `S` be a `ℂ`-algebra. Then an element of `S[i]` is determined by its evaluations at `ι`
and `-ι`. -/
theorem gauss_ext {z w : QuadraticAlgebra S (-1) 0} (h1 : evP S z = evP S w)
    (h2 : evM S z = evM S w) : z = w := by
  simp only [evP, evM, evalAt_apply] at h1 h2
  have hre : z.re = w.re := by
    linear_combination half S * (h1 + h2) - (z.re - w.re) * half_mul_two S
  have him : z.im = w.im := by
    linear_combination halfI S * (h1 - h2) - 2 * (z.im - w.im) * iota_mul_halfI S -
      (z.im - w.im) * half_mul_two S
  exact QuadraticAlgebra.ext hre him

end Gauss

/-! ### Real forms over `ℂ`-algebras -/

section Lift

variable {S : Type*} [CommRing S] [Algebra ℂ S] {n : ℕ}

/-- The matrix `A + ιB` of a matrix of degree `n + n` with leading block `A` and lower left block
`B`. -/
noncomputable def phiP (M : Matrix (Fin (n + n)) (Fin (n + n)) S) : Matrix (Fin n) (Fin n) S :=
  (complexPart M).map (evP S)

/-- The matrix `A - ιB` of a matrix of degree `n + n` with leading block `A` and lower left block
`B`. -/
noncomputable def phiM (M : Matrix (Fin (n + n)) (Fin (n + n)) S) : Matrix (Fin n) (Fin n) S :=
  (complexPart M).map (evM S)

theorem map_evP_gaussianConjTranspose (Z : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0)) :
    (gaussianConjTranspose Z).map (evP S) = (Z.map (evM S))ᵀ := by
  ext i j
  simp only [gaussianConjTranspose, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply, evP,
    evM, evalAt_apply]
  ring

theorem map_evM_gaussianConjTranspose (Z : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0)) :
    (gaussianConjTranspose Z).map (evM S) = (Z.map (evP S))ᵀ := by
  ext i j
  simp only [gaussianConjTranspose, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply, evP,
    evM, evalAt_apply]
  ring

/-- Let `S` be a `ℂ`-algebra. Then a matrix over `S[i]` is determined by its evaluations at `ι`
and `-ι`. -/
theorem gauss_matrix_ext {Z W : Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0)}
    (h1 : Z.map (evP S) = W.map (evP S)) (h2 : Z.map (evM S) = W.map (evM S)) : Z = W :=
  Matrix.ext fun i j => gauss_ext (congrFun (congrFun h1 i) j) (congrFun (congrFun h2 i) j)

omit [Algebra ℂ S] in
/-- Let `M` be a matrix of degree `n + n` with `MᵀM = 1` commuting with the complex structure, with
complex part `Z`. Then `Z* Z = 1`. -/
theorem conj_mul_self_of_unitary {M : Matrix (Fin (n + n)) (Fin (n + n)) S} (ho : Mᵀ * M = 1)
    (hc : M * complexStructure n S = complexStructure n S * M) :
    gaussianConjTranspose (complexPart M) * complexPart M = 1 := by
  apply realForm_injective
  rw [map_mul, realForm_gaussianConjTranspose, realForm_complexPart _ hc, ho, map_one]

/-- Let `M` be a matrix of degree `n + n` with `MᵀM = 1` commuting with the complex structure. Then
`(A - ιB)ᵀ (A + ιB) = 1`. -/
theorem phiM_transpose_mul_phiP {M : Matrix (Fin (n + n)) (Fin (n + n)) S} (ho : Mᵀ * M = 1)
    (hc : M * complexStructure n S = complexStructure n S * M) : (phiM M)ᵀ * phiP M = 1 := by
  have := congrArg (fun N => N.map (evP S)) (conj_mul_self_of_unitary ho hc)
  rwa [Matrix.map_mul, map_evP_gaussianConjTranspose, Matrix.map_one _ (map_zero _) (map_one _)]
    at this

/-- The matrix over `S[i]` with evaluations `X` at `ι` and `Y` at `-ι`:
`A := (X + Y)/2`, `B := (X - Y)/(2ι)`. -/
noncomputable def liftZ (X Y : Matrix (Fin n) (Fin n) S) :
    Matrix (Fin n) (Fin n) (QuadraticAlgebra S (-1) 0) :=
  Matrix.of fun i j => ⟨half S * (X i j + Y i j), halfI S * (X i j - Y i j)⟩

theorem map_evP_liftZ (X Y : Matrix (Fin n) (Fin n) S) : (liftZ X Y).map (evP S) = X := by
  ext i j
  simp only [liftZ, Matrix.map_apply, Matrix.of_apply, evP, evalAt_apply]
  linear_combination (X i j - Y i j) * iota_mul_halfI S + X i j * half_mul_two S

theorem map_evM_liftZ (X Y : Matrix (Fin n) (Fin n) S) : (liftZ X Y).map (evM S) = Y := by
  ext i j
  simp only [liftZ, Matrix.map_apply, Matrix.of_apply, evM, evalAt_apply]
  linear_combination -(X i j - Y i j) * iota_mul_halfI S + Y i j * half_mul_two S

/-- Let `X` and `Y` be matrices over a `ℂ`-algebra with `Yᵀ X = 1`. Then the matrix `Z` over `S[i]`
with evaluations `X` at `ι` and `Y` at `-ι` satisfies `Z* Z = 1`. -/
theorem conj_mul_liftZ {X Y : Matrix (Fin n) (Fin n) S} (h : Yᵀ * X = 1) :
    gaussianConjTranspose (liftZ X Y) * liftZ X Y = 1 := by
  apply gauss_matrix_ext
  · rw [Matrix.map_mul, map_evP_gaussianConjTranspose, map_evP_liftZ, map_evM_liftZ, h,
      Matrix.map_one _ (map_zero _) (map_one _)]
  · rw [Matrix.map_mul, map_evM_gaussianConjTranspose, map_evP_liftZ, map_evM_liftZ,
      Matrix.map_one _ (map_zero _) (map_one _)]
    have := congrArg Matrix.transpose h
    rwa [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this

/-- The real form of `liftZ X Y`, invertible with inverse its transpose, when `Yᵀ X = 1`. -/
noncomputable def liftGL {X Y : Matrix (Fin n) (Fin n) S} (h : Yᵀ * X = 1) : GL (Fin (n + n)) S :=
  ⟨realForm (liftZ X Y), realForm (gaussianConjTranspose (liftZ X Y)),
    by rw [← map_mul, mul_eq_one_comm.mp (conj_mul_liftZ h), map_one],
    by rw [← map_mul, conj_mul_liftZ h, map_one]⟩

theorem liftGL_val {X Y : Matrix (Fin n) (Fin n) S} (h : Yᵀ * X = 1) :
    (liftGL h).val = realForm (liftZ X Y) := rfl

theorem liftGL_transpose_mul {X Y : Matrix (Fin n) (Fin n) S} (h : Yᵀ * X = 1) :
    (liftGL h).valᵀ * (liftGL h).val = 1 := by
  rw [liftGL_val, ← realForm_gaussianConjTranspose, ← map_mul, conj_mul_liftZ h, map_one]

theorem map_liftZ {T : Type*} [CommRing T] [Algebra ℂ T] (ψ : S →ₐ[ℂ] T)
    (X Y : Matrix (Fin n) (Fin n) S) :
    (liftZ X Y).map (gaussianMap (ψ : S →+* T)) = liftZ (X.map ψ) (Y.map ψ) := by
  refine Matrix.ext fun i j => QuadraticAlgebra.ext ?_ ?_ <;>
    simp only [Matrix.map_apply, liftZ, Matrix.of_apply, gaussianMap_re, gaussianMap_im,
      RingHom.coe_coe, map_mul, map_add, map_sub, half, halfI, AlgHom.commutes]

/-- Let `ψ : S → T` be a homomorphism of `ℂ`-algebras, let `X` be a matrix over `S` with invertible
determinant, and let `u` be a matrix over `T` of degree `n + n` with `uᵀu = 1` commuting with the
complex structure, such that `ψ(X) = A + ιB` for the blocks `A`, `B` of `u`. Then `ψ` sends the real
form of `liftZ X (X⁻¹)ᵀ` to `u`. -/
theorem map_realForm_liftZ {T : Type*} [CommRing T] [Algebra ℂ T] (ψ : S →ₐ[ℂ] T)
    (X : Matrix (Fin n) (Fin n) S) (hX : IsUnit X.det) (u : Matrix (Fin (n + n)) (Fin (n + n)) T)
    (ho : uᵀ * u = 1) (hc : u * complexStructure n T = complexStructure n T * u)
    (hψ : X.map ψ = phiP u) : (realForm (liftZ X (X⁻¹)ᵀ)).map ψ = u := by
  have hinv : (X⁻¹).map ψ = (phiM u)ᵀ := by
    have h1 : (X⁻¹).map ψ * X.map ψ = 1 := by
      rw [← Matrix.map_mul, Matrix.nonsing_inv_mul X hX, Matrix.map_one _ (map_zero _) (map_one _)]
    rw [← Matrix.inv_eq_left_inv h1, hψ, Matrix.inv_eq_left_inv (phiM_transpose_mul_phiP ho hc)]
  have hY : (X⁻¹)ᵀ.map ψ = phiM u := by
    rw [Matrix.transpose_map, hinv, Matrix.transpose_transpose]
  have hZ : liftZ (phiP u) (phiM u) = complexPart u :=
    gauss_matrix_ext (by rw [map_evP_liftZ]; rfl) (by rw [map_evM_liftZ]; rfl)
  have e := realForm_map (ψ : S →+* T) (liftZ X (X⁻¹)ᵀ)
  rw [RingHom.coe_coe] at e
  rw [e, map_liftZ, hψ, hY, hZ, realForm_complexPart u hc]

end Lift

/-! ### Homomorphisms out of the localization `ℂ[x_ij][det⁻¹]` -/

section GLLift

variable {n : ℕ} {T : Type*} [CommRing T] [Algebra ℂ T]

/-- The entries of an `n × n` matrix in row-major order. -/
def entryVec (M : Matrix (Fin n) (Fin n) T) : Fin (n * n) → T :=
  fun k => M (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

theorem aeval_entryVec_detVariables (M : Matrix (Fin n) (Fin n) T) :
    aeval (entryVec M) (detVariables n ℂ) = M.det := by
  rw [detVariables, AlgHom.map_det]
  congr 1
  ext i j
  simp [entryVec]

/-- The homomorphism `ℂ[x_ij][det⁻¹] → T` sending the generic matrix to a matrix `M` over `T` with
invertible determinant. -/
noncomputable def glLift (M : Matrix (Fin n) (Fin n) T) (hM : IsUnit M.det) :
    GLLocalization n ℂ →ₐ[ℂ] T :=
  IsLocalization.Away.liftAlgHom (detVariables n ℂ) (f := aeval (entryVec M))
    (by rw [aeval_entryVec_detVariables]; exact hM)

theorem glLift_algebraMap (M : Matrix (Fin n) (Fin n) T) (hM : IsUnit M.det)
    (p : MvPolynomial (Fin (n * n)) ℂ) :
    glLift M hM (algebraMap _ (GLLocalization n ℂ) p) = aeval (entryVec M) p := by
  rw [glLift, IsLocalization.Away.liftAlgHom_apply,
    IsLocalization.Away.lift_eq (S := GLLocalization n ℂ) (detVariables n ℂ)]
  rfl

theorem map_glVariableMatrix_glLift (M : Matrix (Fin n) (Fin n) T) (hM : IsUnit M.det) :
    (glVariableMatrix n ℂ).map (glLift M hM) = M := by
  ext i j
  rw [Matrix.map_apply, glVariableMatrix, Matrix.of_apply, glLift_algebraMap, aeval_X]
  simp [entryVec]

theorem glLift_invSelf_mul (M : Matrix (Fin n) (Fin n) T) (hM : IsUnit M.det) :
    glLift M hM (IsLocalization.Away.invSelf (detVariables n ℂ)) * M.det = 1 := by
  have h := congrArg (glLift M hM)
    (IsLocalization.Away.mul_invSelf (S := GLLocalization n ℂ) (detVariables n ℂ))
  rw [map_mul, map_one, glLift_algebraMap, aeval_entryVec_detVariables, mul_comm] at h
  exact h

end GLLift

/-! ### `U(n)` -/

section Unitary

variable (n : ℕ)

/-- The base change `U(n)_ℂ` of the unitary group to `ℂ`. -/
noncomputable abbrev unitaryC : MatrixAlgGroup.{0, 0} ℂ (n + n) := (unitary.{0} n).baseChange ℂ

theorem universalMatrix_unitaryC :
    (universalMatrix (unitaryC n))ᵀ * universalMatrix (unitaryC n) = 1 ∧
      universalMatrix (unitaryC n) * complexStructure n (unitaryC n).coordinateRing =
        complexStructure n (unitaryC n).coordinateRing * universalMatrix (unitaryC n) := by
  have h := (mem_points_baseChange (unitary.{0} n) ℂ
    ((universalPoint (unitaryC n) : GL (Fin (n + n)) (unitaryC n).coordinateRing))).mp
    (universalPoint (unitaryC n)).property
  exact (mem_points_unitary _ _).mp h

theorem isUnit_det_glVariableMatrix : IsUnit (glVariableMatrix n ℂ).det := by
  rw [det_glVariableMatrix]
  exact IsLocalization.Away.algebraMap_isUnit _

theorem isUnit_det_phiP {S : Type*} [CommRing S] [Algebra ℂ S]
    {M : Matrix (Fin (n + n)) (Fin (n + n)) S} (ho : Mᵀ * M = 1)
    (hc : M * complexStructure n S = complexStructure n S * M) : IsUnit (phiP M).det := by
  have := congrArg Matrix.det (phiM_transpose_mul_phiP ho hc)
  rw [Matrix.det_mul, Matrix.det_one, mul_comm] at this
  exact IsUnit.of_mul_eq_one _ this

/-- The coordinate ring of the base change `U(n)_ℂ` is an integral domain: the generic point
`liftZ X (X⁻¹)ᵀ` over `ℂ[x_ij][det⁻¹]` has the retraction `x_ij ↦ (A + ιB)_ij`. -/
theorem isDomain_coordinateRing_unitaryC : IsDomain (unitaryC n).coordinateRing := by
  set X := glVariableMatrix n ℂ
  have hX := isUnit_det_glVariableMatrix n
  have hXY : ((X⁻¹)ᵀ)ᵀ * X = 1 := by
    rw [Matrix.transpose_transpose]
    exact Matrix.nonsing_inv_mul X hX
  obtain ⟨ho, hc⟩ := universalMatrix_unitaryC n
  let g : (unitaryC n).points (GLLocalization n ℂ) :=
    ⟨liftGL hXY, (mem_points_baseChange (unitary.{0} n) ℂ _).mpr
      ((mem_points_unitary _ _).mpr ⟨liftGL_transpose_mul hXY, realForm_mul_complexStructure _⟩)⟩
  refine isDomain_of_retraction (unitaryC n) g
    (glLift (phiP (universalMatrix (unitaryC n))) (isUnit_det_phiP n ho hc)) ?_
  simp only [RingHom.mapMatrix_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact map_realForm_liftZ _ X hX _ ho hc (map_glVariableMatrix_glLift _ _)

/-- The unitary group `U(n)` is connected: its coordinate ring embeds into that of `U(n)_ℂ`, an
integral domain. -/
theorem isConnectedAlgGroup_unitary : IsConnectedAlgGroup (unitary.{0} n) := by
  have := isDomain_coordinateRing_unitaryC n
  exact BaseChangeDescent.isConnectedAlgGroup_of_isDomain_baseChange (unitary.{0} n) (K := ℂ)
    Complex.reLm (by simp)

end Unitary

/-! ### `SU(n)` -/

section SpecialUnitary

variable (n : ℕ)

/-- The base change `SU(n)_ℂ` of the special unitary group to `ℂ`. -/
noncomputable abbrev specialUnitaryC : MatrixAlgGroup.{0, 0} ℂ (n + n) :=
  (specialUnitary.{0} n).baseChange ℂ

theorem universalMatrix_specialUnitaryC :
    ((universalMatrix (specialUnitaryC n))ᵀ * universalMatrix (specialUnitaryC n) = 1 ∧
      universalMatrix (specialUnitaryC n) * complexStructure n (specialUnitaryC n).coordinateRing =
        complexStructure n (specialUnitaryC n).coordinateRing *
          universalMatrix (specialUnitaryC n)) ∧
      (complexPart (universalMatrix (specialUnitaryC n))).det = 1 := by
  have h := (mem_points_baseChange (specialUnitary.{0} n) ℂ
    ((universalPoint (specialUnitaryC n) :
      GL (Fin (n + n)) (specialUnitaryC n).coordinateRing))).mp
    (universalPoint (specialUnitaryC n)).property
  obtain ⟨hU, hd⟩ := (mem_points_specialUnitary _ _).mp h
  exact ⟨(mem_points_unitary _ _).mp hU, hd⟩

/-- The determinant of `A + ιB` is the evaluation at `ι` of the complex determinant. -/
theorem det_phiP {S : Type*} [CommRing S] [Algebra ℂ S] (M : Matrix (Fin (n + n)) (Fin (n + n)) S) :
    (phiP M).det = evP S (complexPart M).det := by
  rw [RingHom.map_det, RingHom.mapMatrix_apply]
  rfl

/-- The generic matrix `X diag(det X⁻¹, 1, …, 1)` of determinant `1` over `ℂ[x_ij][det⁻¹]`. -/
noncomputable def slMatrix : Matrix (Fin n) (Fin n) (GLLocalization n ℂ) :=
  glVariableMatrix n ℂ * slDiagonal n ℂ

theorem det_slMatrix (hn : 0 < n) : (slMatrix n).det = 1 := by
  rw [slMatrix, Matrix.det_mul, det_glVariableMatrix, det_slDiagonal n ℂ hn,
    IsLocalization.Away.mul_invSelf]

/-- The coordinate ring of the base change `SU(n)_ℂ`, `n ≥ 1`, is an integral domain: the generic
point `liftZ X' (X'⁻¹)ᵀ` for the generic matrix `X'` of determinant `1` has the retraction
`x_ij ↦ (A + ιB)_ij`. -/
theorem isDomain_coordinateRing_specialUnitaryC (hn : 0 < n) :
    IsDomain (specialUnitaryC n).coordinateRing := by
  set X := slMatrix n
  have hdX : X.det = 1 := det_slMatrix n hn
  have hX : IsUnit X.det := by rw [hdX]; exact isUnit_one
  have hXY : ((X⁻¹)ᵀ)ᵀ * X = 1 := by
    rw [Matrix.transpose_transpose]
    exact Matrix.nonsing_inv_mul X hX
  obtain ⟨⟨ho, hc⟩, hdu⟩ := universalMatrix_specialUnitaryC n
  have hdet : (complexPart (liftGL hXY).val).det = 1 := by
    rw [liftGL_val, complexPart_realForm]
    refine gauss_ext ?_ ?_
    · rw [RingHom.map_det, RingHom.mapMatrix_apply, map_evP_liftZ, hdX, map_one]
    · rw [RingHom.map_det, RingHom.mapMatrix_apply, map_evM_liftZ, map_one, Matrix.det_transpose]
      have := Matrix.det_nonsing_inv_mul_det X hX
      rwa [hdX, mul_one] at this
  let g : (specialUnitaryC n).points (GLLocalization n ℂ) :=
    ⟨liftGL hXY, (mem_points_baseChange (specialUnitary.{0} n) ℂ _).mpr
      ((mem_points_specialUnitary _ _).mpr ⟨(mem_points_unitary _ _).mpr
        ⟨liftGL_transpose_mul hXY, realForm_mul_complexStructure _⟩, hdet⟩)⟩
  have hdP : (phiP (universalMatrix (specialUnitaryC n))).det = 1 := by
    rw [det_phiP, hdu, map_one]
  have hP : IsUnit (phiP (universalMatrix (specialUnitaryC n))).det := by
    rw [hdP]; exact isUnit_one
  set ψ := glLift (phiP (universalMatrix (specialUnitaryC n))) hP
  have hinv : ψ (IsLocalization.Away.invSelf (detVariables n ℂ)) = 1 := by
    have := glLift_invSelf_mul _ hP
    rwa [hdP, mul_one] at this
  have hψ : X.map ψ = phiP (universalMatrix (specialUnitaryC n)) := by
    rw [show X = glVariableMatrix n ℂ * slDiagonal n ℂ from rfl, Matrix.map_mul,
      map_glVariableMatrix_glLift]
    have hD : (slDiagonal n ℂ).map ψ = 1 := by
      rw [slDiagonal, Matrix.diagonal_map (map_zero _), ← Matrix.diagonal_one]
      congr 1
      funext i
      split_ifs
      · exact hinv
      · exact map_one _
    rw [hD, Matrix.mul_one]
  refine isDomain_of_retraction (specialUnitaryC n) g ψ ?_
  simp only [RingHom.mapMatrix_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact map_realForm_liftZ _ X hX _ ho hc hψ

/-- The special unitary group `SU(n)`, `n ≥ 1`, is connected: its coordinate ring embeds into that
of `SU(n)_ℂ`, an integral domain. -/
theorem isConnectedAlgGroup_specialUnitary (hn : 1 ≤ n) :
    IsConnectedAlgGroup (specialUnitary.{0} n) := by
  have := isDomain_coordinateRing_specialUnitaryC n hn
  exact BaseChangeDescent.isConnectedAlgGroup_of_isDomain_baseChange (specialUnitary.{0} n)
    (K := ℂ) Complex.reLm (by simp)

end SpecialUnitary

/-! ### The records -/

/-- Let `n` be a natural number. Then the unitary group `U(n)` is connected as an algebraic group
over `ℝ`. -/
theorem isConnectedAlgGroup_unitaryGroups (n : ℕ) :
    IsConnectedAlgGroup (Catalogue.UnitaryGroups.{0} n) :=
  isConnectedAlgGroup_unitary n

/-- Let `n ≥ 1`. Then the special unitary group `SU(n)` is connected as an algebraic group over
`ℝ`. -/
theorem isConnectedAlgGroup_specialUnitaryGroups {n : ℕ} (hn : 1 ≤ n) :
    IsConnectedAlgGroup (Catalogue.SpecialUnitaryGroups.{0} n) :=
  isConnectedAlgGroup_specialUnitary n hn

/-- The special unitary group `SU(2)` is connected as an algebraic group over `ℝ`. -/
theorem isConnectedAlgGroup_specialUnitaryGroupSu2 :
    IsConnectedAlgGroup Catalogue.SpecialUnitaryGroupSu2.{0} :=
  isConnectedAlgGroup_specialUnitary 2 (by norm_num)

/-- The special unitary group `SU(3)` is connected as an algebraic group over `ℝ`. -/
theorem isConnectedAlgGroup_specialUnitaryGroupSu3 :
    IsConnectedAlgGroup Catalogue.SpecialUnitaryGroupSu3.{0} :=
  isConnectedAlgGroup_specialUnitary 3 (by norm_num)

end Catalogue.Properties.UnitaryGroupsConnected
