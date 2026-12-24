import Catalogue.Properties.Families.TriangularAndHeisenbergGroups
import Catalogue.AffineGroups
import Catalogue.SpecialEuclideanGroups
import Catalogue.RigidMotionGroup
import Catalogue.SimilarityGroups
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.RingTheory.MvPolynomial.Basic

/-! Lemmas shared by the property proofs of the affine groups `AGL_n`, the special Euclidean
groups `SE(n)` and `SE(3)`, and the similarity groups `Sim(n)`, all affine extensions
`G.affine` of a matrix group `G`, whose points are the matrices `[[A, v], [0, 1]]` with `A` a
point of `G`.

* `affineGL h v`: the invertible matrix `[[h, v], [0, 1]]`, a point of `G.affine` when `h` is a
  point of `G` (`affineGL_mem`).
* `affineGL_mul_ne`: the points `(h, 0)` and `(1, w)` do not commute when `hw ≠ w`.
* `quarterTurn i j`: the rotation by a quarter turn in the plane of the coordinates `i` and `j`,
  an orthogonal matrix of determinant `1` with integer entries.
* `not_isCompactAlgGroup_affine`: over `ℝ`, the affine extension of a matrix group of degree
  `n ≥ 1` is not compact, since it contains all translations.
* `affine_generalLinear_isConnectedAlgGroup`: over an integral domain, `AGL_n` is connected. -/

namespace Catalogue.Properties

open OpenTanuki.AlgebraicGroups Matrix MvPolynomial

universe u v

/-! ### Affine points -/

section AffinePoints

variable {S : Type*} [CommRing S] {n : ℕ}

/-- The invertible matrix `[[h, v], [0, 1]]` of degree `n + 1`, with inverse
`[[h⁻¹, -h⁻¹ v], [0, 1]]`. -/
noncomputable def affineGL (h : GL (Fin n) S) (v : Fin n → S) : GL (Fin (n + 1)) S where
  val := MatrixAlgGroup.affineMatrix h.val v
  inv := MatrixAlgGroup.affineMatrix (h⁻¹).val (-((h⁻¹).val *ᵥ v))
  val_inv := by
    rw [MatrixAlgGroup.affineMatrix_mul, Matrix.mulVec_neg, Matrix.mulVec_mulVec, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.one_mulVec, neg_add_cancel,
      MatrixAlgGroup.affineMatrix_one]
  inv_val := by
    rw [MatrixAlgGroup.affineMatrix_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one,
      add_neg_cancel, MatrixAlgGroup.affineMatrix_one]

@[simp] theorem affineGL_val (h : GL (Fin n) S) (v : Fin n → S) :
    ((affineGL h v : GL (Fin (n + 1)) S) : Matrix (Fin (n + 1)) (Fin (n + 1)) S) =
      MatrixAlgGroup.affineMatrix h.val v := rfl

/-- Let `G` be an affine matrix group over `R`, let `h` be a point of `G` over `S`, and let
`v ∈ Sⁿ`. Then `[[h, v], [0, 1]]` is a point of the affine extension of `G`. -/
theorem affineGL_mem {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    (G : MatrixAlgGroup.{u, v} R n) {h : GL (Fin n) S} (hh : h ∈ G.points S) (v : Fin n → S) :
    affineGL h v ∈ G.affine.points S := by
  rw [MatrixAlgGroup.points_affine]
  exact ⟨h, hh, v, rfl⟩

/-- Let `h` be an invertible matrix and `w` a vector with `hw ≠ w`. Then the points `(h, 0)` and
`(1, w)` of the affine group do not commute, since their products have the translation parts
`hw` and `w`. -/
theorem affineGL_mul_ne {h : GL (Fin n) S} {w : Fin n → S} (hw : h.val *ᵥ w ≠ w) :
    affineGL h 0 * affineGL 1 w ≠ affineGL 1 w * affineGL h 0 := by
  intro he
  have e := congrArg Units.val he
  simp only [Units.val_mul, affineGL_val, MatrixAlgGroup.affineMatrix_mul, Units.val_one,
    Matrix.one_mul, Matrix.mul_one, Matrix.mulVec_zero, zero_add, add_zero] at e
  refine hw (funext fun i => ?_)
  have := congrFun (congrFun e i.castSucc) (Fin.last n)
  simpa only [MatrixAlgGroup.affineMatrix_castSucc_last] using this

end AffinePoints

/-! ### The quarter turn -/

section QuarterTurn

variable {S : Type*} [CommRing S] {n : ℕ}

/-- The quarter turn in the plane of the coordinates `i ≠ j`, with `e_i ↦ e_j`, `e_j ↦ -e_i`, and
the other basis vectors fixed: the permutation matrix of the transposition of `i` and `j` times
the diagonal matrix with `-1` at `j`. -/
def quarterTurn (i j : Fin n) : Matrix (Fin n) (Fin n) S :=
  (Equiv.swap i j).permMatrix S * Matrix.diagonal fun k => if k = j then -1 else 1

theorem transpose_quarterTurn_mul (i j : Fin n) :
    (quarterTurn i j : Matrix (Fin n) (Fin n) S)ᵀ * quarterTurn i j = 1 := by
  rw [quarterTurn, Matrix.transpose_mul, Matrix.diagonal_transpose, Matrix.transpose_permMatrix,
    Matrix.mul_assoc, ← Matrix.mul_assoc ((Equiv.swap i j)⁻¹.permMatrix S),
    ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one, Matrix.one_mul,
    Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  congr 1
  funext k
  split_ifs <;> simp

theorem det_quarterTurn {i j : Fin n} (hij : i ≠ j) :
    (quarterTurn i j : Matrix (Fin n) (Fin n) S).det = 1 := by
  rw [quarterTurn, Matrix.det_mul, Matrix.det_permutation, Equiv.Perm.sign_swap hij,
    Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ j]
  simp

theorem quarterTurn_mulVec_single [Nontrivial S] {i j : Fin n} (hij : i ≠ j) :
    (quarterTurn i j : Matrix (Fin n) (Fin n) S) *ᵥ Pi.single i 1 ≠ Pi.single i 1 := by
  intro h
  have := congrFun h j
  rw [quarterTurn, ← Matrix.mulVec_mulVec, Matrix.permMatrix_mulVec, Function.comp_apply,
    Matrix.mulVec_diagonal] at this
  simp [Equiv.swap_apply_right, hij, Ne.symm hij] at this

/-- The quarter turn in the plane of the coordinates `i ≠ j` as an invertible matrix. -/
noncomputable def quarterTurnGL {i j : Fin n} (hij : i ≠ j) : GL (Fin n) S :=
  Matrix.nonsingInvUnit (quarterTurn i j) (by rw [det_quarterTurn hij]; exact isUnit_one)

@[simp] theorem quarterTurnGL_val {i j : Fin n} (hij : i ≠ j) :
    ((quarterTurnGL hij : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) = quarterTurn i j := rfl

/-- The quarter turn is a point of the special orthogonal group `SO_n`. -/
theorem quarterTurnGL_mem {R : Type u} [CommRing R] {S : Type v} [CommRing S] [Algebra R S]
    {i j : Fin n} (hij : i ≠ j) :
    quarterTurnGL hij ∈
      (MatrixAlgGroup.specialFormIsometry.{u, v} (1 : Matrix (Fin n) (Fin n) R)).points S :=
  (MatrixAlgGroup.mem_points_specialFormIsometry_one S).mpr
    (Matrix.mem_specialOrthogonalGroup_iff.mpr
      ⟨(Matrix.mem_orthogonalGroup_iff' (Fin n) S).mpr (transpose_quarterTurn_mul i j),
        det_quarterTurn hij⟩)

/-- The quarter turn is a point of the conformal orthogonal group `CO_n`. -/
theorem quarterTurnGL_mem_conformal {R : Type u} [CommRing R] {S : Type v} [CommRing S]
    [Algebra R S] {i j : Fin n} (hij : i ≠ j) :
    quarterTurnGL hij ∈ (MatrixAlgGroup.conformalOrthogonal.{u, v} n (R := R)).points S := by
  rw [MatrixAlgGroup.points_conformalOrthogonal]
  exact ⟨1, by rw [quarterTurnGL_val, transpose_quarterTurn_mul, one_smul]⟩

/-- Let `n ≥ 2` and let `G` be an affine matrix group of degree `n` over `R` whose points over `S`
contain the quarter turn of the first two coordinates, over a nonzero ring `S`. Then the affine
extension of `G` is not abelian. -/
theorem not_isAbelianAlgGroup_affine_of_quarterTurn {R : Type u} [CommRing R] {S : Type v}
    [CommRing S] [Algebra R S] [Nontrivial S] (hn : 2 ≤ n) (G : MatrixAlgGroup.{u, v} R n)
    (h : GL (Fin n) S)
    (hval : h.val = quarterTurn (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩) (hh : h ∈ G.points S) :
    ¬ IsAbelianAlgGroup G.affine :=
  not_isAbelianAlgGroup_of_mem (affineGL_mem G hh 0)
    (affineGL_mem G (G.points S).one_mem (Pi.single ⟨0, by omega⟩ 1))
    (affineGL_mul_ne (by rw [hval]; exact quarterTurn_mulVec_single (by simp [Fin.ext_iff])))

end QuarterTurn

/-! ### Translations are unbounded -/

/-- Let `n ≥ 1` and let `G` be an affine matrix group of degree `n` over `ℝ`. Then its affine
extension is not compact, since its real points contain the translations by `t e_1` for every
real `t`. -/
theorem not_isCompactAlgGroup_affine {n : ℕ} (hn : 1 ≤ n) (G : MatrixAlgGroup.{0, 0} ℝ n) :
    ¬ IsCompactAlgGroup G.affine := by
  refine not_isCompactAlgGroup_of_unbounded (Fin.castSucc ⟨0, by omega⟩) (Fin.last n) fun C => ?_
  refine ⟨_, ⟨affineGL 1 (Pi.single ⟨0, by omega⟩ (C + 1)), affineGL_mem G (G.points ℝ).one_mem _,
    rfl⟩, ?_⟩
  rw [affineGL_val, MatrixAlgGroup.affineMatrix_castSucc_last]
  simp

/-! ### The affine group is connected -/

section ConnectedAffine

variable {R : Type u} [CommRing R] [IsDomain R] {n : ℕ}

theorem affineMatrix_map {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B)
    (M : Matrix (Fin n) (Fin n) A) (v : Fin n → A) :
    f.mapMatrix (MatrixAlgGroup.affineMatrix M v) = MatrixAlgGroup.affineMatrix (f.mapMatrix M) (f ∘ v) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

/-- Let `R` be an integral domain and `n ≥ 1`. Then the affine group `AGL_n` over `R` is
connected: its coordinate ring embeds into the localization of a polynomial ring at the
determinant of the linear part. -/
theorem affine_generalLinear_isConnectedAlgGroup :
    IsConnectedAlgGroup (MatrixAlgGroup.generalLinear.{u, u} R n).affine := by
  set G := (MatrixAlgGroup.generalLinear.{u, u} R n).affine
  let P := MvPolynomial (Fin ((n + 1) * (n + 1) + 1)) R
  let e : Fin n × Fin n → Fin ((n + 1) * (n + 1) + 1) := fun p =>
    (finProdFinEquiv (p.1.castSucc, p.2.castSucc)).castSucc
  have he : Function.Injective e := by
    intro p q hpq
    have := Fin.castSucc_injective _ hpq
    have := finProdFinEquiv.injective this
    simp only [Prod.mk.injEq] at this
    exact Prod.ext (Fin.castSucc_injective _ this.1) (Fin.castSucc_injective _ this.2)
  let B : Matrix (Fin n) (Fin n) P := Matrix.of fun i j => X (e (i, j))
  let w : Fin n → P := fun i => X (finProdFinEquiv (i.castSucc, Fin.last n)).castSucc
  let x : P := B.det
  have hB : B = (rename e : MvPolynomial (Fin n × Fin n) R →ₐ[R] P).mapMatrix
      (Matrix.mvPolynomialX (Fin n) (Fin n) R) := by
    ext i j
    simp [B, Matrix.mvPolynomialX]
  have hx : x ≠ 0 := by
    intro h0
    have h1 : rename e (Matrix.mvPolynomialX (Fin n) (Fin n) R).det = 0 := by
      rw [AlgHom.map_det, ← hB]
      exact h0
    exact Matrix.det_mvPolynomialX_ne_zero (Fin n) R
      ((map_eq_zero_iff _ (rename_injective e he)).mp h1)
  let A := Localization.Away x
  have : IsDomain A := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors hx)
  have hdetB : IsUnit ((algebraMap P A).mapMatrix B).det := by
    rw [← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit x
  let h : GL (Fin n) A := Matrix.nonsingInvUnit ((algebraMap P A).mapMatrix B) hdetB
  let g : GL (Fin (n + 1)) A := affineGL h (algebraMap P A ∘ w)
  have hg : g ∈ G.points A := affineGL_mem _ (by
    rw [MatrixAlgGroup.points_generalLinear]; exact Subgroup.mem_top h) _
  have hU : ((universalPoint G : G.points G.coordinateRing) : GL (Fin (n + 1)) G.coordinateRing) ∈
      MatrixAlgGroup.affineSubgroup
        ((MatrixAlgGroup.generalLinear.{u, u} R n).points G.coordinateRing) := by
    rw [← MatrixAlgGroup.points_affine]
    exact (universalPoint G).property
  obtain ⟨h', -, v', hv'⟩ := hU
  simp only [universalPoint_val] at hv'
  have hunit : IsUnit (aeval (algGroupCoord G) x) := by
    have hblock : (aeval (algGroupCoord G) : P →ₐ[R] G.coordinateRing).mapMatrix B = h'.val := by
      ext i j
      have := congrFun (congrFun hv' i.castSucc) j.castSucc
      simp only [MatrixAlgGroup.affineMatrix_castSucc_castSucc] at this
      rw [← this]
      simp [B, e, universalMatrix]
    rw [show x = B.det from rfl, AlgHom.map_det, hblock, ← GeneralLinearGroup.val_det_apply]
    exact Units.isUnit _
  refine isConnectedAlgGroup_of_retraction G ⟨g, hg⟩
    (IsLocalization.Away.liftAlgHom x hunit) ?_
  rw [show ((⟨g, hg⟩ : G.points A) : GL (Fin (n + 1)) A).val =
      MatrixAlgGroup.affineMatrix ((algebraMap P A).mapMatrix B) (algebraMap P A ∘ w) from rfl,
    AlgHom.toRingHom_eq_coe, affineMatrix_map, hv']
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases
  · simp
  · simp
  · rename_i i
    have := congrFun (congrFun hv' i.castSucc) (Fin.last n)
    simp only [MatrixAlgGroup.affineMatrix_castSucc_last] at this ⊢
    rw [← this]
    simp [w, universalMatrix, IsLocalization.Away.lift_eq]
    exact aeval_X _ _
  · rename_i i j
    have := congrFun (congrFun hv' i.castSucc) j.castSucc
    simp only [MatrixAlgGroup.affineMatrix_castSucc_castSucc] at this ⊢
    rw [← this]
    simp [B, e, universalMatrix, IsLocalization.Away.lift_eq]
    exact aeval_X _ _

end ConnectedAffine

end Catalogue.Properties
