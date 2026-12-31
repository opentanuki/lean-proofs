import Catalogue.ProjectiveLinearGroups
import Catalogue.Properties.Families.LinearGroups

/-! The projective linear group `PGL_n` over a field is connected (record O000852).

For a point `g` of `PGL_n` over `S`, acting on `M_n(S)` by the automorphism `σ`, let `T_k` be the
matrix with columns `σ(E_{j j₀}) e_k`, `j = 1, …, n`. Then `σ(X) T_k = T_k X`
(`matrixAction_mul_tmat`), so `g` is conjugation by `T_k` wherever `T_k` is invertible
(`eq_toProjectiveLinear`). Over a field some `T_k` is invertible (`exists_det_tmat_ne_zero`, from
the Skolem–Noether theorem), so the determinants `det T_k` of the universal point generate the unit
ideal of the coordinate ring (`span_det_tmat_eq_top`). On each chart `det T_k ≠ 0` the
localization map factors through the comorphism `F[PGL_n] → F[GL_n]` of conjugation
(`exists_comp_conjComorphism`), which is therefore injective (`conjComorphism_injective`); since
`F[GL_n]` is an integral domain, so is `F[PGL_n]`, and `PGL_n` is connected. -/

namespace Catalogue.Properties.ProjectiveLinearConnected

open OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup Matrix MvPolynomial

universe u

/-! ### Evaluation at points -/

section Points

variable {R : Type u} [CommRing R] {n : ℕ} (G : MatrixAlgGroup.{u, u} R n)

/-- Let `g` be a point of `G` over `S` and `f : S → T` a homomorphism of `R`-algebras. Then `f`
composed with the evaluation at `g` is the evaluation at the image of `g`. -/
theorem comp_evalPoint {S T : Type u} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
    (f : S →ₐ[R] T) (g : G.points S) :
    f.comp (G.evalPoint g) = G.evalPoint (G.pointMap f g) := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro k
  change f (G.evalPoint g (algGroupCoord G k)) = G.evalPoint (G.pointMap f g) (algGroupCoord G k)
  rw [evalPoint_algGroupCoord, evalPoint_algGroupCoord]
  change _ = coordinates (GeneralLinearGroup.map f.toRingHom g.val) k
  rw [coordinates_map]
  rfl

/-- The evaluation at the universal point is the identity of the coordinate ring. -/
theorem evalPoint_universalPoint : G.evalPoint (universalPoint G) = AlgHom.id R _ := by
  apply Ideal.Quotient.algHom_ext
  apply MvPolynomial.algHom_ext
  intro k
  change G.evalPoint _ (algGroupCoord G k) = algGroupCoord G k
  rw [evalPoint_algGroupCoord]
  exact congrFun (coordinates_universalGL G) k

/-- Let `f` be a homomorphism of `R`-algebras from the coordinate ring of `G`. Then the evaluation
at the image of the universal point under `f` is `f`. -/
theorem evalPoint_pointMap_universalPoint {S : Type u} [CommRing S] [Algebra R S]
    (f : G.coordinateRing →ₐ[R] S) : G.evalPoint (G.pointMap f (universalPoint G)) = f := by
  rw [← comp_evalPoint, evalPoint_universalPoint, AlgHom.comp_id]

end Points

/-! ### The matrices `T_k` -/

section Intertwining

variable {n : ℕ} {S : Type u} [CommRing S]

/-- For a matrix `M` of degree `n²`, acting on `M_n` as `σ`, the matrix `T_k` whose column `j` is
`σ(E_{j j₀}) e_k`. -/
def tmat (M : Matrix (Fin (n * n)) (Fin (n * n)) S) (j₀ k : Fin n) : Matrix (Fin n) (Fin n) S :=
  Matrix.of fun i j => M (finProdFinEquiv (i, k)) (finProdFinEquiv (j, j₀))

theorem tmat_map {T : Type u} [CommRing T] (f : S →+* T) (M : Matrix (Fin (n * n)) (Fin (n * n)) S)
    (j₀ k : Fin n) : tmat (f.mapMatrix M) j₀ k = f.mapMatrix (tmat M j₀ k) := rfl

theorem mul_single_eq_sum (X : Matrix (Fin n) (Fin n) S) (j j₀ : Fin n) :
    X * Matrix.single j j₀ 1 = ∑ m, X m j • Matrix.single m j₀ 1 := by
  ext a b
  simp only [Matrix.mul_apply, Matrix.single_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  by_cases hb : j₀ = b
  · simp [hb]
  · simp [hb]

/-- Let `M` be a matrix of degree `n²` whose action `σ` on `M_n(S)` preserves products. Then
`σ(X) T_k = T_k X` for every `X`. -/
theorem matrixAction_mul_tmat (M : Matrix (Fin (n * n)) (Fin (n * n)) S) (hM : PreservesProducts M)
    (j₀ k : Fin n) (X : Matrix (Fin n) (Fin n) S) :
    matrixAction n S M X * tmat M j₀ k = tmat M j₀ k * X := by
  ext i j
  have hL : (matrixAction n S M X * tmat M j₀ k) i j =
      matrixAction n S M (X * Matrix.single j j₀ 1) i k := by
    rw [hM.2, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [tmat, Matrix.of_apply, matrixAction_single]
  have hR : (tmat M j₀ k * X) i j = matrixAction n S M (X * Matrix.single j j₀ 1) i k := by
    rw [mul_single_eq_sum, map_sum, Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [map_smul, Matrix.smul_apply, matrixAction_single, tmat, Matrix.of_apply,
      smul_eq_mul, mul_comm]
  rw [hL, hR]

end Intertwining

/-! ### Charts of `PGL_n` -/

section Charts

variable (F : Type u) [Field F] (n : ℕ)

/-- Let `g` be a point of `PGL_n` over a commutative `F`-algebra `S`, and let `t ∈ GL_n(S)` have
the matrix `T_k` of `g`. Then `g` is conjugation by `t`. -/
theorem eq_toProjectiveLinear {S : Type u} [CommRing S] [Algebra F S]
    (g : (projectiveLinear.{u, u} F n).points S) (t : GL (Fin n) S) (j₀ k : Fin n)
    (ht : (t : Matrix (Fin n) (Fin n) S) = tmat (g : GL (Fin (n * n)) S).val j₀ k) :
    g = toProjectiveLinear F n S t := by
  have hP := (mem_points_projectiveLinear F n S g.val).mp g.property
  apply Subtype.ext
  apply Units.ext
  apply (matrixAction n S).injective
  refine LinearMap.ext fun X => ?_
  change matrixAction n S g.val.val X =
    matrixAction n S (algEquivToGL n S (conjAlgEquiv n S t)).val X
  rw [matrixAction_algEquivToGL, AlgEquiv.toLinearMap_apply, conjAlgEquiv_apply]
  have h := matrixAction_mul_tmat _ hP j₀ k X
  rw [← ht] at h
  calc matrixAction n S g.val.val X
      = matrixAction n S g.val.val X * t.val * (t⁻¹).val := by
        rw [Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
    _ = t.val * X * (t⁻¹).val := by rw [h]

/-- Over a field `L`, some matrix `T_k` of a point of `PGL_n` is invertible: the point is
conjugation by some `a ∈ GL_n(L)` (Skolem–Noether), and `T_k = (a⁻¹)_{j₀ k} a`. -/
theorem exists_det_tmat_ne_zero {L : Type u} [Field L] [Algebra F L]
    (g : (projectiveLinear.{u, u} F n).points L) (j₀ : Fin n) :
    ∃ k, (tmat (g : GL (Fin (n * n)) L).val j₀ k).det ≠ 0 := by
  obtain ⟨a, rfl⟩ := toProjectiveLinear_surjective F n L g
  have ht : ∀ k, tmat (toProjectiveLinear F n L a : GL (Fin (n * n)) L).val j₀ k =
      ((a⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) j₀ k • (a : Matrix (Fin n) (Fin n) L) := by
    intro k
    ext i j
    rw [tmat, Matrix.of_apply, toProjectiveLinear_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
  obtain ⟨k, hk⟩ : ∃ k, ((a⁻¹ : GL (Fin n) L) : Matrix (Fin n) (Fin n) L) j₀ k ≠ 0 := by
    by_contra h
    have h1 := congrFun (congrFun a.inv_mul j₀) j₀
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    simp only [not_exists, not_not] at h
    simp [h] at h1
  refine ⟨k, ?_⟩
  rw [ht, Matrix.det_smul, Fintype.card_fin]
  refine mul_ne_zero (pow_ne_zero _ hk) ?_
  rw [← GeneralLinearGroup.val_det_apply]
  exact Units.ne_zero _

variable {F n}

/-- The determinants `det T_k` of the universal point of `PGL_n` generate the unit ideal of its
coordinate ring. -/
theorem span_det_tmat_eq_top (j₀ : Fin n) :
    Ideal.span (Set.range fun k => (tmat (universalMatrix (projectiveLinear.{u, u} F n)) j₀ k).det) = ⊤ := by
  by_contra hne
  obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
  let _ : Field ((projectiveLinear.{u, u} F n).coordinateRing ⧸ m) := Ideal.Quotient.field m
  obtain ⟨k, hk⟩ := exists_det_tmat_ne_zero F n
    ((projectiveLinear.{u, u} F n).pointMap (Ideal.Quotient.mkₐ F m) (universalPoint (projectiveLinear.{u, u} F n))) j₀
  apply hk
  change (tmat ((Ideal.Quotient.mkₐ F m).toRingHom.mapMatrix (universalMatrix (projectiveLinear.{u, u} F n))) j₀ k).det = 0
  rw [tmat_map, ← RingHom.map_det]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span ⟨k, rfl⟩))

end Charts

/-! ### The comorphism of `GL_n → PGL_n` -/

section Connected

variable {F : Type u} [Field F] {n : ℕ}

/-- Conjugation commutes with extension of coefficients. -/
theorem pointMap_toProjectiveLinear {S T : Type u} [CommRing S] [CommRing T] [Algebra F S]
    [Algebra F T] (f : S →ₐ[F] T) (g : GL (Fin n) S) :
    (projectiveLinear.{u, u} F n).pointMap f (toProjectiveLinear F n S g) =
      toProjectiveLinear F n T (GeneralLinearGroup.map f.toRingHom g) := by
  apply Subtype.ext
  apply Units.ext
  ext p q
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective q
  change f (((toProjectiveLinear F n S g : GL (Fin (n * n)) S) : Matrix _ _ S)
    (finProdFinEquiv (i, j)) (finProdFinEquiv (a, b))) = _
  rw [toProjectiveLinear_apply, toProjectiveLinear_apply, ← map_inv, map_mul]
  rfl

/-- The comorphism `F[PGL_n] → F[GL_n]` of the conjugation morphism `GL_n → PGL_n`: the evaluation at
the image of the universal point of `GL_n`. -/
noncomputable def conjComorphism :
    (projectiveLinear.{u, u} F n).coordinateRing →ₐ[F]
      (MatrixAlgGroup.generalLinear.{u, u} F n).coordinateRing :=
  (projectiveLinear.{u, u} F n).evalPoint
    (toProjectiveLinear F n _ (universalPoint (MatrixAlgGroup.generalLinear.{u, u} F n)).val)

/-- The determinant `det T_k` of the universal point of `PGL_n`. -/
noncomputable def chartDet (j₀ k : Fin n) : (projectiveLinear.{u, u} F n).coordinateRing :=
  (tmat (universalMatrix (projectiveLinear.{u, u} F n)) j₀ k).det

/-- On the chart `det T_k ≠ 0`, the comorphism of `GL_n → PGL_n` has a left inverse: the
localization map factors through `F[GL_n]` by sending the universal point of `GL_n` to `T_k`. -/
theorem exists_comp_conjComorphism (j₀ k : Fin n) :
    ∃ ψ : (MatrixAlgGroup.generalLinear.{u, u} F n).coordinateRing →ₐ[F]
        Localization.Away (chartDet (F := F) j₀ k),
      ψ.comp conjComorphism =
        IsScalarTower.toAlgHom F _ (Localization.Away (chartDet (F := F) j₀ k)) := by
  set d := chartDet (F := F) j₀ k
  let ι := IsScalarTower.toAlgHom F (projectiveLinear.{u, u} F n).coordinateRing
    (Localization.Away d)
  let T : Matrix (Fin n) (Fin n) (Localization.Away d) :=
    ι.toRingHom.mapMatrix (tmat (universalMatrix (projectiveLinear.{u, u} F n)) j₀ k)
  have hT : IsUnit T.det := by
    rw [← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit d
  let t : GL (Fin n) (Localization.Away d) := Matrix.nonsingInvUnit T hT
  let gt : (MatrixAlgGroup.generalLinear.{u, u} F n).points (Localization.Away d) :=
    ⟨t, fun i => i.elim0⟩
  refine ⟨(MatrixAlgGroup.generalLinear.{u, u} F n).evalPoint gt, ?_⟩
  have hpt : (projectiveLinear.{u, u} F n).pointMap ι
      (universalPoint (projectiveLinear.{u, u} F n)) = toProjectiveLinear F n _ t :=
    eq_toProjectiveLinear F n _ t j₀ k rfl
  have hgl : GeneralLinearGroup.map
      ((MatrixAlgGroup.generalLinear.{u, u} F n).evalPoint gt).toRingHom
      (universalPoint (MatrixAlgGroup.generalLinear.{u, u} F n)).val = t :=
    Units.ext (evalPoint_universalMatrix _ gt)
  rw [conjComorphism, comp_evalPoint, pointMap_toProjectiveLinear, hgl, ← hpt,
    evalPoint_pointMap_universalPoint]

/-- Let `n ≥ 1`. Then the comorphism `F[PGL_n] → F[GL_n]` is injective: the localizations at the
determinants `det T_k`, which generate the unit ideal, factor through it. -/
theorem conjComorphism_injective (hn : 0 < n) :
    Function.Injective (conjComorphism (F := F) (n := n)) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  let j₀ : Fin n := ⟨0, hn⟩
  have hloc : ∀ k, ∃ m : ℕ, chartDet (F := F) j₀ k ^ m * x = 0 := fun k => by
    obtain ⟨ψ, hψ⟩ := exists_comp_conjComorphism (F := F) j₀ k
    have h0 : algebraMap _ (Localization.Away (chartDet (F := F) j₀ k)) x = 0 := by
      rw [← IsScalarTower.toAlgHom_apply F, ← hψ, AlgHom.comp_apply, hx, map_zero]
    obtain ⟨⟨_, m, rfl⟩, hm⟩ :=
      (IsLocalization.map_eq_zero_iff (Submonoid.powers (chartDet (F := F) j₀ k)) _ x).mp h0
    exact ⟨m, hm⟩
  choose m hm using hloc
  let M := Finset.univ.sup m
  have hM : ∀ k, chartDet (F := F) j₀ k ^ M * x = 0 := fun k => by
    obtain ⟨r, hr⟩ : ∃ r, M = m k + r :=
      Nat.exists_eq_add_of_le (Finset.le_sup (Finset.mem_univ k) : m k ≤ M)
    rw [hr, pow_add, mul_comm (chartDet j₀ k ^ m k), mul_assoc, hm k, mul_zero]
  have htop := Ideal.span_pow_eq_top _ (span_det_tmat_eq_top (F := F) j₀) M
  have hann : ∀ y ∈ Ideal.span ((fun y => y ^ M) ''
      Set.range fun k => (tmat (universalMatrix (projectiveLinear.{u, u} F n)) j₀ k).det),
      y * x = 0 := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨_, ⟨k, rfl⟩, rfl⟩ := hz
      exact hM k
    | zero => exact zero_mul x
    | add a b _ _ ha hb => rw [add_mul, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_eq_mul, mul_assoc, ha, mul_zero]
  have h1 := hann 1 (htop ▸ Submodule.mem_top)
  rwa [one_mul] at h1

end Connected

/-! ### The claim -/

/-- Let `F` be a field. Then the projective linear group `PGL_n` over `F` is connected: for
`n ≥ 1` its coordinate ring embeds into the coordinate ring of `GL_n`, an integral domain, through
the comorphism of conjugation `GL_n → PGL_n`, which is injective because on each chart
`det T_k ≠ 0`, where `T_k` has the columns `σ(E_{j j₀}) e_k` of the universal automorphism `σ`,
the universal point is conjugation by `T_k`, and the charts cover `PGL_n` (Skolem–Noether). -/
theorem isConnectedAlgGroup (n : ℕ) (F : Type u) [Field F] :
    IsConnectedAlgGroup (ProjectiveLinearGroups.{u, u} n F) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine isConnectedAlgGroup_of_retraction _ (A := F) 1 (Algebra.ofId F _) ?_
    ext i
    exact absurd i.isLt (by simp)
  · exact isConnectedAlgGroup_of_injective _
      ((LinearGroups.glCoordinateToLocalization n F).toRingHom.comp
        (conjComorphism (F := F) (n := n)).toRingHom)
      ((LinearGroups.injective_glCoordinateToLocalization n F).comp (conjComorphism_injective hn))

end Catalogue.Properties.ProjectiveLinearConnected
