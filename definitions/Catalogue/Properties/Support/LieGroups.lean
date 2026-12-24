import Catalogue.Properties.Groups
import OpenTanuki.AlgebraicGroups.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.MvPolynomial

/-! Predicates for the properties of the affine algebraic groups of the catalogue, and general
lemmas for proving them.

An affine algebraic group of the catalogue is a `MatrixAlgGroup R n`: equations in the entries of
an invertible `n × n` matrix and its inverse determinant, whose solutions over every commutative
`R`-algebra `S` form a subgroup `G.points S` of `GL_n(S)`, and whose coordinate ring is
`G.coordinateRing`.

* `IsAbelianAlgGroup G`, `IsSolvableAlgGroup G`, `IsNilpotentAlgGroup G`: the points over every
  commutative `R`-algebra form an abelian, a solvable, a nilpotent group.
* `IsUnipotentAlgGroup G`: every point `g` over every commutative `R`-algebra is a unipotent
  matrix, `g - 1` nilpotent.
* `IsConnectedAlgGroup G`: the spectrum of the coordinate ring is connected, that is, the group
  is connected as an affine scheme over `R`.
* `IsCompactAlgGroup G`, for a group over `ℝ`: its real points form a compact subset of the space
  of real `n × n` matrices. -/

namespace Catalogue.Properties

open OpenTanuki.AlgebraicGroups Matrix MvPolynomial

universe u v

variable {R : Type u} [CommRing R] {n : ℕ}

/-! ### The predicates -/

/-- An affine matrix group `G` over `R` is abelian when its points over every commutative
`R`-algebra `S` form an abelian group. -/
def IsAbelianAlgGroup (G : MatrixAlgGroup.{u, v} R n) : Prop :=
  ∀ (S : Type v) [CommRing S] [Algebra R S], IsCommutative (G.points S)

/-- An affine matrix group `G` over `R` is solvable when its points over every commutative
`R`-algebra `S` form a solvable group. -/
def IsSolvableAlgGroup (G : MatrixAlgGroup.{u, v} R n) : Prop :=
  ∀ (S : Type v) [CommRing S] [Algebra R S], IsSolvableGroup (G.points S)

/-- An affine matrix group `G` over `R` is nilpotent when its points over every commutative
`R`-algebra `S` form a nilpotent group. -/
def IsNilpotentAlgGroup (G : MatrixAlgGroup.{u, v} R n) : Prop :=
  ∀ (S : Type v) [CommRing S] [Algebra R S], IsNilpotentGroup (G.points S)

/-- An affine matrix group `G` over `R` is unipotent when every point `g` of `G` over every
commutative `R`-algebra `S` is a unipotent matrix, that is, `g - 1` is nilpotent. -/
def IsUnipotentAlgGroup (G : MatrixAlgGroup.{u, v} R n) : Prop :=
  ∀ (S : Type v) [CommRing S] [Algebra R S], ∀ g ∈ G.points S,
    IsNilpotent ((g : Matrix (Fin n) (Fin n) S) - 1)

/-- An affine matrix group `G` over `R` is connected when the prime spectrum of its coordinate
ring is a connected topological space, that is, when `G` is connected as an affine scheme. -/
def IsConnectedAlgGroup (G : MatrixAlgGroup.{u, v} R n) : Prop :=
  ConnectedSpace (PrimeSpectrum G.coordinateRing)

/-- The real points of an affine matrix group over `ℝ`, as a set of real `n × n` matrices. -/
def realPoints (G : MatrixAlgGroup.{0, 0} ℝ n) : Set (Matrix (Fin n) (Fin n) ℝ) :=
  {A | ∃ g ∈ G.points ℝ, (g : Matrix (Fin n) (Fin n) ℝ) = A}

/-- An affine matrix group `G` over `ℝ` is compact when its real points form a compact subset of
the space of real `n × n` matrices. -/
def IsCompactAlgGroup (G : MatrixAlgGroup.{0, 0} ℝ n) : Prop :=
  IsCompact (realPoints G)

/-! ### Abelian groups -/

/-- Let `G` and `H` be affine matrix groups over `R` such that the points of `G` are points of
`H` over every commutative `R`-algebra, and let `H` be abelian. Then `G` is abelian. -/
theorem IsAbelianAlgGroup.of_le {G H : MatrixAlgGroup.{u, v} R n}
    (hle : ∀ (S : Type v) [CommRing S] [Algebra R S], G.points S ≤ H.points S)
    (hH : IsAbelianAlgGroup H) : IsAbelianAlgGroup G := by
  intro S _ _
  refine ⟨⟨fun g h => Subtype.ext ?_⟩⟩
  have := congrArg Subtype.val
    ((hH S).is_comm.comm ⟨g.val, hle S g.property⟩ ⟨h.val, hle S h.property⟩)
  simpa using this

/-- Let `G` be an affine matrix group over `R`, and let `g` and `h` be points of `G` over a
commutative `R`-algebra `S` with `gh ≠ hg`. Then `G` is not abelian. -/
theorem not_isAbelianAlgGroup_of_mem {G : MatrixAlgGroup.{u, v} R n} {S : Type v} [CommRing S]
    [Algebra R S] {g h : GL (Fin n) S} (hg : g ∈ G.points S) (hh : h ∈ G.points S)
    (hne : g * h ≠ h * g) : ¬ IsAbelianAlgGroup G := fun hG => by
  have := congrArg Subtype.val ((hG S).is_comm.comm ⟨g, hg⟩ ⟨h, hh⟩)
  exact hne (by simpa using this)

/-- Let `G` be an affine matrix group of `1 × 1` matrices over `R`. Then `G` is abelian, since
`1 × 1` matrices over a commutative ring commute. -/
theorem isAbelianAlgGroup_of_one (G : MatrixAlgGroup.{u, v} R 1) : IsAbelianAlgGroup G := by
  intro S _ _
  refine ⟨⟨fun g h => Subtype.ext (Units.ext ?_)⟩⟩
  ext i j
  fin_cases i
  fin_cases j
  simp [Matrix.mul_apply, mul_comm]

/-! ### Solvable and nilpotent groups -/

/-- Let `G` be a nilpotent affine matrix group over `R`. Then `G` is solvable. -/
theorem IsNilpotentAlgGroup.isSolvableAlgGroup {G : MatrixAlgGroup.{u, v} R n}
    (hG : IsNilpotentAlgGroup G) : IsSolvableAlgGroup G := fun S _ _ =>
  have : Group.IsNilpotent (G.points S) := hG S
  inferInstanceAs (Group.IsSolvable (G.points S))

/-! ### Connected groups -/

/-- Let `G` be an affine matrix group over `R` whose coordinate ring is an integral domain. Then
`G` is connected, since the spectrum of an integral domain is irreducible. -/
theorem isConnectedAlgGroup_of_isDomain (G : MatrixAlgGroup.{u, v} R n)
    [IsDomain G.coordinateRing] : IsConnectedAlgGroup G :=
  IrreducibleSpace.connectedSpace _

/-- Let `G` be an affine matrix group over `R`, let `A` be an integral domain, and let
`f : R[G] → A` be an injective ring homomorphism from the coordinate ring of `G`. Then `G` is
connected. -/
theorem isConnectedAlgGroup_of_injective (G : MatrixAlgGroup.{u, v} R n) {A : Type*} [CommRing A]
    [IsDomain A] (f : G.coordinateRing →+* A) (hf : Function.Injective f) :
    IsConnectedAlgGroup G := by
  have : Nontrivial G.coordinateRing := by
    refine ⟨⟨0, 1, fun h => ?_⟩⟩
    have := congrArg f h
    rw [map_zero, map_one] at this
    exact zero_ne_one this
  have : IsDomain G.coordinateRing := hf.isDomain f
  exact isConnectedAlgGroup_of_isDomain G

/-- Let `G` be an affine matrix group over `R`, and let `e` be an idempotent of its coordinate
ring that ring homomorphisms to two nonzero rings send to `1` and to `0`. Then `G` is not
connected, since the basic open set of `e` is open, closed, nonempty, and not everything. -/
theorem not_isConnectedAlgGroup_of_isIdempotentElem {G : MatrixAlgGroup.{u, v} R n}
    {e : G.coordinateRing} (he : IsIdempotentElem e) {S T : Type*} [CommRing S] [CommRing T]
    [Nontrivial S] [Nontrivial T] (φ : G.coordinateRing →+* S) (ψ : G.coordinateRing →+* T)
    (h1 : φ e = 1) (h0 : ψ e = 0) : ¬ IsConnectedAlgGroup G := by
  intro hG
  have : ConnectedSpace (PrimeSpectrum G.coordinateRing) := hG
  have hclopen : IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum G.coordinateRing)) :=
    PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩
  rcases isClopen_iff.mp hclopen with h | h
  · have hb : PrimeSpectrum.basicOpen e = ⊥ :=
      TopologicalSpace.Opens.ext (h.trans TopologicalSpace.Opens.coe_bot.symm)
    obtain ⟨k, hk⟩ := (PrimeSpectrum.basicOpen_eq_bot_iff e).mp hb
    have := congrArg φ hk
    rw [map_pow, h1, one_pow, map_zero] at this
    exact one_ne_zero this
  · have hb : PrimeSpectrum.basicOpen (1 - e) = ⊥ := by
      apply TopologicalSpace.Opens.ext
      rw [TopologicalSpace.Opens.coe_bot, Set.eq_empty_iff_forall_notMem]
      intro x hx
      have hx' : x ∈ (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum G.coordinateRing)) :=
        h ▸ Set.mem_univ x
      have hmem : x ∈ PrimeSpectrum.basicOpen (e * (1 - e)) := by
        rw [PrimeSpectrum.basicOpen_mul]
        exact ⟨hx', hx⟩
      rw [mul_sub, mul_one, he.eq, sub_self, PrimeSpectrum.basicOpen_zero] at hmem
      exact hmem
    obtain ⟨k, hk⟩ := (PrimeSpectrum.basicOpen_eq_bot_iff (1 - e)).mp hb
    have := congrArg ψ hk
    rw [map_pow, map_sub, map_one, h0, sub_zero, one_pow, map_zero] at this
    exact one_ne_zero this

/-! ### The universal point -/

section Universal

variable (G : MatrixAlgGroup.{u, u} R n)

/-- The image of the coordinate `k` in the coordinate ring of `G`. -/
noncomputable def algGroupCoord (k : Fin (n * n + 1)) : G.coordinateRing :=
  Ideal.Quotient.mk G.equationsIdeal (X k)

/-- The matrix of the images of the entry coordinates in the coordinate ring of `G`. -/
noncomputable def universalMatrix : Matrix (Fin n) (Fin n) G.coordinateRing :=
  Matrix.of fun i j => algGroupCoord G (finProdFinEquiv (i, j)).castSucc

theorem aeval_algGroupCoord (p : MvPolynomial (Fin (n * n + 1)) R) :
    aeval (algGroupCoord G) p = Ideal.Quotient.mk G.equationsIdeal p := by
  have : (aeval (algGroupCoord G) : MvPolynomial (Fin (n * n + 1)) R →ₐ[R] G.coordinateRing) =
      Ideal.Quotient.mkₐ R G.equationsIdeal := by
    ext k
    simp [algGroupCoord]
  exact congrArg (fun f : MvPolynomial (Fin (n * n + 1)) R →ₐ[R] G.coordinateRing => f p) this

theorem det_universalMatrix_mul_coord_last :
    (universalMatrix G).det * algGroupCoord G (Fin.last (n * n)) = 1 := by
  have hmem : MatrixAlgGroup.determinantEquation R n ∈ G.equationsIdeal :=
    Ideal.subset_span (Set.mem_insert _ _)
  have h0 := (Ideal.Quotient.eq_zero_iff_mem).mpr hmem
  rw [← aeval_algGroupCoord, MatrixAlgGroup.determinantEquation, map_sub, map_mul, map_one,
    AlgHom.map_det, MatrixAlgGroup.aeval_matrixVariables, aeval_X, sub_eq_zero] at h0
  exact h0

/-- The determinant of the universal matrix is invertible, with inverse the inverse determinant
coordinate. -/
@[reducible] noncomputable def invertibleDetUniversalMatrix : Invertible (universalMatrix G).det where
  invOf := algGroupCoord G (Fin.last (n * n))
  invOf_mul_self := by rw [mul_comm, det_universalMatrix_mul_coord_last]
  mul_invOf_self := det_universalMatrix_mul_coord_last G

/-- The universal matrix as an invertible matrix over the coordinate ring. -/
noncomputable def universalGL : GL (Fin n) G.coordinateRing :=
  @Matrix.unitOfDetInvertible _ _ _ _ _ (universalMatrix G) (invertibleDetUniversalMatrix G)

@[simp] theorem universalGL_val :
    ((universalGL G : GL (Fin n) G.coordinateRing) : Matrix (Fin n) (Fin n) G.coordinateRing) =
      universalMatrix G := rfl

theorem coordinates_universalGL : MatrixAlgGroup.coordinates (universalGL G) = algGroupCoord G := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [MatrixAlgGroup.coordinates_last]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [GeneralLinearGroup.val_det_apply, universalGL_val]
    exact det_universalMatrix_mul_coord_last G
  · rw [MatrixAlgGroup.coordinates_castSucc, universalGL_val]
    simp only [OpenTanuki.vecOfMatrix, universalMatrix]
    simp only [Matrix.of_apply]
    rw [Prod.mk.eta, Equiv.apply_symm_apply]

/-- The universal point of `G`: the matrix of the entry coordinates over the coordinate ring of
`G`. -/
noncomputable def universalPoint : G.points G.coordinateRing :=
  ⟨universalGL G, fun i => by
    rw [coordinates_universalGL, aeval_algGroupCoord]
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr
      (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))⟩

@[simp] theorem universalPoint_val :
    (((universalPoint G : G.points G.coordinateRing) : GL (Fin n) G.coordinateRing) :
      Matrix (Fin n) (Fin n) G.coordinateRing) = universalMatrix G := rfl

/-- The evaluation of the coordinate ring at a point `g` sends each coordinate to the
coordinate of `g`. -/
theorem evalPoint_algGroupCoord {S : Type u} [CommRing S] [Algebra R S] (g : G.points S)
    (k : Fin (n * n + 1)) :
    G.evalPoint g (algGroupCoord G k) = MatrixAlgGroup.coordinates (g : GL (Fin n) S) k := by
  exact aeval_X (MatrixAlgGroup.coordinates (g : GL (Fin n) S)) k

/-- The evaluation of the coordinate ring at a point `g` sends the universal matrix to `g`. -/
theorem evalPoint_universalMatrix {S : Type u} [CommRing S] [Algebra R S] (g : G.points S) :
    (G.evalPoint g).toRingHom.mapMatrix (universalMatrix G) =
      ((g : GL (Fin n) S) : Matrix (Fin n) (Fin n) S) := by
  ext i j
  rw [RingHom.mapMatrix_apply, Matrix.map_apply]
  simp only [universalMatrix, Matrix.of_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    evalPoint_algGroupCoord, MatrixAlgGroup.coordinates_castSucc]
  simp [OpenTanuki.vecOfMatrix]

end Universal

/-! ### Connectedness through a retraction -/

section Retraction

/-- Let `G` be an affine matrix group over `R`, let `A` be an integral domain that is an
`R`-algebra, let `g` be a point of `G` over `A`, and let `ψ : A → R[G]` be a homomorphism of
`R`-algebras that sends the entries of `g` to the entries of the universal point. Then `G` is
connected, since `ψ` is a left inverse of the evaluation of `R[G]` at `g`. -/
theorem isConnectedAlgGroup_of_retraction (G : MatrixAlgGroup.{u, u} R n) {A : Type u}
    [CommRing A] [IsDomain A] [Algebra R A] (g : G.points A) (ψ : A →ₐ[R] G.coordinateRing)
    (hψ : ψ.toRingHom.mapMatrix (g : GL (Fin n) A).val =
      universalMatrix G) : IsConnectedAlgGroup G := by
  have hdet : ψ (g : GL (Fin n) A).val.det = (universalMatrix G).det := by
    rw [← hψ, AlgHom.toRingHom_eq_coe, ← RingHom.map_det]
    rfl
  have hcomp : ψ.comp (G.evalPoint g) = AlgHom.id R G.coordinateRing := by
    apply Ideal.Quotient.algHom_ext
    apply MvPolynomial.algHom_ext
    intro k
    change ψ (G.evalPoint g (algGroupCoord G k)) = algGroupCoord G k
    rw [evalPoint_algGroupCoord]
    refine Fin.lastCases ?_ (fun l => ?_) k
    · rw [MatrixAlgGroup.coordinates_last]
      have h1 : ψ (↑((g : GL (Fin n) A).det⁻¹) : A) *
          ψ (g : GL (Fin n) A).val.det = 1 := by
        rw [← map_mul, ← GeneralLinearGroup.val_det_apply, ← Units.val_mul, inv_mul_cancel,
          Units.val_one, map_one]
      rw [hdet] at h1
      calc ψ (↑((g : GL (Fin n) A).det⁻¹) : A)
          = ψ (↑((g : GL (Fin n) A).det⁻¹) : A) *
              ((universalMatrix G).det * algGroupCoord G (Fin.last (n * n))) := by
            rw [det_universalMatrix_mul_coord_last, mul_one]
        _ = algGroupCoord G (Fin.last (n * n)) := by rw [← mul_assoc, h1, one_mul]
    · rw [MatrixAlgGroup.coordinates_castSucc]
      have := congrFun (congrFun hψ (finProdFinEquiv.symm l).1) (finProdFinEquiv.symm l).2
      simp only [RingHom.mapMatrix_apply, Matrix.map_apply, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe, universalMatrix, Matrix.of_apply, Prod.mk.eta,
        Equiv.apply_symm_apply] at this
      exact this
  have hinj : Function.Injective (G.evalPoint g) := fun a b hab => by
    have := congrArg ψ hab
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, hcomp, AlgHom.id_apply, AlgHom.id_apply] at this
  exact isConnectedAlgGroup_of_injective G (G.evalPoint g).toRingHom hinj

end Retraction

/-! ### Compact groups -/

/-- Let `G` be an affine matrix group over `ℝ` whose real points form a closed set of matrices
with entries bounded by `C` in absolute value. Then `G` is compact. -/
theorem isCompactAlgGroup_of_isClosed {G : MatrixAlgGroup.{0, 0} ℝ n} (hc : IsClosed (realPoints G))
    (C : ℝ) (hb : ∀ A ∈ realPoints G, ∀ i j, |A i j| ≤ C) : IsCompactAlgGroup G := by
  have hK : IsCompact (Set.univ.pi fun _ : Fin n => Set.univ.pi fun _ : Fin n => Set.Icc (-C) C :
      Set (Fin n → Fin n → ℝ)) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  refine IsCompact.of_isClosed_subset
    (hK.image (f := (Matrix.of : (Fin n → Fin n → ℝ) ≃ _)) continuous_id) hc ?_
  intro A hA
  exact ⟨Matrix.of.symm A, fun i _ j _ => abs_le.mp (hb A hA i j), by simp⟩

/-- Let `G` be an affine matrix group over `ℝ` whose real points have an entry `(i, j)` that is
not bounded above. Then `G` is not compact. -/
theorem not_isCompactAlgGroup_of_unbounded {G : MatrixAlgGroup.{0, 0} ℝ n} (i j : Fin n)
    (h : ∀ C : ℝ, ∃ A ∈ realPoints G, C < A i j) : ¬ IsCompactAlgGroup G := by
  intro hG
  have hcont : Continuous fun A : Matrix (Fin n) (Fin n) ℝ => A i j :=
    (continuous_apply j).comp (continuous_apply i)
  obtain ⟨C, hC⟩ := (hG.image hcont).bddAbove
  obtain ⟨A, hA, hlt⟩ := h C
  exact absurd (hC ⟨A, hA, rfl⟩) (not_le.mpr hlt)

/-! ### Compactness of groups of orthogonal matrices -/

/-- Let `A` be a real `n × n` matrix with `AᵀA = 1`. Then every entry of `A` has absolute value at
most `1`, since the squares of the entries of a column of `A` sum to `1`. -/
theorem abs_le_one_of_transpose_mul_self {A : Matrix (Fin n) (Fin n) ℝ} (h : Aᵀ * A = 1)
    (i j : Fin n) : |A i j| ≤ 1 := by
  have hjj := congrFun (congrFun h j) j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at hjj
  rw [← sq_le_one_iff_abs_le_one, ← hjj, sq]
  exact Finset.single_le_sum (f := fun k => A k j * A k j) (fun k _ => mul_self_nonneg _)
    (Finset.mem_univ i)

/-- The coordinates of a real matrix `A` with the determinant of `A` in place of the inverse
determinant: the entries of `A` in row-major order followed by `det A`. -/
noncomputable def orthogonalCoordinates (A : Matrix (Fin n) (Fin n) ℝ) : Fin (n * n + 1) → ℝ :=
  Fin.lastCases A.det (OpenTanuki.vecOfMatrix A)

theorem continuous_orthogonalCoordinates :
    Continuous (orthogonalCoordinates : Matrix (Fin n) (Fin n) ℝ → Fin (n * n + 1) → ℝ) := by
  refine continuous_pi fun k => ?_
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp only [orthogonalCoordinates, Fin.lastCases_last]
    exact continuous_id.matrix_det
  · simp only [orthogonalCoordinates, Fin.lastCases_castSucc, OpenTanuki.vecOfMatrix]
    exact (continuous_apply _).comp (continuous_apply _)

/-- Let `g` be an invertible real matrix with `gᵀg = 1`. Then the coordinates of `g` are its
entries followed by its determinant, since `det g` is its own inverse. -/
theorem coordinates_eq_orthogonalCoordinates (g : GL (Fin n) ℝ)
    (h : (g : Matrix (Fin n) (Fin n) ℝ)ᵀ * g = 1) :
    MatrixAlgGroup.coordinates g = orthogonalCoordinates (g : Matrix (Fin n) (Fin n) ℝ) := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · rw [MatrixAlgGroup.coordinates_last, orthogonalCoordinates, Fin.lastCases_last]
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [GeneralLinearGroup.val_det_apply]
    have := congrArg Matrix.det h
    rwa [det_mul, det_transpose, det_one] at this
  · rw [MatrixAlgGroup.coordinates_castSucc, orthogonalCoordinates, Fin.lastCases_castSucc]

private theorem aeval_real_eq_eval (x : Fin (n * n + 1) → ℝ)
    (p : MvPolynomial (Fin (n * n + 1)) ℝ) : aeval x p = eval x p := by
  rw [aeval_eq_eval₂Hom, Algebra.algebraMap_self]
  rfl

/-- Let `G` be an affine matrix group over `ℝ` whose real points `g` all satisfy `gᵀg = 1`. Then
`G` is compact. -/
theorem isCompactAlgGroup_of_orthogonal (G : MatrixAlgGroup.{0, 0} ℝ n)
    (h : ∀ g ∈ G.points ℝ, (g : Matrix (Fin n) (Fin n) ℝ)ᵀ * g = 1) : IsCompactAlgGroup G := by
  have hset : realPoints G = {A | Aᵀ * A = 1} ∩
      ⋂ i, {A | eval (orthogonalCoordinates A) (G.equations i) = 0} := by
    ext A
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · rintro ⟨g, hg, rfl⟩
      refine ⟨h g hg, fun i => ?_⟩
      have := hg i
      rwa [coordinates_eq_orthogonalCoordinates g (h g hg), aeval_real_eq_eval] at this
    · rintro ⟨hA, heq⟩
      let g : GL (Fin n) ℝ := ⟨A, Aᵀ, mul_eq_one_comm.mp hA, hA⟩
      refine ⟨g, fun i => ?_, rfl⟩
      rw [coordinates_eq_orthogonalCoordinates g hA, aeval_real_eq_eval]
      exact heq i
  refine isCompactAlgGroup_of_isClosed ?_ 1 ?_
  · rw [hset]
    refine (isClosed_eq (continuous_id.matrix_transpose.matrix_mul continuous_id)
      continuous_const).inter (isClosed_iInter fun i => isClosed_eq ?_ continuous_const)
    exact (MvPolynomial.continuous_eval _).comp continuous_orthogonalCoordinates
  · rintro A ⟨g, hg, rfl⟩ i j
    exact abs_le_one_of_transpose_mul_self (h g hg) i j

end Catalogue.Properties
