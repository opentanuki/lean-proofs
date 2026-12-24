import Catalogue.Properties.Support.UnprovedFoundations
import OpenTanuki.AlgebraicGroups.Unitary

/-! The unitary groups `U(n)` and `SU(n)` over an algebraically closed field, and the proofs that
they are reductive.

The real groups `U(n)` and `SU(n)` consist of the real forms `[[A, -B], [B, A]]` of complex
matrices `A + iB`. Over a field `K` containing `ℝ` and a square root `ι` of `-1`, the map
`φ(g) := A + ιB` is multiplicative on the matrices commuting with the complex structure, and it
identifies the points of `U(n)` over `K` with `GL_n(K)` and those of `SU(n)` with `SL_n(K)`: the
point over `K` of `X ∈ GL_n(K)` is the real form of `A + iB` with `A + ιB = X` and
`A - ιB = (X⁻¹)ᵀ`.

* `map_eq_one_of_normal_unipotent`: for a representation `ρ` of a group `Γ` on `Kⁿ` that leaves
  no subspace invariant other than `0` and `Kⁿ`, over an algebraically closed field, every normal
  subgroup acting by unipotent matrices acts trivially (Kolchin's theorem).
* `unitaryPhi`: the homomorphism `φ` from the points of `U(n)` over `K` to `GL_n(K)`, injective
  (`unitaryPhi_injective`) and onto (`exists_unitaryPhi_eq`).
* `isReductiveAlgGroup_unitary`, `isReductiveAlgGroup_specialUnitary`: `U(n)` and `SU(n)` are
  reductive. -/

namespace Catalogue.Properties

open OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup Matrix

universe u v

/-! ### Normal unipotent subgroups of irreducible groups -/

section NormalUnipotent

variable {K : Type*} [Field K] {n : ℕ}

/-- Let `K` be an algebraically closed field, let `ρ : Γ → GL_n(K)` be a homomorphism whose image
leaves no subspace of `Kⁿ` invariant other than `0` and `Kⁿ`, and let `H` be a normal subgroup of
`Γ` such that `ρ(h) - 1` is nilpotent for every `h ∈ H`. Then `ρ(h) = 1` for every `h ∈ H`. -/
theorem map_eq_one_of_normal_unipotent [IsAlgClosed K] {Γ : Type*} [Group Γ]
    (ρ : Γ →* GL (Fin n) K) (H : Subgroup Γ) (hH : ∀ g : Γ, ∀ h ∈ H, g * h * g⁻¹ ∈ H)
    (hU : ∀ h ∈ H, IsNilpotent ((ρ h : Matrix (Fin n) (Fin n) K) - 1))
    (hirr : ∀ W : Submodule K (Fin n → K),
      (∀ g : Γ, ∀ w ∈ W, (ρ g : Matrix (Fin n) (Fin n) K) *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤) :
    ∀ h ∈ H, ρ h = 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact fun h _ => Subsingleton.elim _ _
  let W : Submodule K (Fin n → K) :=
    { carrier := {v | ∀ h ∈ H, (ρ h : Matrix (Fin n) (Fin n) K) *ᵥ v = v}
      add_mem' := fun {a b} ha hb h hh => by rw [Matrix.mulVec_add, ha h hh, hb h hh]
      zero_mem' := fun h _ => Matrix.mulVec_zero _
      smul_mem' := fun c v hv h hh => by rw [Matrix.mulVec_smul, hv h hh] }
  have hWinv : ∀ g : Γ, ∀ w ∈ W, (ρ g : Matrix (Fin n) (Fin n) K) *ᵥ w ∈ W := by
    intro g w hw h hh
    have hc : g⁻¹ * h * g ∈ H := by simpa using hH g⁻¹ h hh
    have := hw _ hc
    have e : (ρ h : Matrix (Fin n) (Fin n) K) * ρ g =
        (ρ g : Matrix (Fin n) (Fin n) K) * (ρ (g⁻¹ * h * g) : Matrix (Fin n) (Fin n) K) := by
      rw [← Units.val_mul, ← Units.val_mul, ← map_mul, ← map_mul,
        show g * (g⁻¹ * h * g) = h * g by group]
    rw [Matrix.mulVec_mulVec, e, ← Matrix.mulVec_mulVec, this]
  obtain ⟨v, hv, hfix⟩ := exists_mulVec_eq_of_unipotent hn (H.map ρ) (by
    rintro _ ⟨h, hh, rfl⟩
    exact hU h hh)
  rcases hirr W hWinv with hW | hW
  · exact absurd ((Submodule.eq_bot_iff W).mp hW v fun h hh => hfix _ ⟨h, hh, rfl⟩) hv
  · intro h hh
    refine Units.ext (Matrix.toLin'.injective (LinearMap.ext fun x => ?_))
    have hx : x ∈ W := hW ▸ Submodule.mem_top
    rw [Matrix.toLin'_apply, hx h hh, Units.val_one, Matrix.toLin'_one, LinearMap.id_apply]

end NormalUnipotent

/-! ### Evaluation of the Gaussian integers of a field -/

section GaussianEval

variable {K : Type*} [Field K]

/-- The evaluation `a + bi ↦ a + ιb` of `K[i]`, `i² = -1`, at a square root `ι` of `-1` in `K`. -/
def gaussianEval (ι : K) (hι : ι * ι = -1) : QuadraticAlgebra K (-1) 0 →+* K where
  toFun z := z.re + ι * z.im
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' z w := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    linear_combination (-(z.im * w.im)) * hι
  map_zero' := by simp
  map_add' z w := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring

theorem gaussianEval_apply (ι : K) (hι : ι * ι = -1) (z : QuadraticAlgebra K (-1) 0) :
    gaussianEval ι hι z = z.re + ι * z.im := rfl

theorem neg_mul_neg_self_eq (ι : K) (hι : ι * ι = -1) : -ι * -ι = -1 := by
  rw [neg_mul_neg, hι]

/-- Let `ι` be a square root of `-1` in a field in which `2 ≠ 0`. Then an element of `K[i]` is
determined by its evaluations at `ι` and `-ι`. -/
theorem gaussian_ext (ι : K) (hι : ι * ι = -1) (h2 : (2 : K) ≠ 0) {z w : QuadraticAlgebra K (-1) 0}
    (h1 : gaussianEval ι hι z = gaussianEval ι hι w)
    (h1' : gaussianEval (-ι) (neg_mul_neg_self_eq ι hι) z =
      gaussianEval (-ι) (neg_mul_neg_self_eq ι hι) w) : z = w := by
  rw [gaussianEval_apply, gaussianEval_apply] at h1 h1'
  have hι0 : ι ≠ 0 := fun h => by
    rw [h, mul_zero] at hι
    exact one_ne_zero (neg_eq_zero.mp hι.symm)
  have him : (2 * ι) * (z.im - w.im) = 0 := by linear_combination h1 - h1'
  have him' : z.im = w.im := sub_eq_zero.mp
    ((mul_eq_zero.mp him).resolve_left (mul_ne_zero h2 hι0))
  exact QuadraticAlgebra.ext (by rw [him'] at h1; linear_combination h1) him'

end GaussianEval

/-! ### The unitary groups over an algebraically closed field -/

section UnitaryPhi

variable {K : Type} [Field K] {n : ℕ} (ι : K)

/-- The matrix `A + ιB` of a matrix of degree `n + n` with leading block `A` and lower left block
`B`. -/
def unitaryPhiMatrix (hι : ι * ι = -1) (M : Matrix (Fin (n + n)) (Fin (n + n)) K) : Matrix (Fin n) (Fin n) K :=
  (complexPart M).map (gaussianEval ι hι)

theorem unitaryPhiMatrix_mul (hι : ι * ι = -1) (M N : Matrix (Fin (n + n)) (Fin (n + n)) K)
    (hM : M * complexStructure n K = complexStructure n K * M)
    (hN : N * complexStructure n K = complexStructure n K * N) :
    unitaryPhiMatrix ι hι (M * N) = unitaryPhiMatrix ι hι M * unitaryPhiMatrix ι hι N := by
  rw [unitaryPhiMatrix, complexPart_mul_of_commute M N hM hN]
  exact (gaussianEval ι hι).mapMatrix.map_mul _ _

theorem unitaryPhiMatrix_one (hι : ι * ι = -1) : unitaryPhiMatrix ι hι (1 : Matrix (Fin (n + n)) (Fin (n + n)) K) = 1 := by
  rw [unitaryPhiMatrix, complexPart_one]
  exact (gaussianEval ι hι).mapMatrix.map_one

theorem unitaryPhiMatrix_sub (hι : ι * ι = -1) (M N : Matrix (Fin (n + n)) (Fin (n + n)) K) :
    unitaryPhiMatrix ι hι (M - N) = unitaryPhiMatrix ι hι M - unitaryPhiMatrix ι hι N := by
  ext i j
  simp only [unitaryPhiMatrix, complexPart, Matrix.map_apply, Matrix.of_apply, Matrix.sub_apply,
    gaussianEval_apply]
  ring

/-- The conjugate transpose of the complex part, evaluated at `ι`, is the transpose of the complex
part evaluated at `-ι`. -/
theorem map_gaussianConjTranspose (hι : ι * ι = -1) (Z : Matrix (Fin n) (Fin n) (QuadraticAlgebra K (-1) 0)) :
    (gaussianConjTranspose Z).map (gaussianEval ι hι) =
      (Z.map (gaussianEval (-ι) (neg_mul_neg_self_eq ι hι)))ᵀ := by
  ext i j
  simp only [gaussianConjTranspose, Matrix.map_apply, Matrix.of_apply, Matrix.transpose_apply,
    gaussianEval_apply]
  ring

/-- Let `g` be a point of `U(n)` over `K`, with complex part `Z`. Then `Z* Z = 1`. -/
theorem gaussianConjTranspose_mul_self [Algebra ℝ K] {g : GL (Fin (n + n)) K} (hg : g ∈ (unitary.{0} n).points K) :
    gaussianConjTranspose (complexPart g.val) * complexPart g.val = 1 := by
  obtain ⟨ho, hc⟩ := (mem_points_unitary K g).mp hg
  apply realForm_injective
  rw [map_mul, realForm_gaussianConjTranspose, realForm_complexPart _ hc, ho, map_one]

/-- Let `g` be a point of `U(n)` over `K`. Then `(A - ιB)ᵀ (A + ιB) = 1`. -/
theorem unitaryPhiMatrix_neg_transpose_mul [Algebra ℝ K] (hι : ι * ι = -1) {g : GL (Fin (n + n)) K}
    (hg : g ∈ (unitary.{0} n).points K) :
    (unitaryPhiMatrix (-ι) (neg_mul_neg_self_eq ι hι) g.val)ᵀ * unitaryPhiMatrix ι hι g.val = 1 := by
  have := congrArg (fun M => M.map (gaussianEval ι hι)) (gaussianConjTranspose_mul_self hg)
  rw [Matrix.map_mul, map_gaussianConjTranspose, Matrix.map_one _ (map_zero _) (map_one _)] at this
  exact this

/-- The homomorphism `g ↦ A + ιB` from the points of `U(n)` over `K` to `GL_n(K)`. -/
noncomputable def unitaryPhi [Algebra ℝ K] (hι : ι * ι = -1) : (unitary.{0} n).points K →* GL (Fin n) K where
  toFun g :=
    ⟨unitaryPhiMatrix ι hι (g : GL (Fin (n + n)) K).val,
      (unitaryPhiMatrix (-ι) (neg_mul_neg_self_eq ι hι) (g : GL (Fin (n + n)) K).val)ᵀ,
      mul_eq_one_comm.mp (unitaryPhiMatrix_neg_transpose_mul ι hι g.property),
      unitaryPhiMatrix_neg_transpose_mul ι hι g.property⟩
  map_one' := Units.ext (unitaryPhiMatrix_one ι hι)
  map_mul' g h := Units.ext (unitaryPhiMatrix_mul ι hι _ _
    ((mem_points_unitary K _).mp g.property).2 ((mem_points_unitary K _).mp h.property).2)

@[simp] theorem unitaryPhi_val [Algebra ℝ K] (hι : ι * ι = -1) (g : (unitary.{0} n).points K) :
    ((unitaryPhi ι hι g : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) =
      unitaryPhiMatrix ι hι (g : GL (Fin (n + n)) K).val := rfl

variable [CharZero K]

/-- The homomorphism `φ` is injective: if `A + ιB = 1` then also `A - ιB = 1`, so `A = 1` and
`B = 0`. -/
theorem unitaryPhi_injective [Algebra ℝ K] (hι : ι * ι = -1) : Function.Injective (unitaryPhi (n := n) ι hι) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  have h1 : unitaryPhiMatrix ι hι (g : GL (Fin (n + n)) K).val = 1 := by
    simpa using congrArg Units.val hg
  have h2 : unitaryPhiMatrix (-ι) (neg_mul_neg_self_eq ι hι) (g : GL (Fin (n + n)) K).val = 1 := by
    have := unitaryPhiMatrix_neg_transpose_mul ι hι g.property
    rw [h1, Matrix.mul_one] at this
    simpa using congrArg Matrix.transpose this
  have hZ : complexPart (g : GL (Fin (n + n)) K).val = 1 := by
    ext1 i j
    refine gaussian_ext ι hι two_ne_zero ?_ ?_
    · have := congrFun (congrFun h1 i) j
      rw [unitaryPhiMatrix, Matrix.map_apply] at this
      rw [this, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
    · have := congrFun (congrFun h2 i) j
      rw [unitaryPhiMatrix, Matrix.map_apply] at this
      rw [this, Matrix.one_apply, Matrix.one_apply]
      split_ifs <;> simp
  refine Subtype.ext (Units.ext ?_)
  rw [← realForm_complexPart _ ((mem_points_unitary K _).mp g.property).2, hZ, map_one]
  rfl

/-- The point of `U(n)` over `K` with `A + ιB = X` and `A - ιB = Y`, for matrices with
`Yᵀ X = 1`: the real form of `A + iB` with `A := (X + Y)/2` and `B := (X - Y)/(2ι)`. -/
noncomputable def unitaryLiftMatrix (X Y : Matrix (Fin n) (Fin n) K) :
    Matrix (Fin n) (Fin n) (QuadraticAlgebra K (-1) 0) :=
  Matrix.of fun i j => ⟨(X i j + Y i j) / 2, (X i j - Y i j) / (2 * ι)⟩

theorem map_unitaryLiftMatrix (hι : ι * ι = -1) (X Y : Matrix (Fin n) (Fin n) K) :
    (unitaryLiftMatrix ι X Y).map (gaussianEval ι hι) = X ∧
      (unitaryLiftMatrix ι X Y).map (gaussianEval (-ι) (neg_mul_neg_self_eq ι hι)) = Y := by
  have hι0 : ι ≠ 0 := fun h => by
    rw [h, mul_zero] at hι
    exact one_ne_zero (neg_eq_zero.mp hι.symm)
  constructor <;> ext i j <;>
    simp only [unitaryLiftMatrix, Matrix.map_apply, Matrix.of_apply, gaussianEval_apply] <;>
    field_simp <;> ring

/-- Let `X` and `Y` be matrices over `K` with `Yᵀ X = 1`. Then the complex matrix `Z` with
`Z(ι) = X` and `Z(-ι) = Y` satisfies `Z* Z = 1`. -/
theorem gaussianConjTranspose_unitaryLift (hι : ι * ι = -1) (X Y : Matrix (Fin n) (Fin n) K) (h : Yᵀ * X = 1) :
    gaussianConjTranspose (unitaryLiftMatrix ι X Y) * unitaryLiftMatrix ι X Y = 1 := by
  obtain ⟨hX, hY⟩ := map_unitaryLiftMatrix ι hι X Y
  have h' : Xᵀ * Y = 1 := by
    have := congrArg Matrix.transpose (mul_eq_one_comm.mp h)
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_one] at this
    exact mul_eq_one_comm.mp this
  ext1 i j
  refine gaussian_ext ι hι two_ne_zero ?_ ?_
  · have e : (gaussianConjTranspose (unitaryLiftMatrix ι X Y) * unitaryLiftMatrix ι X Y).map
        (gaussianEval ι hι) = 1 := by
      rw [Matrix.map_mul, map_gaussianConjTranspose, hX, hY, h]
    have := congrFun (congrFun e i) j
    rw [Matrix.map_apply] at this
    rw [this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp
  · have e : (gaussianConjTranspose (unitaryLiftMatrix ι X Y) * unitaryLiftMatrix ι X Y).map
        (gaussianEval (-ι) (neg_mul_neg_self_eq ι hι)) = 1 := by
      have hn : (gaussianConjTranspose (unitaryLiftMatrix ι X Y)).map
          (gaussianEval (-ι) (neg_mul_neg_self_eq ι hι)) = Xᵀ := by
        rw [map_gaussianConjTranspose (-ι) (neg_mul_neg_self_eq ι hι)]
        simp only [neg_neg]
        rw [hX]
      rw [Matrix.map_mul, hn, hY, h']
    have := congrFun (congrFun e i) j
    rw [Matrix.map_apply] at this
    rw [this, Matrix.one_apply, Matrix.one_apply]
    split_ifs <;> simp

/-- Let `X ∈ GL_n(K)`. Then some point `g` of `U(n)` over `K` has `φ(g) = X`, and if `det X = 1`
then the complex determinant of `g` is `1`. -/
theorem exists_unitaryPhi_eq [Algebra ℝ K] (hι : ι * ι = -1) (X : GL (Fin n) K) :
    ∃ g : (unitary.{0} n).points K, unitaryPhi ι hι g = X ∧
      (X.val.det = 1 → (complexPart (g : GL (Fin (n + n)) K).val).det = 1) := by
  set Y := ((X⁻¹ : GL (Fin n) K).val)ᵀ
  have hYX : Yᵀ * X.val = 1 := by
    rw [Matrix.transpose_transpose, ← Units.val_mul, inv_mul_cancel, Units.val_one]
  set Z := unitaryLiftMatrix ι X.val Y
  have hZ := gaussianConjTranspose_unitaryLift ι hι X.val Y hYX
  have hZ' : Z * gaussianConjTranspose Z = 1 := mul_eq_one_comm.mp hZ
  let g : GL (Fin (n + n)) K :=
    ⟨realForm Z, realForm (gaussianConjTranspose Z), by rw [← map_mul, hZ', map_one],
      by rw [← map_mul, hZ, map_one]⟩
  have hg : g ∈ (unitary.{0} n).points K := by
    refine (mem_points_unitary K g).mpr ⟨?_, realForm_mul_complexStructure Z⟩
    change (realForm Z)ᵀ * realForm Z = 1
    rw [← realForm_gaussianConjTranspose, ← map_mul, hZ, map_one]
  obtain ⟨hX, hY⟩ := map_unitaryLiftMatrix ι hι X.val Y
  refine ⟨⟨g, hg⟩, Units.ext ?_, fun hdet => ?_⟩
  · change (complexPart (realForm Z)).map (gaussianEval ι hι) = X.val
    rw [complexPart_realForm, hX]
  · change (complexPart (realForm Z)).det = 1
    rw [complexPart_realForm]
    refine gaussian_ext ι hι two_ne_zero ?_ ?_
    · rw [RingHom.map_det, RingHom.mapMatrix_apply, hX, hdet, map_one]
    · rw [RingHom.map_det, RingHom.mapMatrix_apply, hY, map_one, Matrix.det_transpose]
      have := congrArg Matrix.det (show (X⁻¹ : GL (Fin n) K).val * X.val = 1 by
        rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
      rw [Matrix.det_mul, hdet, mul_one, Matrix.det_one] at this
      exact this

end UnitaryPhi

/-! ### `U(n)` and `SU(n)` are reductive -/

section Reductive

variable {n : ℕ}

theorem exists_sqrt_neg_one (K : Type*) [Field K] [IsAlgClosed K] : ∃ ι : K, ι * ι = -1 := by
  obtain ⟨z, hz⟩ := IsAlgClosed.isSquare (-1 : K)
  exact ⟨z, hz.symm⟩

/-- The unitary group `U(n)` is reductive: over an algebraically closed field `K` containing `ℝ`,
its points form a group isomorphic to `GL_n(K)` by `g ↦ A + ιB`, which acts irreducibly on `Kⁿ`, so
by Kolchin's theorem every unipotent normal subgroup is trivial. -/
theorem isReductiveAlgGroup_unitary : IsReductiveAlgGroup (unitary.{0} n) := by
  intro K _ _ _ H hN _ _ hU
  have : CharZero K := (RingHom.charZero_iff (algebraMap ℝ K).injective).mp inferInstance
  obtain ⟨ι, hι⟩ := exists_sqrt_neg_one K
  have hle : ∀ h ∈ H.points K, h ∈ (unitary.{0} n).points K := fun h hh =>
    (mem_points_baseChange _ K h).mp ((hN K).1 hh)
  let H' : Subgroup ((unitary.{0} n).points K) := (H.points K).subgroupOf _
  have key := map_eq_one_of_normal_unipotent (unitaryPhi ι hι) H'
    (fun g h hh => by
      change ((g * h * g⁻¹ : (unitary.{0} n).points K) : GL (Fin (n + n)) K) ∈ H.points K
      exact (hN K).2 g ((mem_points_baseChange _ K _).mpr g.property) h hh)
    (fun h hh => by
      rw [unitaryPhi_val, ← unitaryPhiMatrix_one ι hι, ← unitaryPhiMatrix_sub]
      obtain ⟨k, hk⟩ := hU K (h : GL (Fin (n + n)) K) hh
      refine ⟨k, ?_⟩
      have hc : ((h : GL (Fin (n + n)) K).val - 1) * complexStructure n K =
          complexStructure n K * ((h : GL (Fin (n + n)) K).val - 1) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          ((mem_points_unitary K _).mp h.property).2]
      have hpow : ∀ m : ℕ, unitaryPhiMatrix ι hι (((h : GL (Fin (n + n)) K).val - 1) ^ m) =
          unitaryPhiMatrix ι hι ((h : GL (Fin (n + n)) K).val - 1) ^ m := by
        intro m
        induction m with
        | zero => simp [unitaryPhiMatrix_one]
        | succ m ih =>
          rw [pow_succ, pow_succ, unitaryPhiMatrix_mul ι hι _ _ ?_ hc, ih]
          clear ih
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, ihm, Matrix.mul_assoc]
      rw [← hpow, hk]
      ext i j
      simp [unitaryPhiMatrix, complexPart, gaussianEval_apply])
    (fun W hW => eq_bot_or_eq_top_of_transvections W fun i j hij v hv => by
      obtain ⟨g, hg, -⟩ := exists_unitaryPhi_eq ι hι (transvectionGL i j hij 1)
      have := hW g v hv
      rwa [hg] at this)
  refine eq_bot_iff.mpr fun h hh => Subgroup.mem_bot.mpr ?_
  have h1 := key ⟨h, hle h hh⟩ hh
  have := unitaryPhi_injective ι hι (h1.trans (map_one _).symm)
  exact congrArg Subtype.val this

/-- The special unitary group `SU(n)` is reductive: over an algebraically closed field `K`
containing `ℝ`, its points form a group isomorphic to `SL_n(K)` by `g ↦ A + ιB`, which acts
irreducibly on `Kⁿ`, so by Kolchin's theorem every unipotent normal subgroup is trivial. -/
theorem isReductiveAlgGroup_specialUnitary : IsReductiveAlgGroup (specialUnitary.{0} n) := by
  intro K _ _ _ H hN _ _ hU
  have : CharZero K := (RingHom.charZero_iff (algebraMap ℝ K).injective).mp inferInstance
  obtain ⟨ι, hι⟩ := exists_sqrt_neg_one K
  have hSU : (specialUnitary.{0} n).points K ≤ (unitary.{0} n).points K := fun g hg =>
    ((mem_points_specialUnitary K g).mp hg).1
  let ρ := (unitaryPhi ι hι).comp (Subgroup.inclusion hSU)
  have hle : ∀ h ∈ H.points K, h ∈ (specialUnitary.{0} n).points K := fun h hh =>
    (mem_points_baseChange _ K h).mp ((hN K).1 hh)
  let H' : Subgroup ((specialUnitary.{0} n).points K) := (H.points K).subgroupOf _
  have key := map_eq_one_of_normal_unipotent ρ H'
    (fun g h hh => by
      change ((g * h * g⁻¹ : (specialUnitary.{0} n).points K) : GL (Fin (n + n)) K) ∈ H.points K
      exact (hN K).2 g ((mem_points_baseChange _ K _).mpr g.property) h hh)
    (fun h hh => by
      change IsNilpotent (unitaryPhiMatrix ι hι (h : GL (Fin (n + n)) K).val - 1)
      rw [← unitaryPhiMatrix_one ι hι, ← unitaryPhiMatrix_sub]
      obtain ⟨k, hk⟩ := hU K (h : GL (Fin (n + n)) K) hh
      refine ⟨k, ?_⟩
      have hc : ((h : GL (Fin (n + n)) K).val - 1) * complexStructure n K =
          complexStructure n K * ((h : GL (Fin (n + n)) K).val - 1) := by
        rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
          ((mem_points_unitary K _).mp (hSU h.property)).2]
      have hpow : ∀ m : ℕ, unitaryPhiMatrix ι hι (((h : GL (Fin (n + n)) K).val - 1) ^ m) =
          unitaryPhiMatrix ι hι ((h : GL (Fin (n + n)) K).val - 1) ^ m := by
        intro m
        induction m with
        | zero => simp [unitaryPhiMatrix_one]
        | succ m ih =>
          rw [pow_succ, pow_succ, unitaryPhiMatrix_mul ι hι _ _ ?_ hc, ih]
          clear ih
          induction m with
          | zero => simp
          | succ m ihm =>
            rw [pow_succ, Matrix.mul_assoc, hc, ← Matrix.mul_assoc, ihm, Matrix.mul_assoc]
      rw [← hpow, hk]
      ext i j
      simp [unitaryPhiMatrix, complexPart, gaussianEval_apply])
    (fun W hW => eq_bot_or_eq_top_of_transvections W fun i j hij v hv => by
      obtain ⟨g, hg, hdet⟩ := exists_unitaryPhi_eq ι hι (transvectionGL i j hij 1)
      have hgSU : (g : GL (Fin (n + n)) K) ∈ (specialUnitary.{0} n).points K :=
        (mem_points_specialUnitary K _).mpr ⟨g.property, hdet (Matrix.det_transvection_of_ne _ _ hij 1)⟩
      have := hW ⟨g, hgSU⟩ v hv
      have e : ρ ⟨g, hgSU⟩ = unitaryPhi ι hι g := rfl
      rwa [e, hg] at this)
  refine eq_bot_iff.mpr fun h hh => Subgroup.mem_bot.mpr ?_
  have h1 : unitaryPhi ι hι ⟨h, hSU (hle h hh)⟩ = 1 := key ⟨h, hle h hh⟩ hh
  have := unitaryPhi_injective ι hι (h1.trans (map_one _).symm)
  exact congrArg Subtype.val this

end Reductive

end Catalogue.Properties
