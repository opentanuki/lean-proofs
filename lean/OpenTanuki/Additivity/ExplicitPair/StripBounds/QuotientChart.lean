import OpenTanuki.Additivity.ExplicitPair.StripBounds.ImageRecurrence
import OpenTanuki.Additivity.ExplicitPair.StripBounds.ShiftedTest

/-!
# Strip bounds: quotient charts

Let `F` be a field containing `ℚ`, let `L` be an `n × n` matrix over `F` of rank `p`, and put
`f := n - p`. A quotient chart of `L` consists of a `p × n` matrix `B` over `ℚ` such that `B L`
has rank `p`, an `f × n` matrix `A` over `ℚ` such that the rows of `A` and `B` together are
linearly independent, and an `f × p` matrix `H` over `F` with `A L = H B L`
(`exists_quotientChart`). The rows of the quotient map `Ψ := A - H B` then annihilate the image
`E` of `L` (`quotientMap_mul_eq_zero`), they are linearly independent (`le_rank_quotientMap`), and
a vector `v` with `Ψ v = 0` lies in `E`. In the coordinates `(A v, B v)` the space `E` is the graph
of `H`, so `Ψ v = A v - H B v` is a rational projection of `v` corrected by `p` coordinates.

The quotient with `s ≤ p` restored directions (`partialQuotient`) has the rows of `A - H K_s B`,
where `K_s` keeps the coordinates `t ≥ s` of `F^p`, followed by the first `s` rows of `B`. Its rows
are linearly independent (`le_rank_partialQuotient`), and its kernel is the subspace of `E` killed
by the first `s` rows of `B` (`stackRows_mulVec_eq_zero_of_partialQuotient`).

The module also provides three general tools.

* Rational linear images of algebraically independent elements by a matrix with a right inverse
  are algebraically independent (`algebraicIndependent_sum_mul_of_mul_eq_one`), also termwise
  (`algebraicIndependent_termwise`).
* Two matrices of full row rank whose kernels are nested differ by an invertible factor
  (`exists_isUnit_mul_eq`). Hence a box of retained coordinates of a projected space has the
  dimension of the space projected by any matrix with the same kernel
  (`finrank_map_transformLin_le_box`).
* The tangent space at `∑_h u_{0h} ⊗ u_{1h} ⊗ u_{2h}`, with `u_{ih} = Q_i (x_{ih} + L_i y_{ih})`,
  lies in the image of the frozen derivative of the modified sum under `Q_0 ⊗ Q_1 ⊗ Q_2`, as soon as
  at most one `Q_i L_i` is nonzero (`cpTangent_le_map_frozenSpan`).
-/

namespace OpenTanuki.Additivity.ExplicitPair.StripBound

open Matrix Module OpenTanuki OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-! ## Linear images of independent elements -/

section Independence

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A]

/-- Linear images of algebraically independent elements. Let `v_k`, `k ∈ κ`, be algebraically
independent over `K`, and let `T` be a matrix over `K` with a right inverse `S`. Then the elements
`∑_k T_{ik} v_k`, `i ∈ ι`, are algebraically independent over `K`. -/
theorem algebraicIndependent_sum_mul_of_mul_eq_one {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {v : κ → A} (hv : AlgebraicIndependent K v) (T : Matrix ι κ K)
    (S : Matrix κ ι K) (hTS : T * S = 1) :
    AlgebraicIndependent K fun i => ∑ k, algebraMap K A (T i k) * v k := by
  classical
  let φ : MvPolynomial ι K →ₐ[K] MvPolynomial κ K :=
    MvPolynomial.aeval fun i => ∑ k, MvPolynomial.C (T i k) * MvPolynomial.X k
  let ψ : MvPolynomial κ K →ₐ[K] MvPolynomial ι K :=
    MvPolynomial.aeval fun k => ∑ i, MvPolynomial.C (S k i) * MvPolynomial.X i
  have hψφ : ∀ i, ψ (φ (MvPolynomial.X i)) = MvPolynomial.X i := by
    intro i
    simp only [φ, ψ, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ i', ∑ k, MvPolynomial.C (T i k) * (MvPolynomial.C (S k i') * MvPolynomial.X i') =
        MvPolynomial.C ((T * S) i i') * (MvPolynomial.X i' : MvPolynomial ι K) := by
      intro i'
      rw [Matrix.mul_apply, map_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul, mul_assoc]
    simp_rw [this, hTS, Matrix.one_apply]
    simp
  have hcomp : ψ.comp φ = AlgHom.id K _ := MvPolynomial.algHom_ext fun i => hψφ i
  have hφ : Function.Injective φ := by
    intro a b hab
    have := congrArg ψ hab
    rwa [← AlgHom.comp_apply, ← AlgHom.comp_apply, hcomp] at this
  have heq : (MvPolynomial.aeval fun i => ∑ k, algebraMap K A (T i k) * v k) =
      (MvPolynomial.aeval v).comp φ := by
    refine MvPolynomial.algHom_ext fun i => ?_
    simp [φ, map_sum]
  rw [algebraicIndependent_iff_injective_aeval, heq]
  exact (algebraicIndependent_iff_injective_aeval.mp hv).comp hφ

/-- Termwise linear images of algebraically independent elements. Let `v_{h k}`, `h < q`,
`k ∈ κ`, be algebraically independent over `K`, and let `T` be a matrix over `K` with a right
inverse. Then the elements `∑_k T_{ik} v_{hk}`, over all `h < q` and `i ∈ ι`, are algebraically
independent over `K`. -/
theorem algebraicIndependent_termwise {q : ℕ} {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] {v : Fin q × κ → A} (hv : AlgebraicIndependent K v) (T : Matrix ι κ K)
    (S : Matrix κ ι K) (hTS : T * S = 1) :
    AlgebraicIndependent K fun c : Fin q × ι => ∑ k, algebraMap K A (T c.2 k) * v (c.1, k) := by
  classical
  let T' : Matrix (Fin q × ι) (Fin q × κ) K :=
    Matrix.of fun c d => if c.1 = d.1 then T c.2 d.2 else 0
  let S' : Matrix (Fin q × κ) (Fin q × ι) K :=
    Matrix.of fun d c => if d.1 = c.1 then S d.2 c.2 else 0
  have hT'S' : T' * S' = 1 := by
    ext ⟨h, i⟩ ⟨h', i'⟩
    simp only [Matrix.mul_apply, T', S', Matrix.of_apply, Fintype.sum_prod_type, ite_mul,
      zero_mul, mul_ite, mul_zero]
    rw [Finset.sum_eq_single h]
    · by_cases hh : h = h'
      · subst hh
        simp only [ite_true]
        rw [← Matrix.mul_apply, hTS]
        simp [Matrix.one_apply]
      · simp [hh, Prod.ext_iff]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have := algebraicIndependent_sum_mul_of_mul_eq_one hv T' S' hT'S'
  convert this using 1
  funext c
  rw [Fintype.sum_prod_type, Finset.sum_eq_single c.1]
  · simp [T']
  · intro b _ hb
    simp [T', Ne.symm hb]
  · simp

end Independence

/-! ## Right inverses and complements -/

section RightInverse

variable {K : Type*} [Field K]

/-- A matrix over a field with linearly independent rows has a right inverse. -/
theorem exists_mul_eq_one_of_linearIndependent {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (T : Matrix ι κ K) (hT : LinearIndependent K T.row) :
    ∃ S : Matrix κ ι K, T * S = 1 := by
  have hsurj : Function.Surjective T.mulVecLin :=
    Matrix.mulVec_surjective_iff_rank_eq_card.mpr hT.rank_matrix
  obtain ⟨g, hg⟩ :=
    T.mulVecLin.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hsurj)
  refine ⟨LinearMap.toMatrix' g, ?_⟩
  have h2 := congrArg LinearMap.toMatrix' hg
  rwa [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id, ← Matrix.toLin'_apply',
    LinearMap.toMatrix'_toLin'] at h2

end RightInverse

/-- A family of rational rows of full rank has a complement. Let `B` be a `p × n` matrix over `ℚ`
with linearly independent rows. Then there is an `(n - p) × n` matrix `A` over `ℚ` such that the
rows of `A` followed by those of `B` are linearly independent. Indeed, the rows of `A` can be
taken as a basis of the kernel of `B`; a vector `u` in the span of both the kernel and the rows of
`B` satisfies `u · u = 0`, hence `u = 0`. -/
theorem exists_rows_complement {p n : ℕ} (B : Matrix (Fin p) (Fin n) ℚ)
    (hB : LinearIndependent ℚ B.row) :
    ∃ A : Matrix (Fin (n - p)) (Fin n) ℚ, LinearIndependent ℚ (fromRows A B).row := by
  classical
  set Kr := LinearMap.ker B.mulVecLin with hKr
  have hrank : B.rank = p := by rw [hB.rank_matrix, Fintype.card_fin]
  have hK : finrank ℚ Kr = n - p := by
    have h1 : finrank ℚ (LinearMap.range B.mulVecLin) + finrank ℚ Kr = n := by
      simpa using LinearMap.finrank_range_add_finrank_ker B.mulVecLin
    have h2 : finrank ℚ (LinearMap.range B.mulVecLin) = p := hrank
    omega
  let b := Module.finBasisOfFinrankEq ℚ Kr hK
  refine ⟨Matrix.of fun t c => (b t : Fin n → ℚ) c, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hsplit : ∑ t, g (Sum.inl t) • (b t : Fin n → ℚ) + ∑ r, g (Sum.inr r) • B.row r = 0 := by
    rw [← hg, Fintype.sum_sum_type]
    rfl
  set u := ∑ t, g (Sum.inl t) • (b t : Fin n → ℚ) with hu_def
  have hu : B *ᵥ u = 0 := by
    have : u ∈ Kr := Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (b t).2
    simpa [Kr] using this
  have huB : ∀ r, u ⬝ᵥ B.row r = 0 := fun r => by
    rw [dotProduct_comm]
    exact congrFun hu r
  have huu : u ⬝ᵥ u = 0 := by
    have hneg : u = -∑ r, g (Sum.inr r) • B.row r := eq_neg_of_add_eq_zero_left hsplit
    calc u ⬝ᵥ u = u ⬝ᵥ (-∑ r, g (Sum.inr r) • B.row r) := by rw [← hneg]
      _ = 0 := by
        simp only [dotProduct_neg, dotProduct_sum, dotProduct_smul, huB, smul_zero,
          Finset.sum_const_zero, neg_zero]
  have hu0 : u = 0 := dotProduct_self_eq_zero.mp huu
  have hinl : ∀ t, g (Sum.inl t) = 0 := by
    have hli := b.linearIndependent
    rw [Fintype.linearIndependent_iff] at hli
    refine hli (fun t => g (Sum.inl t)) ?_
    apply Subtype.ext
    simp only [Submodule.coe_sum, Submodule.coe_smul, Submodule.coe_zero]
    exact hu0
  have hinr : ∀ r, g (Sum.inr r) = 0 := by
    rw [Fintype.linearIndependent_iff] at hB
    refine hB (fun r => g (Sum.inr r)) ?_
    rw [hu0, zero_add] at hsplit
    exact hsplit
  rintro (t | r)
  · exact hinl t
  · exact hinr r

/-! ## Quotient charts -/

section Chart

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- A rational matrix with linearly independent rows and as many rows as columns has a two-sided
inverse. -/
theorem exists_inverse_of_linearIndependent {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
    (M : Matrix ι (Fin n) ℚ) (hM : LinearIndependent ℚ M.row) (hcard : Fintype.card ι = n) :
    ∃ S : Matrix (Fin n) ι ℚ, M * S = 1 ∧ S * M = 1 := by
  obtain ⟨S, hS⟩ := exists_mul_eq_one_of_linearIndependent M hM
  exact ⟨S, hS, (Matrix.mul_eq_one_comm_of_equiv (Fintype.equivFinOfCardEq hcard)).mp hS⟩

/-- The image of a rational matrix in `F` keeps a two-sided inverse. -/
theorem map_mul_map_eq_one {ι κ : Type*} [Fintype κ] [DecidableEq ι] (M : Matrix ι κ ℚ)
    (S : Matrix κ ι ℚ) (h : M * S = 1) :
    M.map (algebraMap ℚ F) * S.map (algebraMap ℚ F) = 1 := by
  rw [← Matrix.map_mul, h, Matrix.map_one _ (map_zero _) (map_one _)]

omit [Algebra ℚ F] in
/-- If `L` and `B L` have the same rank, then `B L w = 0` implies `L w = 0`. -/
theorem mulVec_eq_zero_of_rank_le {m n : ℕ} (B : Matrix (Fin m) (Fin n) F)
    (L : Matrix (Fin n) (Fin n) F) (h : L.rank ≤ (B * L).rank) (w : Fin n → F)
    (hw : (B * L) *ᵥ w = 0) : L *ᵥ w = 0 := by
  have hle : LinearMap.ker L.mulVecLin ≤ LinearMap.ker (B * L).mulVecLin := by
    intro v hv
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero]
  have hfin : finrank F (LinearMap.ker (B * L).mulVecLin) ≤
      finrank F (LinearMap.ker L.mulVecLin) := by
    have h1 := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
    have h2 := LinearMap.finrank_range_add_finrank_ker (B * L).mulVecLin
    have e1 : finrank F (LinearMap.range L.mulVecLin) = L.rank := rfl
    have e2 : finrank F (LinearMap.range (B * L).mulVecLin) = (B * L).rank := rfl
    omega
  have heq := Submodule.eq_of_le_of_finrank_le hle hfin
  have hw' : w ∈ LinearMap.ker (B * L).mulVecLin := by simpa using hw
  rw [← heq] at hw'
  simpa using hw'

/-- The rows of a rational matrix are linearly independent over `ℚ` as soon as the rows of its
image in `F` times some matrix have full rank. -/
theorem linearIndependent_row_of_le_rank_map_mul {p n m : ℕ} (B : Matrix (Fin p) (Fin n) ℚ)
    (L : Matrix (Fin n) (Fin m) F) (h : p ≤ (B.map (algebraMap ℚ F) * L).rank) :
    LinearIndependent ℚ B.row := by
  have hF : LinearIndependent F (B.map (algebraMap ℚ F)).row :=
    linearIndependent_row_of_le_rank _ (h.trans (Matrix.rank_mul_le_left _ _))
  rw [Fintype.linearIndependent_iff] at hF ⊢
  intro g hg r
  have := hF (fun t => algebraMap ℚ F (g t)) (by
    funext c
    have := congrFun hg c
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, Pi.zero_apply] at this ⊢
    simp only [Matrix.map_apply, ← map_mul, ← map_sum, this, map_zero]) r
  exact (algebraMap ℚ F).injective (this.trans (map_zero _).symm)

/-- The quotient chart of a map. Let `L` be an `n × n` matrix over `F` of rank `p`, and let `B` be
a `p × n` matrix over `ℚ` such that `B L` has rank `p`. Then there are a matrix `A` over `ℚ` of
size `(n - p) × n` and a matrix `H` over `F` of size `(n - p) × p` with the following properties.
The rows of `A` and `B` together are linearly independent; `A L = H B L`, so that the rows of
`A - H B` annihilate the image of `L`; and every vector `v` with `A v = H B v` lies in the image of
`L`. -/
theorem exists_quotientChart {n p : ℕ} (L : Matrix (Fin n) (Fin n) F)
    (B : Matrix (Fin p) (Fin n) ℚ) (hLp : L.rank = p)
    (hBL : p ≤ (B.map (algebraMap ℚ F) * L).rank) :
    ∃ (A : Matrix (Fin (n - p)) (Fin n) ℚ) (H : Matrix (Fin (n - p)) (Fin p) F),
      LinearIndependent ℚ (fromRows A B).row ∧
      A.map (algebraMap ℚ F) * L = H * (B.map (algebraMap ℚ F) * L) ∧
      ∀ v : Fin n → F, A.map (algebraMap ℚ F) *ᵥ v = H *ᵥ (B.map (algebraMap ℚ F) *ᵥ v) →
        ∃ w, v = L *ᵥ w := by
  classical
  have hB := linearIndependent_row_of_le_rank_map_mul B L hBL
  obtain ⟨A, hA⟩ := exists_rows_complement B hB
  have hpn : p ≤ n := hLp ▸ L.rank_le_height
  obtain ⟨S, -, hSM⟩ := exists_inverse_of_linearIndependent (fromRows A B) hA (by simp; omega)
  obtain ⟨R, hR⟩ := exists_mul_eq_one (B.map (algebraMap ℚ F) * L) hBL
  set Bf := B.map (algebraMap ℚ F)
  set Af := A.map (algebraMap ℚ F)
  -- `L = L R B L`.
  have hLRBL : L * R * (Bf * L) = L := by
    have hcol : ∀ w : Fin n → F, L *ᵥ (w - R *ᵥ ((Bf * L) *ᵥ w)) = 0 := by
      intro w
      refine mulVec_eq_zero_of_rank_le Bf L (by rw [hLp]; exact hBL) _ ?_
      rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, hR, Matrix.one_mulVec, sub_self]
    ext i j
    have := congrFun (hcol (Pi.single j 1)) i
    simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Pi.sub_apply] at this
    simp [Matrix.col_apply] at this
    rw [Matrix.mul_assoc]
    exact (eq_of_sub_eq_zero this).symm
  refine ⟨A, Af * L * R, hA, ?_, ?_⟩
  · rw [show Af * L * R * (Bf * L) = Af * (L * R * (Bf * L)) by simp only [Matrix.mul_assoc],
      hLRBL]
  · intro v hv
    refine ⟨R *ᵥ (Bf *ᵥ v), ?_⟩
    set e := L *ᵥ (R *ᵥ (Bf *ᵥ v))
    have hBe : Bf *ᵥ e = Bf *ᵥ v := by
      simp only [e, Matrix.mulVec_mulVec]
      rw [show Bf * (L * R * Bf) = Bf * L * R * Bf by simp only [Matrix.mul_assoc], hR,
        Matrix.one_mul]
    have hAe : Af *ᵥ e = Af *ᵥ v := by
      rw [hv]
      simp only [e, Matrix.mulVec_mulVec, Matrix.mul_assoc]
    have hzero : (fromRows A B).map (algebraMap ℚ F) *ᵥ (v - e) = 0 := by
      rw [Matrix.fromRows_map, Matrix.fromRows_mulVec, Matrix.mulVec_sub, Matrix.mulVec_sub,
        hAe, hBe, sub_self, sub_self]
      funext t
      rcases t with t | t <;> rfl
    have hinv := map_mul_map_eq_one (F := F) S (fromRows A B) hSM
    have : v - e = 0 := by
      have := congrArg (fun u => S.map (algebraMap ℚ F) *ᵥ u) hzero
      simpa only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] using this
    exact (sub_eq_zero.mp this)

end Chart

/-! ## Quotients with restored directions -/

section Partial

variable {F : Type*} [Field F] [Algebra ℚ F]

/-- The coordinates `t ≥ s` of `Fin p`. -/
def highSet (p s : ℕ) : Finset (Fin p) := Finset.univ.filter fun t => s ≤ (t : ℕ)

/-- The quotient map of a chart: the rows of `A - H B`, for matrices `A` and `B` over `ℚ` and `H`
over `F`. -/
noncomputable def quotientMap {n p f : ℕ} (A : Matrix (Fin f) (Fin n) ℚ)
    (B : Matrix (Fin p) (Fin n) ℚ) (H : Matrix (Fin f) (Fin p) F) : Matrix (Fin f) (Fin n) F :=
  A.map (algebraMap ℚ F) - H * B.map (algebraMap ℚ F)

/-- The quotient of a chart with `s` restored directions. Its rows are those of `A - H K_s B`,
where `K_s` keeps the coordinates `t ≥ s` of `F^p`, followed by the first `s` rows of `B`. -/
noncomputable def partialQuotient {n p f : ℕ} (A : Matrix (Fin f) (Fin n) ℚ)
    (B : Matrix (Fin p) (Fin n) ℚ) (H : Matrix (Fin f) (Fin p) F) {s : ℕ} (hs : s ≤ p) :
    Matrix (Fin (f + s)) (Fin n) F :=
  stackRows (A.map (algebraMap ℚ F) - H * keep (highSet p s) * B.map (algebraMap ℚ F))
    ((B.submatrix (Fin.castLE hs) id).map (algebraMap ℚ F))

/-- The quotient map of a chart annihilates `L` when `A L = H B L`. -/
theorem quotientMap_mul_eq_zero {n p f : ℕ} {A : Matrix (Fin f) (Fin n) ℚ}
    {B : Matrix (Fin p) (Fin n) ℚ} {H : Matrix (Fin f) (Fin p) F} {L : Matrix (Fin n) (Fin n) F}
    (hAL : A.map (algebraMap ℚ F) * L = H * (B.map (algebraMap ℚ F) * L)) :
    quotientMap A B H * L = 0 := by
  rw [quotientMap, Matrix.sub_mul, hAL, Matrix.mul_assoc, sub_self]

/-- A row vector that kills the image in `F` of a rational matrix with a right inverse is zero. -/
theorem eq_zero_of_vecMul_map_eq_zero {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (M : Matrix ι κ ℚ) (S : Matrix κ ι ℚ) (hMS : M * S = 1) (w : ι → F)
    (hw : w ᵥ* M.map (algebraMap ℚ F) = 0) : w = 0 := by
  have h := map_mul_map_eq_one (F := F) M S hMS
  have := congrArg (fun u => u ᵥ* S.map (algebraMap ℚ F)) hw
  simpa only [Matrix.vecMul_vecMul, h, Matrix.vecMul_one, Matrix.zero_vecMul] using this

/-- The rows of the quotient map of a chart are linearly independent. -/
theorem le_rank_quotientMap {n p f : ℕ} {A : Matrix (Fin f) (Fin n) ℚ}
    {B : Matrix (Fin p) (Fin n) ℚ} (hAB : LinearIndependent ℚ (fromRows A B).row)
    (H : Matrix (Fin f) (Fin p) F) : f ≤ (quotientMap A B H).rank := by
  classical
  obtain ⟨S, hS⟩ := exists_mul_eq_one_of_linearIndependent _ hAB
  have hli : LinearIndependent F (quotientMap A B H).row := by
    rw [linearIndependent_row_iff]
    intro g hg
    have hw : Sum.elim g (-(g ᵥ* H)) ᵥ* (fromRows A B).map (algebraMap ℚ F) = 0 := by
      rw [Matrix.fromRows_map, Matrix.vecMul_fromRows]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.neg_vecMul]
      rw [quotientMap, Matrix.vecMul_sub] at hg
      rw [Matrix.vecMul_vecMul, ← sub_eq_add_neg]
      exact hg
    have := eq_zero_of_vecMul_map_eq_zero _ S hS _ hw
    funext r
    exact congrFun this (Sum.inl r)
  rw [hli.rank_matrix, Fintype.card_fin]

/-- The first `s` rows of `B` are `E B` for the matrix `E` of the first `s` unit rows. -/
theorem submatrix_castLE_eq_mul {p n s : ℕ} (hs : s ≤ p) (B : Matrix (Fin p) (Fin n) ℚ) :
    B.submatrix (Fin.castLE hs) id =
      (1 : Matrix (Fin p) (Fin p) ℚ).submatrix (Fin.castLE hs) id * B := by
  ext t c
  simp [Matrix.one_apply, Matrix.mul_apply]

/-- The rows of a partial quotient of a chart are linearly independent. -/
theorem le_rank_partialQuotient {n p f : ℕ} {A : Matrix (Fin f) (Fin n) ℚ}
    {B : Matrix (Fin p) (Fin n) ℚ} (hAB : LinearIndependent ℚ (fromRows A B).row)
    (H : Matrix (Fin f) (Fin p) F) {s : ℕ} (hs : s ≤ p) :
    f + s ≤ (partialQuotient A B H hs).rank := by
  classical
  obtain ⟨S, hS⟩ := exists_mul_eq_one_of_linearIndependent _ hAB
  set E : Matrix (Fin s) (Fin p) ℚ := (1 : Matrix (Fin p) (Fin p) ℚ).submatrix (Fin.castLE hs) id
  have hli : LinearIndependent F (partialQuotient A B H hs).row := by
    rw [linearIndependent_row_iff]
    intro g hg
    rw [partialQuotient, vecMul_stackRows, submatrix_castLE_eq_mul hs, Matrix.map_mul,
      Matrix.vecMul_sub] at hg
    set g₁ := g ∘ Fin.castAdd s
    set g₂ := g ∘ Fin.natAdd f
    have hw : Sum.elim g₁ (-(g₁ ᵥ* (H * keep (highSet p s))) + g₂ ᵥ* E.map (algebraMap ℚ F)) ᵥ*
        (fromRows A B).map (algebraMap ℚ F) = 0 := by
      rw [Matrix.fromRows_map, Matrix.vecMul_fromRows]
      simp only [Sum.elim_comp_inl, Sum.elim_comp_inr, Matrix.add_vecMul, Matrix.neg_vecMul,
        Matrix.vecMul_vecMul]
      rw [← hg]
      abel
    have hw0 := eq_zero_of_vecMul_map_eq_zero _ S hS _ hw
    have h1 : g₁ = 0 := by
      funext r
      exact congrFun hw0 (Sum.inl r)
    have h2 : g₂ ᵥ* E.map (algebraMap ℚ F) = 0 := by
      have := fun t => congrFun hw0 (Sum.inr t)
      funext t
      have ht := this t
      simp only [Sum.elim_inr, h1, Matrix.zero_vecMul, Pi.zero_apply, neg_zero, zero_add] at ht
      exact ht
    have h3 : g₂ = 0 := by
      funext t
      have := congrFun h2 (Fin.castLE hs t)
      simp [E, Matrix.vecMul, dotProduct, Matrix.one_apply, Fin.ext_iff] at this
      rw [Finset.sum_eq_single t (fun b _ hb => by simp [Fin.val_ne_of_ne hb]) (by simp)] at this
      simpa using this
    funext r
    refine Fin.addCases (fun r => ?_) (fun t => ?_) r
    · exact congrFun h1 r
    · exact congrFun h3 t
  rw [hli.rank_matrix, Fintype.card_fin]

/-- The kernel of a partial quotient of a chart. Let `A`, `B`, `H` be a chart of `L` as in
`exists_quotientChart`, with `B` the first `p` rows of `Γ`, and let `Φ` annihilate `L`. Then every
vector killed by the partial quotient with `s` restored directions is killed by `Φ` and by the
first `s` rows of `Γ`. -/
theorem stackRows_mulVec_eq_zero_of_partialQuotient {n p f m : ℕ} {A : Matrix (Fin f) (Fin n) ℚ}
    {Γ : Matrix (Fin n) (Fin n) ℚ} (hp : p ≤ n) {H : Matrix (Fin f) (Fin p) F}
    {L : Matrix (Fin n) (Fin n) F}
    (hker : ∀ v : Fin n → F, A.map (algebraMap ℚ F) *ᵥ v =
      H *ᵥ ((Γ.submatrix (Fin.castLE hp) id).map (algebraMap ℚ F) *ᵥ v) → ∃ w, v = L *ᵥ w)
    (Φ : Matrix (Fin m) (Fin n) F) (hΦL : Φ * L = 0) {s : ℕ} (hs : s ≤ p) (v : Fin n → F)
    (hv : partialQuotient A (Γ.submatrix (Fin.castLE hp) id) H hs *ᵥ v = 0) :
    stackRows Φ ((Γ.map (algebraMap ℚ F)).submatrix (Fin.castLE (hs.trans hp)) id) *ᵥ v = 0 := by
  classical
  set B := Γ.submatrix (Fin.castLE hp) id
  rw [partialQuotient, stackRows_mulVec] at hv
  have hv1 : (A.map (algebraMap ℚ F) - H * keep (highSet p s) * B.map (algebraMap ℚ F)) *ᵥ v =
      0 := by
    funext r
    have := congrFun hv (Fin.castAdd s r)
    rwa [Fin.append_left] at this
  have hv2 : (B.submatrix (Fin.castLE hs) id).map (algebraMap ℚ F) *ᵥ v = 0 := by
    funext t
    have := congrFun hv (Fin.natAdd f t)
    rwa [Fin.append_right] at this
  have hG : (Γ.map (algebraMap ℚ F)).submatrix (Fin.castLE (hs.trans hp)) id *ᵥ v = 0 := by
    rw [← hv2]
    rfl
  have hK : keep (highSet p s) *ᵥ (B.map (algebraMap ℚ F) *ᵥ v) = B.map (algebraMap ℚ F) *ᵥ v := by
    funext t
    rw [keep_mulVec]
    simp only [mask, highSet, Finset.mem_filter, Finset.mem_univ, true_and]
    split_ifs with ht
    · rfl
    · push Not at ht
      have := congrFun hv2 ⟨t, ht⟩
      rw [Pi.zero_apply] at this
      rw [← this]
      rfl
  obtain ⟨w, rfl⟩ := hker v (by
    rw [Matrix.sub_mulVec, sub_eq_zero, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hK]
      at hv1
    exact hv1)
  rw [stackRows_mulVec, Matrix.mulVec_mulVec, hΦL, Matrix.zero_mulVec, hG]
  funext r
  refine Fin.addCases (fun r => ?_) (fun t => ?_) r <;> simp

/-- The kernel of the quotient map of a chart is the image of `L`. -/
theorem mulVec_eq_zero_of_quotientMap {n p f m : ℕ} {A : Matrix (Fin f) (Fin n) ℚ}
    {B : Matrix (Fin p) (Fin n) ℚ} {H : Matrix (Fin f) (Fin p) F} {L : Matrix (Fin n) (Fin n) F}
    (hker : ∀ v : Fin n → F, A.map (algebraMap ℚ F) *ᵥ v =
      H *ᵥ (B.map (algebraMap ℚ F) *ᵥ v) → ∃ w, v = L *ᵥ w)
    (Φ : Matrix (Fin m) (Fin n) F) (hΦL : Φ * L = 0) (v : Fin n → F)
    (hv : quotientMap A B H *ᵥ v = 0) : Φ *ᵥ v = 0 := by
  obtain ⟨w, rfl⟩ := hker v (by
    rw [quotientMap, Matrix.sub_mulVec, sub_eq_zero, ← Matrix.mulVec_mulVec] at hv
    exact hv)
  rw [Matrix.mulVec_mulVec, hΦL, Matrix.zero_mulVec]

end Partial

/-! ## Comparison of boxes -/

section Boxes

variable {F : Type*} [Field F]

/-- Two matrices of full row rank whose kernels are nested differ by an invertible factor. Let `P`
and `Z` be `m × n` matrices of rank `m` such that `P v = 0` implies `Z v = 0`. Then `Z = M P` for
an invertible `M`. -/
theorem exists_isUnit_mul_eq {m n : ℕ} (P Z : Matrix (Fin m) (Fin n) F) (hP : m ≤ P.rank)
    (hZ : m ≤ Z.rank) (hker : ∀ v, P *ᵥ v = 0 → Z *ᵥ v = 0) :
    ∃ M : Matrix (Fin m) (Fin m) F, IsUnit M ∧ Z = M * P := by
  obtain ⟨R, hR⟩ := exists_mul_eq_one P hP
  have hZRP : Z * R * P = Z := by
    have hPR : ∀ u, P *ᵥ (R *ᵥ u) = u := fun u => by
      rw [Matrix.mulVec_mulVec, hR, Matrix.one_mulVec]
    have hcol : ∀ v : Fin n → F, Z *ᵥ (v - R *ᵥ (P *ᵥ v)) = 0 := fun v => hker _ (by
      rw [Matrix.mulVec_sub, hPR, sub_self])
    ext i j
    have := congrFun (hcol (Pi.single j 1)) i
    simp only [Matrix.mulVec_sub, Matrix.mulVec_mulVec, Pi.sub_apply, Pi.zero_apply] at this
    simp [Matrix.col_apply] at this
    rw [Matrix.mul_assoc]
    exact (eq_of_sub_eq_zero this).symm
  refine ⟨Z * R, ?_, hZRP.symm⟩
  have hrank : m ≤ (Z * R).rank := by
    calc m ≤ Z.rank := hZ
      _ = (Z * R * P).rank := by rw [hZRP]
      _ ≤ (Z * R).rank := Matrix.rank_mul_le_left _ _
  rw [← Matrix.mulVec_surjective_iff_isUnit, Matrix.mulVec_surjective_iff_rank_eq_card,
    Fintype.card_fin]
  exact le_antisymm ((Z * R).rank_le_height) hrank

/-- Keeping the first `f + c` coordinates of `(Φ v, G v)` is the zero padding of
`(Φ v, G_{< c} v)`, where `G_{< c}` is the matrix of the first `c` rows of `G`. -/
theorem keep_mul_stackRows_eq {f N c : ℕ} (hc : c ≤ N) (Φ : Matrix (Fin f) (Fin N) F)
    (G : Matrix (Fin N) (Fin N) F) :
    keep (initial (f + N) (f + c)) * stackRows Φ G =
      Matrix.of (fun (r : Fin (f + N)) (t : Fin (f + c)) =>
        if (r : ℕ) = t then (1 : F) else 0) *
        stackRows Φ (G.submatrix (Fin.castLE hc) id) := by
  classical
  ext r j
  rw [keep, Matrix.diagonal_mul, Matrix.mul_apply]
  simp only [Matrix.of_apply, ite_mul, one_mul, zero_mul]
  have hentry : ∀ (r : Fin (f + N)) (hr : (r : ℕ) < f + c),
      stackRows Φ G r j = stackRows Φ (G.submatrix (Fin.castLE hc) id) ⟨r, hr⟩ j := by
    intro r
    refine Fin.addCases (fun r' hr => ?_) (fun t hr => ?_) r
    · have : (⟨(Fin.castAdd N r' : ℕ), hr⟩ : Fin (f + c)) = Fin.castAdd c r' := Fin.ext rfl
      rw [this, stackRows_castAdd, stackRows_castAdd]
    · have ht : (t : ℕ) < c := by simp at hr; omega
      have : (⟨(Fin.natAdd f t : ℕ), hr⟩ : Fin (f + c)) = Fin.natAdd f ⟨t, ht⟩ := Fin.ext rfl
      rw [this, stackRows_natAdd, stackRows_natAdd]
      rfl
  by_cases hr : (r : ℕ) < f + c
  · rw [Finset.sum_eq_single ⟨r, hr⟩]
    · simp only [initial, Finset.mem_filter, Finset.mem_univ, true_and, hr, ite_true]
      exact hentry r hr
    · intro b _ hb
      have : (r : ℕ) ≠ b := fun e => hb (Fin.ext e.symm)
      simp [this]
    · simp
  · have h1 : r ∉ initial (f + N) (f + c) := by simp [initial, hr]
    simp only [h1, ite_false]
    refine (Finset.sum_eq_zero fun b _ => ?_).symm
    have : (r : ℕ) ≠ b := fun e => hr (e ▸ b.2)
    simp [this]

/-- A box of a projected space bounds the space projected by a partial quotient. For each mode
`i`, let `Z_i` be the matrix with the rows of `Φ_i` followed by those of `G_i`, let `c_i ≤ N_i`,
and suppose that the rows of `Φ_i` followed by the first `c_i` rows of `G_i` are `M_i P_i` for an
invertible `M_i`. Then the image of every space `W` of tensors under `P_0 ⊗ P_1 ⊗ P_2` has
dimension at most that of the projection of `(Z_0 ⊗ Z_1 ⊗ Z_2) W` to the box of the first
`f_i + c_i` coordinates. -/
theorem finrank_map_transformLin_le_box {N₀ N₁ N₂ f₀ f₁ f₂ c₀ c₁ c₂ : ℕ}
    (W : Submodule F (Tensor N₀ N₁ N₂ F))
    (Φ₀ : Matrix (Fin f₀) (Fin N₀) F) (Φ₁ : Matrix (Fin f₁) (Fin N₁) F)
    (Φ₂ : Matrix (Fin f₂) (Fin N₂) F) (G₀ : Matrix (Fin N₀) (Fin N₀) F)
    (G₁ : Matrix (Fin N₁) (Fin N₁) F) (G₂ : Matrix (Fin N₂) (Fin N₂) F)
    (hc₀ : c₀ ≤ N₀) (hc₁ : c₁ ≤ N₁) (hc₂ : c₂ ≤ N₂)
    (P₀ : Matrix (Fin (f₀ + c₀)) (Fin N₀) F) (P₁ : Matrix (Fin (f₁ + c₁)) (Fin N₁) F)
    (P₂ : Matrix (Fin (f₂ + c₂)) (Fin N₂) F)
    (M₀ : Matrix (Fin (f₀ + c₀)) (Fin (f₀ + c₀)) F) (M₁ : Matrix (Fin (f₁ + c₁)) (Fin (f₁ + c₁)) F)
    (M₂ : Matrix (Fin (f₂ + c₂)) (Fin (f₂ + c₂)) F)
    (hM₀ : IsUnit M₀) (hM₁ : IsUnit M₁) (hM₂ : IsUnit M₂)
    (h₀ : stackRows Φ₀ (G₀.submatrix (Fin.castLE hc₀) id) = M₀ * P₀)
    (h₁ : stackRows Φ₁ (G₁.submatrix (Fin.castLE hc₁) id) = M₁ * P₁)
    (h₂ : stackRows Φ₂ (G₂.submatrix (Fin.castLE hc₂) id) = M₂ * P₂) :
    finrank F (W.map (transformLin P₀ P₁ P₂)) ≤
      finrank F ((W.map (transformLin (stackRows Φ₀ G₀) (stackRows Φ₁ G₁) (stackRows Φ₂ G₂))).map
        (boxMask (initial (f₀ + N₀) (f₀ + c₀)) (initial (f₁ + N₁) (f₁ + c₁))
          (initial (f₂ + N₂) (f₂ + c₂)))) := by
  classical
  let I : (f c N : ℕ) → Matrix (Fin (f + N)) (Fin (f + c)) F := fun f c N =>
    Matrix.of fun r t => if (r : ℕ) = t then (1 : F) else 0
  have hI : ∀ {f c N : ℕ}, c ≤ N → (I f c N)ᵀ * I f c N = 1 := by
    intro f c N hcN
    ext t t'
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, I, Matrix.of_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single ⟨t, by omega⟩]
    · simp [Matrix.one_apply, Fin.ext_iff]
    · intro b _ hb
      have : (b : ℕ) ≠ t := fun e => hb (Fin.ext e)
      simp [this]
    · simp
  have hcomp : (boxMask (initial (f₀ + N₀) (f₀ + c₀)) (initial (f₁ + N₁) (f₁ + c₁))
      (initial (f₂ + N₂) (f₂ + c₂))).comp
        (transformLin (stackRows Φ₀ G₀) (stackRows Φ₁ G₁) (stackRows Φ₂ G₂)) =
      (transformLin (I f₀ c₀ N₀ * M₀) (I f₁ c₁ N₁ * M₁) (I f₂ c₂ N₂ * M₂)).comp
        (transformLin P₀ P₁ P₂) := by
    refine LinearMap.ext fun T => ?_
    simp only [LinearMap.comp_apply, boxMask, transformLin_apply, Tensor.transform_transform]
    rw [keep_mul_stackRows_eq hc₀, keep_mul_stackRows_eq hc₁, keep_mul_stackRows_eq hc₂, h₀, h₁,
      h₂]
    simp only [I, Matrix.mul_assoc]
  have hinj : Function.Injective
      (transformLin (I f₀ c₀ N₀ * M₀) (I f₁ c₁ N₁ * M₁) (I f₂ c₂ N₂ * M₂)) := by
    intro T T' e
    have := congrArg (transformLin (M₀⁻¹ * (I f₀ c₀ N₀)ᵀ) (M₁⁻¹ * (I f₁ c₁ N₁)ᵀ)
      (M₂⁻¹ * (I f₂ c₂ N₂)ᵀ)) e
    have e₀ : M₀⁻¹ * (I f₀ c₀ N₀)ᵀ * (I f₀ c₀ N₀ * M₀) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (I f₀ c₀ N₀), hI hc₀, Matrix.one_mul,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM₀)]
    have e₁ : M₁⁻¹ * (I f₁ c₁ N₁)ᵀ * (I f₁ c₁ N₁ * M₁) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (I f₁ c₁ N₁), hI hc₁, Matrix.one_mul,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM₁)]
    have e₂ : M₂⁻¹ * (I f₂ c₂ N₂)ᵀ * (I f₂ c₂ N₂ * M₂) = 1 := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ (I f₂ c₂ N₂), hI hc₂, Matrix.one_mul,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hM₂)]
    simpa only [transformLin_apply, Tensor.transform_transform, e₀, e₁, e₂,
      Tensor.transform_one] using this
  rw [← Submodule.map_comp, hcomp, Submodule.map_comp]
  exact le_of_eq (LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ hinj _))

end Boxes

/-! ## Tangent spaces inside projected frozen derivatives -/

section Containment

variable {F : Type*} [Field F]

/-- Expanding a pure tensor with two sums, one of whose second summands vanishes. -/
theorem pure_add_add_mid_right {m₀ m₁ m₂ : ℕ} (a : Fin m₀ → F) (b b' : Fin m₁ → F)
    (c c' : Fin m₂ → F) (h : b' = 0 ∨ c' = 0) :
    Tensor.pure a (b + b') (c + c') =
      Tensor.pure a b c + Tensor.pure a b' c + Tensor.pure a b c' := by
  rcases h with rfl | rfl <;> funext i j k <;> simp [Tensor.pure] <;> ring

/-- Expanding a pure tensor with two sums, one of whose second summands vanishes. -/
theorem pure_add_add_left_right {m₀ m₁ m₂ : ℕ} (a a' : Fin m₀ → F) (b : Fin m₁ → F)
    (c c' : Fin m₂ → F) (h : a' = 0 ∨ c' = 0) :
    Tensor.pure (a + a') b (c + c') =
      Tensor.pure a b c + Tensor.pure a' b c + Tensor.pure a b c' := by
  rcases h with rfl | rfl <;> funext i j k <;> simp [Tensor.pure] <;> ring

/-- Expanding a pure tensor with two sums, one of whose second summands vanishes. -/
theorem pure_add_add_left_mid {m₀ m₁ m₂ : ℕ} (a a' : Fin m₀ → F) (b b' : Fin m₁ → F)
    (c : Fin m₂ → F) (h : a' = 0 ∨ b' = 0) :
    Tensor.pure (a + a') (b + b') c =
      Tensor.pure a b c + Tensor.pure a' b c + Tensor.pure a b' c := by
  rcases h with rfl | rfl <;> funext i j k <;> simp [Tensor.pure] <;> ring

/-- The tangent space at projected shifted factors lies in the projected frozen derivative. Let
`x_{ih}`, `y_{ih}` be vectors in `F^{n_i}` and `L_i` be `n_i × n_i` matrices, and let `Q_i` be
surjective matrices such that for every two modes `Q_i L_i = 0` or `Q_j L_j = 0`. Write
`u_{ih} = Q_i (x_{ih} + L_i y_{ih})`. Then the tangent space at `∑_h u_{0h} ⊗ u_{1h} ⊗ u_{2h}`
lies in the image of the span of the columns of `frozenFull` under `Q_0 ⊗ Q_1 ⊗ Q_2`. -/
theorem cpTangent_le_map_frozenSpan {n : Fin 3 → ℕ} {q m₀ m₁ m₂ : ℕ}
    (x y : (i : Fin 3) → Fin q → Vec (n i) F)
    (L : (i : Fin 3) → Matrix (Fin (n i)) (Fin (n i)) F)
    (Q₀ : Matrix (Fin m₀) (Fin (n 0)) F) (Q₁ : Matrix (Fin m₁) (Fin (n 1)) F)
    (Q₂ : Matrix (Fin m₂) (Fin (n 2)) F) (hQ₀ : Function.Surjective Q₀.mulVec)
    (hQ₁ : Function.Surjective Q₁.mulVec) (hQ₂ : Function.Surjective Q₂.mulVec)
    (h01 : Q₀ * L 0 = 0 ∨ Q₁ * L 1 = 0) (h02 : Q₀ * L 0 = 0 ∨ Q₂ * L 2 = 0)
    (h12 : Q₁ * L 1 = 0 ∨ Q₂ * L 2 = 0) :
    cpTangent (fun h => Q₀ *ᵥ (x 0 h + L 0 *ᵥ y 0 h)) (fun h => Q₁ *ᵥ (x 1 h + L 1 *ᵥ y 1 h))
        (fun h => Q₂ *ᵥ (x 2 h + L 2 *ᵥ y 2 h)) ≤
      (frozenSpan x y L).map (transformLin Q₀ Q₁ Q₂) := by
  have hz : ∀ {m k : ℕ} (Q : Matrix (Fin m) (Fin k) F) (M : Matrix (Fin k) (Fin k) F)
      (v : Fin k → F), Q * M = 0 → Q *ᵥ (M *ᵥ v) = 0 := fun Q M v h => by
    rw [Matrix.mulVec_mulVec, h, Matrix.zero_mulVec]
  rw [cpTangent, Submodule.span_le]
  rintro _ ((⟨⟨h, e⟩, rfl⟩ | ⟨⟨h, e⟩, rfl⟩) | ⟨⟨h, e⟩, rfl⟩)
  · obtain ⟨e', rfl⟩ := hQ₀ e
    refine ⟨_, pure_add_mem_frozenSpan₀ x y L h e', ?_⟩
    simp only [map_add, transformLin_apply, Tensor.transform_pure, Matrix.mulVec_add]
    rw [pure_add_add_mid_right _ _ _ _ _ (h12.imp (hz Q₁ _ _) (hz Q₂ _ _))]
  · obtain ⟨e', rfl⟩ := hQ₁ e
    refine ⟨_, pure_add_mem_frozenSpan₁ x y L h e', ?_⟩
    simp only [map_add, transformLin_apply, Tensor.transform_pure, Matrix.mulVec_add]
    rw [pure_add_add_left_right _ _ _ _ _ (h02.imp (hz Q₀ _ _) (hz Q₂ _ _))]
  · obtain ⟨e', rfl⟩ := hQ₂ e
    refine ⟨_, pure_add_mem_frozenSpan₂ x y L h e', ?_⟩
    simp only [map_add, transformLin_apply, Tensor.transform_pure, Matrix.mulVec_add]
    rw [pure_add_add_left_mid _ _ _ _ _ (h01.imp (hz Q₀ _ _) (hz Q₁ _ _))]

end Containment

end OpenTanuki.Additivity.ExplicitPair.StripBound
