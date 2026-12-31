import Catalogue.ProjectiveLinearGroups
import Catalogue.Properties.Support.UnprovedFoundations
import Mathlib.LinearAlgebra.Center
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/-! The projective linear group `PGL_n` over a field is reductive (record O000852).

* `trace_toProjectiveLinear`: conjugation by `g` acts on `M_n` with trace `tr(g) tr(g⁻¹)`.
* `exists_eq_smul_one`: over an infinite field, an invertible matrix `a` such that every
  commutator `g = x a x⁻¹ a⁻¹` has `tr(g) tr(g⁻¹) = n²` is scalar. For a transvection
  `x = 1 + s v wᵀ` with `w · v = 0` both traces are `n - s² (w · av)(w · a⁻¹v)`, so the product
  `(w · av)(w · a⁻¹v)` vanishes, and then every vector is an eigenvector of `a`.
* `isReductiveAlgGroup`: every unipotent normal subgroup of `PGL_n` over an algebraically closed
  field has only the identity as a point, since conjugating its points by the images of
  transvections gives unipotent commutators. -/

namespace Catalogue.Properties.ProjectiveLinearReductive

open OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup Matrix

universe u

section Trace

variable {S : Type*} [CommRing S] {n : ℕ}

/-- Let `g` be an invertible matrix. Then the matrix `g ⊗ (g⁻¹)ᵀ` of conjugation by `g` on `M_n` has
trace `tr(g) tr(g⁻¹)`. -/
theorem trace_toProjectiveLinear (R : Type*) [CommRing R] [Algebra R S] (g : GL (Fin n) S) :
    ((toProjectiveLinear R n S g : GL (Fin (n * n)) S) : Matrix (Fin (n * n)) (Fin (n * n)) S).trace =
      (g : Matrix (Fin n) (Fin n) S).trace * ((g⁻¹ : GL (Fin n) S) : Matrix (Fin n) (Fin n) S).trace := by
  rw [Matrix.trace, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp only [Matrix.diag_apply]
  simp only [toProjectiveLinear_apply, Matrix.trace, Matrix.diag_apply, Finset.sum_mul_sum]

/-- A unipotent matrix of size `N` over a field has trace `N`. -/
theorem trace_eq_of_isNilpotent_sub_one {K : Type*} [Field K] {N : ℕ}
    {M : Matrix (Fin N) (Fin N) K} (h : IsNilpotent (M - 1)) : M.trace = N := by
  have h0 := (Matrix.isNilpotent_trace_of_isNilpotent h).eq_zero
  rw [Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin, sub_eq_zero] at h0
  exact h0

end Trace

section Key

variable {K : Type*} [Field K] {n : ℕ}

/-- Let `E = v wᵀ`. Then `E X E Y` has trace `(w · Xv)(w · Yv)`. -/
theorem trace_vecMulVec_mul_vecMulVec_mul (v w : Fin n → K) (X Y : Matrix (Fin n) (Fin n) K) :
    (vecMulVec v w * X * vecMulVec v w * Y).trace = (w ⬝ᵥ (X *ᵥ v)) * (w ⬝ᵥ (Y *ᵥ v)) := by
  rw [vecMulVec_mul, vecMulVec_mul_vecMulVec, vecMulVec_mul, trace_vecMulVec, smul_vecMul,
    dotProduct_smul, smul_eq_mul, ← dotProduct_mulVec, dotProduct_comm v, ← dotProduct_mulVec,
    mul_comm]

/-- The transvection `1 + s v wᵀ` for `w · v = 0`, with inverse `1 - s v wᵀ`. -/
def transvectionOf (v w : Fin n → K) (hvw : w ⬝ᵥ v = 0) (s : K) : GL (Fin n) K where
  val := 1 + s • vecMulVec v w
  inv := 1 - s • vecMulVec v w
  val_inv := by
    rw [add_mul, one_mul, mul_sub, mul_one, smul_mul_smul, vecMulVec_mul_vecMulVec, hvw, zero_smul,
      vecMulVec_zero, smul_zero, sub_zero, sub_add_cancel]
  inv_val := by
    rw [sub_mul, one_mul, mul_add, mul_one, smul_mul_smul, vecMulVec_mul_vecMulVec, hvw, zero_smul,
      vecMulVec_zero, smul_zero, add_zero, add_sub_cancel_right]

/-- For the transvection `τ = 1 + s v wᵀ` with `w · v = 0` and an invertible `a`, the commutator
`τ a τ⁻¹ a⁻¹` has trace `n - s² (w · av)(w · a⁻¹v)`. -/
theorem trace_commutator (v w : Fin n → K) (hvw : w ⬝ᵥ v = 0) (s : K) (a : GL (Fin n) K) :
    ((transvectionOf v w hvw s * a * (transvectionOf v w hvw s)⁻¹ * a⁻¹ : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K).trace =
      n - s ^ 2 * ((w ⬝ᵥ ((a : Matrix (Fin n) (Fin n) K) *ᵥ v)) *
        (w ⬝ᵥ (((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v))) := by
  set A : Matrix (Fin n) (Fin n) K := ↑a
  set B : Matrix (Fin n) (Fin n) K := ↑(a⁻¹ : GL (Fin n) K)
  set E := vecMulVec v w
  have hAB : A * B = 1 := a.mul_inv
  have hE : E.trace = 0 := by rw [trace_vecMulVec, dotProduct_comm, hvw]
  have hval : ((transvectionOf v w hvw s * a * (transvectionOf v w hvw s)⁻¹ * a⁻¹ : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K) = 1 + s • E - s • (A * E * B) - s ^ 2 • (E * A * E * B) := by
    change (1 + s • E) * A * (1 - s • E) * B = _
    calc (1 + s • E) * A * (1 - s • E) * B = (1 + s • E) * (A * B - s • (A * (E * B))) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
            Matrix.mul_smul, Matrix.smul_mul]
      _ = (1 + s • E) * (1 - s • (A * (E * B))) := by rw [hAB]
      _ = _ := by
          simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_assoc]
          module
  have hBA : B * A = 1 := a.inv_mul
  have h1 : (A * E * B).trace = 0 := by rw [trace_mul_cycle, hBA, Matrix.one_mul, hE]
  rw [hval, trace_sub, trace_sub, trace_add, trace_smul, trace_smul, trace_smul, trace_one,
    Fintype.card_fin, hE, h1, trace_vecMulVec_mul_vecMulVec_mul]
  simp

/-- The inverse of the transvection `1 + s v wᵀ` is the transvection `1 - s v wᵀ`. -/
theorem transvectionOf_inv (v w : Fin n → K) (hvw : w ⬝ᵥ v = 0) (s : K) :
    (transvectionOf v w hvw s)⁻¹ = transvectionOf v w hvw (-s) :=
  Units.ext (by simp [transvectionOf, sub_eq_add_neg])

/-- For the transvection `τ = 1 + s v wᵀ` with `w · v = 0` and an invertible `a`, the inverse
`a τ a⁻¹ τ⁻¹` of the commutator `τ a τ⁻¹ a⁻¹` has trace `n - s² (w · av)(w · a⁻¹v)`. -/
theorem trace_commutator_inv (v w : Fin n → K) (hvw : w ⬝ᵥ v = 0) (s : K) (a : GL (Fin n) K) :
    (((transvectionOf v w hvw s * a * (transvectionOf v w hvw s)⁻¹ * a⁻¹)⁻¹ : GL (Fin n) K) :
      Matrix (Fin n) (Fin n) K).trace =
      n - s ^ 2 * ((w ⬝ᵥ ((a : Matrix (Fin n) (Fin n) K) *ᵥ v)) *
        (w ⬝ᵥ (((a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) *ᵥ v))) := by
  have hτi : (transvectionOf v w hvw s)⁻¹ = transvectionOf v w hvw (-s) := transvectionOf_inv ..
  have hτ : transvectionOf v w hvw s = (transvectionOf v w hvw (-s))⁻¹ := by
    rw [transvectionOf_inv, neg_neg]
  have e : (transvectionOf v w hvw s * a * (transvectionOf v w hvw s)⁻¹ * a⁻¹)⁻¹ =
      (a * transvectionOf v w hvw s * a⁻¹) * (transvectionOf v w hvw s)⁻¹ := by group
  have e' : (transvectionOf v w hvw s)⁻¹ * (a * transvectionOf v w hvw s * a⁻¹) =
      transvectionOf v w hvw (-s) * a * (transvectionOf v w hvw (-s))⁻¹ * a⁻¹ := by
    rw [hτi]
    nth_rewrite 1 [hτ]
    group
  rw [e, Units.val_mul, trace_mul_comm, ← Units.val_mul, e', trace_commutator, neg_sq]

/-- Let `u` lie outside the line through `v` in `Kⁿ`. Then some `w` has `w · v = 0` and
`w · u ≠ 0`. -/
theorem exists_dotProduct_eq_zero_ne_zero {u v : Fin n → K} (hu : u ∉ K ∙ v) :
    ∃ w : Fin n → K, w ⬝ᵥ v = 0 ∧ w ⬝ᵥ u ≠ 0 := by
  obtain ⟨f, hfu, hf⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hu inferInstance
  have hf' : ∀ x, f x = (fun i => f fun j => if i = j then 1 else 0) ⬝ᵥ x := fun x => by
    rw [LinearMap.pi_apply_eq_sum_univ f x, dotProduct]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]
  refine ⟨_, ?_, by rwa [← hf']⟩
  rw [← hf']
  have : f v ∈ (K ∙ v).map f := Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self v)
  rwa [hf, Submodule.mem_bot] at this

/-- Let `K` be an infinite field, and let `a ∈ GL_n(K)` be such that for every `x ∈ GL_n(K)` the
commutator `g = x a x⁻¹ a⁻¹` satisfies `tr(g) tr(g⁻¹) = n²`. Then `a` is a scalar matrix. -/
theorem exists_eq_smul_one [Infinite K] (a : GL (Fin n) K)
    (h : ∀ x : GL (Fin n) K, ((x * a * x⁻¹ * a⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).trace *
      (((x * a * x⁻¹ * a⁻¹)⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).trace = n * n) :
    ∃ c : K, (a : Matrix (Fin n) (Fin n) K) = c • 1 := by
  set A : Matrix (Fin n) (Fin n) K := ↑a
  set B : Matrix (Fin n) (Fin n) K := ↑(a⁻¹ : GL (Fin n) K)
  have hAB : A * B = 1 := a.mul_inv
  -- the products `(w · Av)(w · Bv)` vanish for `w · v = 0`
  have hc0 : ∀ v w : Fin n → K, w ⬝ᵥ v = 0 → (w ⬝ᵥ (A *ᵥ v)) * (w ⬝ᵥ (B *ᵥ v)) = 0 := by
    intro v w hvw
    set c := (w ⬝ᵥ (A *ᵥ v)) * (w ⬝ᵥ (B *ᵥ v))
    have hs : ∀ s : K, (n - s ^ 2 * c) * (n - s ^ 2 * c) = n * n := fun s => by
      have := h (transvectionOf v w hvw s)
      rwa [trace_commutator, trace_commutator_inv] at this
    let p : Polynomial K := Polynomial.C (c ^ 2) * Polynomial.X ^ 4 -
      Polynomial.C (2 * n * c) * Polynomial.X ^ 2
    have hp : p = 0 := Polynomial.funext fun s => by
      simp only [p, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_zero]
      linear_combination hs s
    have h4 := congrArg (fun q : Polynomial K => q.coeff 4) hp
    simp only [p, Polynomial.coeff_sub, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at h4
    norm_num at h4
    exact h4
  -- every vector is an eigenvector of `a`
  have hcol : ∀ v, ¬ LinearIndependent K ![v, Matrix.toLin' A v] := by
    intro v hli
    rw [Matrix.toLin'_apply] at hli
    have hpair := LinearIndependent.pair_iff.mp hli
    have hu : A *ᵥ v ∉ K ∙ v := fun hmem => by
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
      have := (hpair t (-1) (by rw [ht, neg_one_smul, add_neg_cancel])).2
      exact one_ne_zero (neg_eq_zero.mp this)
    have hu' : B *ᵥ v ∉ K ∙ v := fun hmem => by
      obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp hmem
      have hv : A *ᵥ (B *ᵥ v) = v := by rw [Matrix.mulVec_mulVec, hAB, Matrix.one_mulVec]
      rw [← ht, Matrix.mulVec_smul] at hv
      have := (hpair 1 (-t) (by rw [neg_smul, one_smul, hv, add_neg_cancel])).1
      exact one_ne_zero this
    obtain ⟨w₁, hw₁v, hw₁u⟩ := exists_dotProduct_eq_zero_ne_zero hu
    obtain ⟨w₂, hw₂v, hw₂u⟩ := exists_dotProduct_eq_zero_ne_zero hu'
    have h₁ := (mul_eq_zero.mp (hc0 v w₁ hw₁v)).resolve_left hw₁u
    have h₂ := (mul_eq_zero.mp (hc0 v w₂ hw₂v)).resolve_right hw₂u
    have h₃ := hc0 v (w₁ + w₂) (by rw [add_dotProduct, hw₁v, hw₂v, add_zero])
    rw [add_dotProduct, add_dotProduct, h₁, h₂, add_zero, zero_add] at h₃
    exact mul_ne_zero hw₁u hw₂u h₃
  obtain ⟨c, hc⟩ := LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent hcol
  refine ⟨c, Matrix.toLin'.injective ?_⟩
  rw [hc, map_smul, Matrix.toLin'_one]
  rfl

end Key

/-! ### The claim -/

/-- Let `F` be a field. Then the projective linear group `PGL_n` over `F` is reductive. Over an
algebraically closed field `K ⊇ F`, every point `h` of a unipotent normal subgroup `H` of
`PGL_{n,K}` is conjugation by some `a ∈ GL_n(K)` (Skolem–Noether); for every transvection
`τ = 1 + s v wᵀ` the commutator of `τ` and `h` lies in `H`, so its matrix `g ⊗ (g⁻¹)ᵀ`,
`g = τ a τ⁻¹ a⁻¹`, is unipotent and `tr(g) tr(g⁻¹) = (n - s² (w · av)(w · a⁻¹v))² = n²` for all
`s`; hence `(w · av)(w · a⁻¹v) = 0` whenever `w · v = 0`, every vector is an eigenvector of `a`,
`a` is scalar, and `h = 1`. -/
theorem isReductiveAlgGroup (n : ℕ) (F : Type u) [Field F] :
    IsReductiveAlgGroup (ProjectiveLinearGroups.{u, u} n F) := by
  intro K _ _ _ H hN _ _ hU
  rw [eq_bot_iff]
  intro h hh
  rw [Subgroup.mem_bot]
  obtain ⟨hle, hnorm⟩ := hN K
  have hmemG : ∀ g : GL (Fin (n * n)) K, g ∈ ((ProjectiveLinearGroups.{u, u} n F).baseChange K).points K ↔
      g ∈ (projectiveLinear.{u, u} F n).points K := fun g =>
    MatrixAlgGroup.mem_points_baseChange _ K g
  obtain ⟨a, ha⟩ := toProjectiveLinear_surjective F n K ⟨h, (hmemG h).mp (hle hh)⟩
  have ha' : (toProjectiveLinear F n K a : GL (Fin (n * n)) K) = h := congrArg Subtype.val ha
  obtain ⟨c, hc⟩ := exists_eq_smul_one a fun x => by
    let X : GL (Fin (n * n)) K := toProjectiveLinear F n K x
    have hX : X ∈ ((ProjectiveLinearGroups.{u, u} n F).baseChange K).points K :=
      (hmemG X).mpr (toProjectiveLinear F n K x).property
    have hmem : X * h * X⁻¹ * h⁻¹ ∈ H.points K :=
      Subgroup.mul_mem _ (hnorm X hX h hh) (Subgroup.inv_mem _ hh)
    have hnil := hU K _ hmem
    have he : X * h * X⁻¹ * h⁻¹ =
        (toProjectiveLinear F n K (x * a * x⁻¹ * a⁻¹) : GL (Fin (n * n)) K) := by
      simp only [map_mul, map_inv, Subgroup.coe_mul, Subgroup.coe_inv, X, ha']
    rw [he] at hnil
    have ht := trace_eq_of_isNilpotent_sub_one hnil
    rw [trace_toProjectiveLinear] at ht
    rw [ht]
    push_cast
    ring
  have hcen : a ∈ Subgroup.center (GL (Fin n) K) := by
    rw [GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
    exact ⟨c, by rw [hc, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]⟩
  rw [← ker_toProjectiveLinear F n K, MonoidHom.mem_ker] at hcen
  rw [← ha', hcen]
  rfl

end Catalogue.Properties.ProjectiveLinearReductive
