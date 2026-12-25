import OpenTanuki.Algebra.RadixSubstitution
import OpenTanuki.Algebra.JacobianCriterion
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Maximal minors of solvable linear systems

Let `R` be a commutative ring contained in a field `K`, let `A` be a matrix with entries in `R`,
and let `b` be a vector with entries in `R`. Suppose that `A x = b` has a solution `x` with
entries in `K`. Let `r` be the rank of `A` over `K`. Choose `r` rows `I` and `r` columns `S` of
`A` such that the minor `Δ = det A_{I,S}` is nonzero, and write `A_S` for the submatrix of `A`
formed by the columns `S`. The columns `S` are linearly independent and their number is the
rank, so they span the column space of `A` over `K`. Hence `b = A_S x'` for some vector `x'`.
Restricting to the rows `I` gives `b_I = A_{I,S} x'`, and multiplying by the adjugate gives
`Δ x' = adj(A_{I,S}) b_I`. The identity

  `A_S · adj(A_{I,S}) · b_I = Δ · b`

therefore holds over `K`, and so over `R`. It shows that `Δ b` is an `R`-linear combination of
the columns of `A` (`mulVec_adjugate_eq_det_smul`, `exists_minor_mulVec_eq_smul`).

For integer polynomials, write `‖f‖₁` for the sum of the absolute values of the coefficients of
`f`. This norm satisfies `‖f + g‖₁ ≤ ‖f‖₁ + ‖g‖₁` and `‖f g‖₁ ≤ ‖f‖₁ ‖g‖₁`. Suppose every
entry of an `r × r` matrix has degree at most `δ` in each variable and norm at most `H`. The
Leibniz formula then shows that the determinant has degree at most `r δ` in each variable and
norm at most `r! H^r` (`degreeOf_det_le`, `l1Norm_det_le`). When `A` has entries in
`ℤ[z₀, …, z_{m-1}]`, the minor `Δ` above has size `r`, which is at most the number of rows of
`A`, so its degrees and its norm are bounded in terms of the entries of `A` and the number of
its rows (`exists_minor_bounds`).
-/

namespace OpenTanuki

open MvPolynomial Finset Matrix

/-! ## The coefficient norm -/

namespace Radix

variable {σ : Type*}

/-- The norm `‖f‖₁` is the sum of `|f_d|` over any finite set of exponents `d` containing the
support of `f`. -/
theorem l1Norm_eq_sum_of_support_subset {f : MvPolynomial σ ℤ} {s : Finset (σ →₀ ℕ)}
    (hs : f.support ⊆ s) : l1Norm f = ∑ d ∈ s, (f.coeff d).natAbs := by
  unfold l1Norm
  refine Finset.sum_subset hs fun d _ hd => ?_
  rw [notMem_support_iff.mp hd, Int.natAbs_zero]

@[simp]
theorem l1Norm_zero : l1Norm (0 : MvPolynomial σ ℤ) = 0 := by
  simp [l1Norm]

/-- The norm of a monomial `c z^s` is `|c|`. -/
theorem l1Norm_monomial (s : σ →₀ ℕ) (c : ℤ) : l1Norm (monomial s c) = c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  · simp [l1Norm, support_monomial, hc]

/-- The norm of a constant `c` is `|c|`. -/
theorem l1Norm_C (c : ℤ) : l1Norm (C c : MvPolynomial σ ℤ) = c.natAbs :=
  l1Norm_monomial 0 c

@[simp]
theorem l1Norm_one : l1Norm (1 : MvPolynomial σ ℤ) = 1 := by
  rw [← C_1, l1Norm_C]
  rfl

@[simp]
theorem l1Norm_neg (f : MvPolynomial σ ℤ) : l1Norm (-f) = l1Norm f := by
  simp [l1Norm, support_neg, Int.natAbs_neg]

/-- The triangle inequality `‖f + g‖₁ ≤ ‖f‖₁ + ‖g‖₁`. -/
theorem l1Norm_add_le (f g : MvPolynomial σ ℤ) : l1Norm (f + g) ≤ l1Norm f + l1Norm g := by
  classical
  rw [l1Norm_eq_sum_of_support_subset (support_add : (f + g).support ⊆ f.support ∪ g.support),
    l1Norm_eq_sum_of_support_subset (subset_union_left : f.support ⊆ f.support ∪ g.support),
    l1Norm_eq_sum_of_support_subset (subset_union_right : g.support ⊆ f.support ∪ g.support),
    ← sum_add_distrib]
  exact sum_le_sum fun d _ => by
    have hd : (f + g).coeff d = f.coeff d + g.coeff d := by simp
    rw [hd]
    exact Int.natAbs_add_le _ _

/-- The triangle inequality for finite sums. -/
theorem l1Norm_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1Norm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (l1Norm_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- The norm is submultiplicative: `‖f g‖₁ ≤ ‖f‖₁ ‖g‖₁`. -/
theorem l1Norm_mul_le (f g : MvPolynomial σ ℤ) : l1Norm (f * g) ≤ l1Norm f * l1Norm g := by
  classical
  conv_lhs => rw [f.as_sum, g.as_sum]
  rw [sum_mul_sum]
  refine (l1Norm_sum_le _ _).trans ?_
  rw [l1Norm, l1Norm, sum_mul_sum]
  refine sum_le_sum fun a _ => (l1Norm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, l1Norm_monomial, Int.natAbs_mul]

/-- The norm of a finite product is at most the product of the norms. -/
theorem l1Norm_prod_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    l1Norm (∏ i ∈ s, f i) ≤ ∏ i ∈ s, l1Norm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (l1Norm_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

end Radix

/-! ## Degrees and norms of determinants -/

section Determinant

variable {σ n : Type*} [Fintype n] [DecidableEq n]

/-- A unit of `ℤ` acts as `1` or as `-1`. -/
theorem units_int_smul_eq {M : Type*} [AddCommGroup M] (u : ℤˣ) (x : M) :
    u • x = x ∨ u • x = -x := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · exact Or.inl (one_smul _ _)
  · exact Or.inr (by rw [Units.neg_smul, one_smul])

/-- Let `M` be a square matrix of size `r` with polynomial entries of degree at most `δ` in the
variable `z_i`. Then `det M` has degree at most `r δ` in `z_i`. -/
theorem degreeOf_det_le {R : Type*} [CommRing R] (M : Matrix n n (MvPolynomial σ R)) (i : σ)
    {δ : ℕ} (h : ∀ a b, (M a b).degreeOf i ≤ δ) :
    M.det.degreeOf i ≤ Fintype.card n * δ := by
  rw [Matrix.det_apply]
  refine (degreeOf_sum_le _ _ _).trans (Finset.sup_le fun π _ => ?_)
  have hprod : (∏ a, M (π a) a).degreeOf i ≤ Fintype.card n * δ := by
    refine (degreeOf_prod_le _ _ _).trans ?_
    calc ∑ a, (M (π a) a).degreeOf i ≤ ∑ _a : n, δ := sum_le_sum fun a _ => h _ _
      _ = Fintype.card n * δ := by simp
  rcases units_int_smul_eq (Equiv.Perm.sign π) (∏ a, M (π a) a) with h' | h' <;> rw [h']
  · exact hprod
  · rwa [degreeOf_neg]

/-- Let `M` be a square matrix of size `r` with integer polynomial entries of norm at most `H`.
Then `‖det M‖₁ ≤ r! H^r`. -/
theorem l1Norm_det_le (M : Matrix n n (MvPolynomial σ ℤ)) {H : ℕ}
    (h : ∀ a b, Radix.l1Norm (M a b) ≤ H) :
    Radix.l1Norm M.det ≤ (Fintype.card n).factorial * H ^ Fintype.card n := by
  rw [Matrix.det_apply]
  refine (Radix.l1Norm_sum_le _ _).trans ?_
  have hterm : ∀ π : Equiv.Perm n,
      Radix.l1Norm (Equiv.Perm.sign π • ∏ a, M (π a) a) ≤ H ^ Fintype.card n := by
    intro π
    have hprod : Radix.l1Norm (∏ a, M (π a) a) ≤ H ^ Fintype.card n := by
      refine (Radix.l1Norm_prod_le _ _).trans ?_
      calc ∏ a, Radix.l1Norm (M (π a) a) ≤ ∏ _a : n, H := prod_le_prod fun a _ => h _ _
        _ = H ^ Fintype.card n := by simp
    rcases units_int_smul_eq (Equiv.Perm.sign π) (∏ a, M (π a) a) with h' | h' <;> rw [h']
    · exact hprod
    · rwa [Radix.l1Norm_neg]
  calc ∑ π : Equiv.Perm n, Radix.l1Norm (Equiv.Perm.sign π • ∏ a, M (π a) a)
      ≤ ∑ _π : Equiv.Perm n, H ^ Fintype.card n := sum_le_sum fun π _ => hterm π
    _ = (Fintype.card n).factorial * H ^ Fintype.card n := by
        simp [Fintype.card_perm]

end Determinant

/-! ## The adjugate identity for a maximal minor -/

section MaximalMinor

variable {R K m n : Type*} [CommRing R] [Field K] [Fintype m] [Fintype n]

omit [Fintype m] in
/-- The adjugate identity for a maximal minor. Let `φ : R → K` be an injective homomorphism into
a field, let `A` be a matrix and `b` a vector with entries in `R`, and suppose that `A x = b` has
a solution `x` with entries in `K`. Let `I` and `S` be `k` rows and `k` columns of `A` with
`Δ = det A_{I,S} ≠ 0`, where `k` is at least the rank of `A` over `K`. Then
`A_S · adj(A_{I,S}) · b_I = Δ · b`, where `A_S` is the submatrix of the columns `S` and `b_I` is
the subvector of the rows `I`. -/
theorem mulVec_adjugate_eq_det_smul (φ : R →+* K) (hφ : Function.Injective φ)
    (A : Matrix m n R) (b : m → R) {k : ℕ} (I : Fin k → m) (S : Fin k → n)
    (hk : (A.map φ).rank ≤ k) (hΔ : (A.submatrix I S).det ≠ 0)
    (hsol : ∃ x : n → K, (A.map φ) *ᵥ x = fun i => φ (b i)) :
    A.submatrix id S *ᵥ ((A.submatrix I S).adjugate *ᵥ (b ∘ I)) =
      (A.submatrix I S).det • b := by
  obtain ⟨x, hx⟩ := hsol
  set A' := A.map φ
  set M := A.submatrix I S
  set M' := A'.submatrix I S
  set AS' := A'.submatrix id S
  have hM' : M' = φ.mapMatrix M := rfl
  have hdet' : M'.det ≠ 0 := by
    rw [hM', ← RingHom.map_det]
    exact fun h0 => hΔ (hφ (h0.trans φ.map_zero.symm))
  have hrestrict : ∀ v : Fin k → K, M' *ᵥ v = (AS' *ᵥ v) ∘ I := fun v => rfl
  -- the columns `S` are linearly independent over `K`
  have hinj : Function.Injective AS'.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hunit : IsUnit M' := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet')
    have hM'v : M' *ᵥ v = M' *ᵥ 0 := by
      rw [hrestrict, mulVec_zero]
      have : AS' *ᵥ v = 0 := hv
      rw [this]
      rfl
    exact Matrix.mulVec_injective_iff_isUnit.mpr hunit hM'v
  -- so they span the column space of `A` over `K`
  have hle : LinearMap.range AS'.mulVecLin ≤ LinearMap.range A'.mulVecLin := by
    rw [Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    exact ⟨S j, rfl⟩
  have hfin : Module.finrank K (LinearMap.range AS'.mulVecLin) = k := by
    rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_fin_fun]
  have heq : LinearMap.range AS'.mulVecLin = LinearMap.range A'.mulVecLin := by
    refine Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) ?_)
    exact le_trans hk hfin.symm.le
  have hmem : (fun i => φ (b i)) ∈ LinearMap.range AS'.mulVecLin := by
    rw [heq]
    exact ⟨x, hx⟩
  obtain ⟨x', hx'⟩ := hmem
  have hx'' : AS' *ᵥ x' = fun i => φ (b i) := hx'
  -- the identity over `K`
  have hK : AS' *ᵥ (M'.adjugate *ᵥ ((fun i => φ (b i)) ∘ I)) = M'.det • fun i => φ (b i) := by
    have hb : (fun i => φ (b i)) ∘ I = M' *ᵥ x' := by rw [hrestrict, hx'']
    rw [hb, mulVec_mulVec x' M'.adjugate M', adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul,
      hx'']
  -- transport to `R`
  funext i
  apply hφ
  rw [RingHom.map_mulVec, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.map_det]
  have h1 : (φ ∘ ((A.submatrix I S).adjugate *ᵥ (b ∘ I))) =
      M'.adjugate *ᵥ ((fun i => φ (b i)) ∘ I) := by
    funext l
    rw [Function.comp_apply, RingHom.map_mulVec, hM', ← RingHom.map_adjugate]
    rfl
  rw [h1]
  have := congrFun hK i
  rw [Pi.smul_apply, smul_eq_mul] at this
  exact this

/-- A maximal minor of a solvable system. Let `φ : R → K` be an injective homomorphism into a
field, let `A` be a matrix and `b` a vector with entries in `R`, and suppose that `A x = b` has a
solution `x` with entries in `K`. Then there are `k` rows `I` and `k` columns `S` of `A`, where
`k` is the rank of `A` over `K`, such that `Δ = det A_{I,S}` is nonzero and `A y = Δ b` for some
vector `y` with entries in `R`. -/
theorem exists_minor_mulVec_eq_smul [DecidableEq n] (φ : R →+* K) (hφ : Function.Injective φ)
    (A : Matrix m n R) (b : m → R) (hsol : ∃ x : n → K, (A.map φ) *ᵥ x = fun i => φ (b i)) :
    ∃ (k : ℕ) (I : Fin k → m) (S : Fin k → n), k = (A.map φ).rank ∧
      (A.submatrix I S).det ≠ 0 ∧ ∃ y : n → R, A *ᵥ y = (A.submatrix I S).det • b := by
  obtain ⟨I, S, hIS⟩ := exists_submatrix_det_ne_zero_of_le_rank (A.map φ) le_rfl
  have hΔ : (A.submatrix I S).det ≠ 0 := by
    intro h0
    apply hIS
    have : (A.map φ).submatrix I S = φ.mapMatrix (A.submatrix I S) := rfl
    rw [this, ← RingHom.map_det, h0, map_zero]
  refine ⟨_, I, S, rfl, hΔ, ?_⟩
  have hplace : ∀ v : Fin (A.map φ).rank → R,
      A *ᵥ (fun j => ∑ l, if S l = j then v l else 0) = A.submatrix id S *ᵥ v := by
    intro v
    funext i
    simp only [mulVec, dotProduct, Finset.mul_sum, mul_ite, mul_zero, submatrix_apply, id]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_ite_eq]
    simp
  refine ⟨_, hplace _ |>.trans (mulVec_adjugate_eq_det_smul φ hφ A b I S le_rfl hΔ hsol)⟩

/-- A maximal minor of a solvable system over `ℤ[z₀, …, z_{m-1}]`, with bounds. Let `A` be a
matrix and `b` a vector with entries in `ℤ[z]`, and suppose that `A x = b` has a solution over a
field containing `ℤ[z]`. Suppose every entry of `A` has degree at most `δ` in each variable and
coefficient norm `‖·‖₁` at most `H`. Then there are `k` at most the number of rows of `A` and a
nonzero `Δ ∈ ℤ[z]` such that `Δ` has degree at most `k δ` in each variable, `‖Δ‖₁ ≤ k! H^k`, and
`A y = Δ b` for some vector `y` with entries in `ℤ[z]`. -/
theorem exists_minor_bounds {σ : Type*} [DecidableEq n] (φ : MvPolynomial σ ℤ →+* K)
    (hφ : Function.Injective φ) (A : Matrix m n (MvPolynomial σ ℤ)) (b : m → MvPolynomial σ ℤ)
    (hsol : ∃ x : n → K, (A.map φ) *ᵥ x = fun i => φ (b i)) {δ H : ℕ}
    (hδ : ∀ i j l, (A i j).degreeOf l ≤ δ) (hH : ∀ i j, Radix.l1Norm (A i j) ≤ H) :
    ∃ k ≤ Fintype.card m, ∃ Δ : MvPolynomial σ ℤ, Δ ≠ 0 ∧ (∀ l, Δ.degreeOf l ≤ k * δ) ∧
      Radix.l1Norm Δ ≤ k.factorial * H ^ k ∧ ∃ y : n → MvPolynomial σ ℤ, A *ᵥ y = Δ • b := by
  obtain ⟨k, I, S, hk, hΔ, y, hy⟩ := exists_minor_mulVec_eq_smul φ hφ A b hsol
  refine ⟨k, hk ▸ rank_le_card_height _, _, hΔ, fun l => ?_, ?_, y, hy⟩
  · simpa using degreeOf_det_le (A.submatrix I S) l fun a c => hδ _ _ l
  · simpa using l1Norm_det_le (A.submatrix I S) fun a c => hH _ _

end MaximalMinor

end OpenTanuki
