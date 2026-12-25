import OpenTanuki.Algebra.MaximalMinor

/-!
# Degree and norm bounds for polynomials with coefficients in `ℤ[z]`

Let `z = (z_i)_{i ∈ σ}` be parameters and `w = (w_j)_{j ∈ τ}` unknowns. A polynomial `p` in the
unknowns with coefficients in `ℤ[z]` has a coefficient `p_α ∈ ℤ[z]` at each exponent vector `α`.
The specialization lemma of `OpenTanuki.Algebra.Specialization` needs three bounds for each
polynomial of a system: its total degree in the unknowns, the degree of each coefficient `p_α` in
each parameter `z_i`, and the norm `‖p_α‖₁` of each coefficient, the sum of the absolute values of
its integer coefficients.

The norm bound goes through the total norm `‖p‖ := ∑_α ‖p_α‖₁`, which bounds every `‖p_α‖₁`, is
subadditive and is submultiplicative. The predicate `SystemBound d δ H p` says that `p` has total
degree at most `d`, that every coefficient has degree at most `δ` in each parameter, and that
`‖p‖ ≤ H`. It is closed under sums, differences and products, with the bounds adding or
multiplying. So the bounds of a polynomial built from parameters and unknowns follow from the
shape of its expression.
-/

namespace OpenTanuki.Specialization

open MvPolynomial Finset

variable {σ τ : Type*}

/-! ## The total norm -/

/-- The total norm `‖p‖ = ∑_α ‖p_α‖₁` of a polynomial `p` in the unknowns with coefficients in
`ℤ[z]`. -/
noncomputable def totalNorm (p : MvPolynomial τ (MvPolynomial σ ℤ)) : ℕ :=
  ∑ α ∈ p.support, Radix.l1Norm (p.coeff α)

/-- The total norm is the sum of `‖p_α‖₁` over any finite set of exponents `α` containing the
support of `p`. -/
theorem totalNorm_eq_sum_of_support_subset {p : MvPolynomial τ (MvPolynomial σ ℤ)}
    {s : Finset (τ →₀ ℕ)} (hs : p.support ⊆ s) :
    totalNorm p = ∑ α ∈ s, Radix.l1Norm (p.coeff α) := by
  unfold totalNorm
  refine Finset.sum_subset hs fun α _ hα => ?_
  rw [notMem_support_iff.mp hα, Radix.l1Norm_zero]

/-- The total norm bounds the norm of every coefficient. -/
theorem l1Norm_coeff_le_totalNorm (p : MvPolynomial τ (MvPolynomial σ ℤ)) (α : τ →₀ ℕ) :
    Radix.l1Norm (p.coeff α) ≤ totalNorm p := by
  by_cases hα : α ∈ p.support
  · exact Finset.single_le_sum (f := fun α => Radix.l1Norm (p.coeff α))
      (fun _ _ => Nat.zero_le _) hα
  · rw [notMem_support_iff.mp hα, Radix.l1Norm_zero]
    exact Nat.zero_le _

/-- The total norm of `0` is `0`. -/
@[simp]
theorem totalNorm_zero : totalNorm (0 : MvPolynomial τ (MvPolynomial σ ℤ)) = 0 := by
  simp [totalNorm]

/-- The total norm of a term `c w^e` is `‖c‖₁`. -/
theorem totalNorm_monomial (e : τ →₀ ℕ) (c : MvPolynomial σ ℤ) :
    totalNorm (monomial e c : MvPolynomial τ (MvPolynomial σ ℤ)) = Radix.l1Norm c := by
  classical
  by_cases hc : c = 0
  · simp [hc]
  · simp [totalNorm, support_monomial, hc]

/-- The total norm of a constant `c ∈ ℤ[z]` is `‖c‖₁`. -/
theorem totalNorm_C (c : MvPolynomial σ ℤ) :
    totalNorm (C c : MvPolynomial τ (MvPolynomial σ ℤ)) = Radix.l1Norm c :=
  totalNorm_monomial 0 c

/-- The total norm of an unknown is `1`. -/
theorem totalNorm_X (j : τ) : totalNorm (X j : MvPolynomial τ (MvPolynomial σ ℤ)) = 1 := by
  rw [X, totalNorm_monomial, Radix.l1Norm_one]

/-- The total norm of `-p` is the total norm of `p`. -/
@[simp]
theorem totalNorm_neg (p : MvPolynomial τ (MvPolynomial σ ℤ)) : totalNorm (-p) = totalNorm p := by
  simp [totalNorm, support_neg, Radix.l1Norm_neg]

/-- The triangle inequality `‖p + q‖ ≤ ‖p‖ + ‖q‖`. -/
theorem totalNorm_add_le (p q : MvPolynomial τ (MvPolynomial σ ℤ)) :
    totalNorm (p + q) ≤ totalNorm p + totalNorm q := by
  classical
  rw [totalNorm_eq_sum_of_support_subset
      (support_add : (p + q).support ⊆ p.support ∪ q.support),
    totalNorm_eq_sum_of_support_subset (subset_union_left : p.support ⊆ p.support ∪ q.support),
    totalNorm_eq_sum_of_support_subset (subset_union_right : q.support ⊆ p.support ∪ q.support),
    ← sum_add_distrib]
  exact sum_le_sum fun α _ => by
    have e : (p + q).coeff α = p.coeff α + q.coeff α := by simp
    rw [e]
    exact Radix.l1Norm_add_le _ _

/-- The triangle inequality for finite sums. -/
theorem totalNorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → MvPolynomial τ (MvPolynomial σ ℤ)) :
    totalNorm (∑ k ∈ s, f k) ≤ ∑ k ∈ s, totalNorm (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (totalNorm_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- The total norm is submultiplicative: `‖p q‖ ≤ ‖p‖ ‖q‖`. -/
theorem totalNorm_mul_le (p q : MvPolynomial τ (MvPolynomial σ ℤ)) :
    totalNorm (p * q) ≤ totalNorm p * totalNorm q := by
  classical
  conv_lhs => rw [p.as_sum, q.as_sum]
  rw [sum_mul_sum]
  refine (totalNorm_sum_le _ _).trans ?_
  rw [totalNorm, totalNorm, sum_mul_sum]
  refine sum_le_sum fun a _ => (totalNorm_sum_le _ _).trans (sum_le_sum fun b _ => ?_)
  rw [monomial_mul_monomial, totalNorm_monomial]
  exact Radix.l1Norm_mul_le _ _

/-! ## Degrees of the coefficients -/

/-- Every coefficient of `p + q` has degree in `z_i` at most the larger of the bounds for `p` and
`q`. -/
theorem degreeOf_coeff_add_le {p q : MvPolynomial τ (MvPolynomial σ ℤ)} {δ : ℕ}
    (hp : ∀ α i, (p.coeff α).degreeOf i ≤ δ) (hq : ∀ α i, (q.coeff α).degreeOf i ≤ δ)
    (α : τ →₀ ℕ) (i : σ) : ((p + q).coeff α).degreeOf i ≤ δ := by
  have e : (p + q).coeff α = p.coeff α + q.coeff α := by simp
  rw [e]
  exact (degreeOf_add_le i _ _).trans (max_le (hp α i) (hq α i))

/-- Every coefficient of `p q` has degree in `z_i` at most the sum of the bounds for `p` and
`q`. -/
theorem degreeOf_coeff_mul_le {p q : MvPolynomial τ (MvPolynomial σ ℤ)} {δ δ' : ℕ}
    (hp : ∀ α i, (p.coeff α).degreeOf i ≤ δ) (hq : ∀ α i, (q.coeff α).degreeOf i ≤ δ')
    (α : τ →₀ ℕ) (i : σ) : ((p * q).coeff α).degreeOf i ≤ δ + δ' := by
  classical
  rw [coeff_mul]
  refine (degreeOf_sum_le i _ _).trans (Finset.sup_le fun x _ => ?_)
  exact (degreeOf_mul_le i _ _).trans (Nat.add_le_add (hp x.1 i) (hq x.2 i))

/-! ## The three bounds together -/

/-- The bounds of the specialization lemma for one polynomial `p` in the unknowns with
coefficients in `ℤ[z]`: `p` has total degree at most `d` in the unknowns, every coefficient `p_α`
has degree at most `δ` in each parameter, and the total norm `‖p‖` is at most `H`. -/
structure SystemBound (d δ H : ℕ) (p : MvPolynomial τ (MvPolynomial σ ℤ)) : Prop where
  /-- The total degree in the unknowns is at most `d`. -/
  totalDegree_le : p.totalDegree ≤ d
  /-- Every coefficient has degree at most `δ` in each parameter. -/
  degreeOf_coeff_le : ∀ α i, (p.coeff α).degreeOf i ≤ δ
  /-- The total norm is at most `H`. -/
  totalNorm_le : totalNorm p ≤ H

namespace SystemBound

variable {d δ H d' δ' H' : ℕ} {p q : MvPolynomial τ (MvPolynomial σ ℤ)}

/-- Under `SystemBound d δ H p`, every coefficient of `p` has norm at most `H`. -/
theorem l1Norm_coeff_le (h : SystemBound d δ H p) (α : τ →₀ ℕ) :
    Radix.l1Norm (p.coeff α) ≤ H :=
  (l1Norm_coeff_le_totalNorm p α).trans h.totalNorm_le

/-- Larger bounds remain bounds. -/
theorem mono (h : SystemBound d δ H p) (hd : d ≤ d') (hδ : δ ≤ δ') (hH : H ≤ H') :
    SystemBound d' δ' H' p :=
  ⟨h.totalDegree_le.trans hd, fun α i => (h.degreeOf_coeff_le α i).trans hδ,
    h.totalNorm_le.trans hH⟩

/-- The bounds of a sum: the degree bounds stay, and the norm bounds add. -/
theorem add (hp : SystemBound d δ H p) (hq : SystemBound d δ H' q) :
    SystemBound d δ (H + H') (p + q) :=
  ⟨(totalDegree_add p q).trans (max_le hp.totalDegree_le hq.totalDegree_le),
    degreeOf_coeff_add_le hp.degreeOf_coeff_le hq.degreeOf_coeff_le,
    (totalNorm_add_le p q).trans (Nat.add_le_add hp.totalNorm_le hq.totalNorm_le)⟩

/-- The bounds of `-p` are those of `p`. -/
theorem neg (hp : SystemBound d δ H p) : SystemBound d δ H (-p) :=
  ⟨by rw [totalDegree_neg]; exact hp.totalDegree_le,
    fun α i => by rw [coeff_neg, degreeOf_neg]; exact hp.degreeOf_coeff_le α i,
    by rw [totalNorm_neg]; exact hp.totalNorm_le⟩

/-- The bounds of a difference: the degree bounds stay, and the norm bounds add. -/
theorem sub (hp : SystemBound d δ H p) (hq : SystemBound d δ H' q) :
    SystemBound d δ (H + H') (p - q) := by
  rw [sub_eq_add_neg]
  exact hp.add hq.neg

/-- The bounds of a product: the degree bounds add, and the norm bounds multiply. -/
theorem mul (hp : SystemBound d δ H p) (hq : SystemBound d' δ' H' q) :
    SystemBound (d + d') (δ + δ') (H * H') (p * q) :=
  ⟨(totalDegree_mul p q).trans (Nat.add_le_add hp.totalDegree_le hq.totalDegree_le),
    degreeOf_coeff_mul_le hp.degreeOf_coeff_le hq.degreeOf_coeff_le,
    (totalNorm_mul_le p q).trans (Nat.mul_le_mul hp.totalNorm_le hq.totalNorm_le)⟩

end SystemBound

/-- The bounds for `0`. -/
theorem systemBound_zero (d δ H : ℕ) :
    SystemBound d δ H (0 : MvPolynomial τ (MvPolynomial σ ℤ)) :=
  ⟨by simp, fun α i => by simp, by simp⟩

/-- The bounds add up over a finite sum. -/
theorem systemBound_sum {ι : Type*} (s : Finset ι) {f : ι → MvPolynomial τ (MvPolynomial σ ℤ)}
    {d δ : ℕ} (H : ι → ℕ) (h : ∀ k ∈ s, SystemBound d δ (H k) (f k)) :
    SystemBound d δ (∑ k ∈ s, H k) (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using systemBound_zero d δ 0
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (h a (mem_insert_self a s)).add (ih fun k hk => h k (mem_insert_of_mem hk))

/-- The bounds add up over a finite sum, with the same norm bound for every summand. -/
theorem systemBound_sum_const {ι : Type*} (s : Finset ι)
    {f : ι → MvPolynomial τ (MvPolynomial σ ℤ)} {d δ H : ℕ}
    (h : ∀ k ∈ s, SystemBound d δ H (f k)) : SystemBound d δ (s.card * H) (∑ k ∈ s, f k) := by
  have := systemBound_sum s (fun _ => H) h
  rwa [sum_const, smul_eq_mul] at this

/-- The bounds for a constant `c ∈ ℤ[z]` of degree at most `δ` in each parameter. -/
theorem systemBound_C {c : MvPolynomial σ ℤ} {δ : ℕ} (hc : ∀ i, c.degreeOf i ≤ δ) :
    SystemBound 0 δ (Radix.l1Norm c) (C c : MvPolynomial τ (MvPolynomial σ ℤ)) := by
  classical
  refine ⟨by rw [totalDegree_C], fun α i => ?_, by rw [totalNorm_C]⟩
  rw [coeff_C]
  split_ifs
  · exact hc i
  · rw [degreeOf_zero]
    exact Nat.zero_le _

/-- The bounds for a parameter `z_v`, viewed as a constant. -/
theorem systemBound_C_X (v : σ) :
    SystemBound 0 1 1 (C (X v) : MvPolynomial τ (MvPolynomial σ ℤ)) := by
  classical
  have h := systemBound_C (τ := τ) (c := (X v : MvPolynomial σ ℤ)) (δ := 1) fun i => by
    rw [degreeOf_X]
    split_ifs <;> omega
  have hl : Radix.l1Norm (X v : MvPolynomial σ ℤ) = 1 := by
    rw [X, Radix.l1Norm_monomial]
    rfl
  rwa [hl] at h

/-- The bounds for an unknown `w_j`. -/
theorem systemBound_X (j : τ) : SystemBound 1 0 1 (X j : MvPolynomial τ (MvPolynomial σ ℤ)) := by
  classical
  refine ⟨by rw [totalDegree_X], fun α i => ?_, by rw [totalNorm_X]⟩
  rw [coeff_X]
  split_ifs
  · rw [degreeOf_one]
  · rw [degreeOf_zero]

/-- The bounds for an entry of a matrix-vector product `L y` with `n` columns. -/
theorem systemBound_mulVec {ι : Type*} {n : ℕ}
    {L : Matrix ι (Fin n) (MvPolynomial τ (MvPolynomial σ ℤ))}
    {y : Fin n → MvPolynomial τ (MvPolynomial σ ℤ)} {α : ι} {d δ H d' δ' H' : ℕ}
    (hL : ∀ g, SystemBound d δ H (L α g)) (hy : ∀ g, SystemBound d' δ' H' (y g)) :
    SystemBound (d + d') (δ + δ') (n * (H * H')) (L.mulVec y α) := by
  have h := systemBound_sum_const (univ : Finset (Fin n)) fun g _ => (hL g).mul (hy g)
  rwa [card_univ, Fintype.card_fin] at h

/-- The bounds for an entry of a matrix product `A B` with `k` inner indices. -/
theorem systemBound_mul_apply {ι κ : Type*} {k : ℕ}
    {A : Matrix ι (Fin k) (MvPolynomial τ (MvPolynomial σ ℤ))}
    {B : Matrix (Fin k) κ (MvPolynomial τ (MvPolynomial σ ℤ))} {i : ι} {j : κ}
    {d δ H d' δ' H' : ℕ} (hA : ∀ l, SystemBound d δ H (A i l))
    (hB : ∀ l, SystemBound d' δ' H' (B l j)) :
    SystemBound (d + d') (δ + δ') (k * (H * H')) ((A * B) i j) := by
  have h := systemBound_sum_const (univ : Finset (Fin k)) fun l _ => (hA l).mul (hB l)
  rwa [card_univ, Fintype.card_fin] at h

/-- The bounds for a natural number `m`, viewed as a constant. -/
theorem systemBound_natCast (m : ℕ) :
    SystemBound 0 0 m (m : MvPolynomial τ (MvPolynomial σ ℤ)) := by
  have e : (m : MvPolynomial τ (MvPolynomial σ ℤ)) = C (C (m : ℤ)) := by simp
  have h := systemBound_C (τ := τ) (c := (C (m : ℤ) : MvPolynomial σ ℤ)) (δ := 0) fun i => by
    rw [degreeOf_C]
  rw [Radix.l1Norm_C, Int.natAbs_natCast] at h
  rwa [e]

/-- The bounds for an integer `a`, viewed as a constant. -/
theorem systemBound_C_C (a : ℤ) :
    SystemBound 0 0 a.natAbs (C (C a) : MvPolynomial τ (MvPolynomial σ ℤ)) := by
  have h := systemBound_C (τ := τ) (c := (C a : MvPolynomial σ ℤ)) (δ := 0) fun i => by
    rw [degreeOf_C]
  rwa [Radix.l1Norm_C] at h

end OpenTanuki.Specialization
