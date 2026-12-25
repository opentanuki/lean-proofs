import OpenTanuki.Algebra.MaximalMinor
import OpenTanuki.Algebra.EffectiveCertificate
import OpenTanuki.Algebra.CoordinateDerivations
import Mathlib.RingTheory.Nullstellensatz

/-!
# Specialization of polynomial systems at radix points

Let `z = (z_i)_{i ∈ σ}` be parameters and `w = (w_j)_{j ∈ τ}` unknowns, with at most `v`
unknowns. Consider finitely many polynomials `f_ν(z, w)`, `ν ∈ κ`, in the unknowns, whose
coefficients lie in `ℤ[z]`. Suppose every coefficient has degree at most `δ` in each parameter
`z_i`, and that the sum `‖·‖₁` of the absolute values of its integer coefficients is at most
`H`. Let `K` be a field containing `ℤ[z]`. A certificate of degree at most `D` over `K` is a
family of polynomials `g_ν` in the unknowns over `K` with `∑ ν, g_ν f_ν = 1` and
`deg g_ν + deg f_ν ≤ D`, where `deg` is the total degree in the unknowns. Such a certificate
rules out a common zero of the `f_ν` over every extension of `K`. This module shows that it also
rules out a common zero after the parameters are specialized to the integers
`z_i = B^{E^{ι i}}`, where `ι` is an injective numbering of the parameters, as soon as `E` and
`B` are large in terms of `D`, `v`, `δ` and `H`.

The proof makes the certificate linear. Index the rows of a matrix by the exponent vectors `α`
with `α_j ≤ D` for every `j`, of which there are `(D + 1)^{|τ|}`. Index its columns by the pairs
`(ν, β)` with `|β| + deg f_ν ≤ D`, and let column `(ν, β)` hold the coefficients of `w^β f_ν`.
The certificate says that the coefficient vector of the polynomial `1` lies in the span of the
columns over `K`. The maximal-minor lemma of `OpenTanuki.Algebra.MaximalMinor` then gives a
nonzero minor `Δ ∈ ℤ[z]` of some size `k ≤ (D + 1)^v` and an identity `Δ = ∑ ν, G_ν f_ν` with
`G_ν ∈ ℤ[z][w]`. The minor has degree at most `k δ` in each parameter, and `‖Δ‖₁ ≤ k! H^k`. If
`(D + 1)^v ≤ J`, `δ J < E` and `J! H^J < B`, the radix lemma `Radix.eval_radix_ne_zero` shows
that `Δ` does not vanish at the radix point. The identity, evaluated at a common zero, would
force this value to vanish in a ring of characteristic zero. The parameters `E = δ J + 1` and
`B = 2 (J H)^J + 1` satisfy the inequalities whenever `(D + 1)^v ≤ J`.

Certificates come from two sources. Over an algebraically closed field, Mathlib's
Nullstellensatz gives a certificate of some degree `D₀` whenever there is no common zero, so the
conclusion holds for every `J ≥ (D₀ + 1)^v`. The threshold exists but is not explicit
(`exists_radix_threshold`). The proposition `EffectiveCertificateBound`, Hermann's bound in
Aschenbrenner's form, gives certificates of degree at most `(2d)^{2^v} + d`, where `d` bounds
the total degrees of the `f_ν` in the unknowns. The conclusion then holds for every
`J ≥ ((2d)^{2^v} + d + 1)^v`, and in particular for `J = 2^{4^v}` when `d ≤ 3` and `v ≥ 4`
(`not_exists_common_zero_exponentBound`). This module states these explicit forms with
`EffectiveCertificateBound` as a hypothesis. The module
`OpenTanuki.Algebra.HermannBound.Certificate` proves the proposition as
`OpenTanuki.effectiveCertificateBound`, and the module `OpenTanuki.Algebra.SpecializationExplicit`
states the explicit forms without the hypothesis.

The natural field for generic statements is the algebraic closure of `ℚ(z)`, into which
`genericEmbedding` maps `ℤ[z]`. The last section states both forms for this field.
-/

universe u

namespace OpenTanuki.Specialization

open MvPolynomial Finset Matrix

/-! ## Radix parameters -/

/-- The radix point `z_i = B^{E^{ι i}}`, for a numbering `ι` of the parameters. -/
def radixPoint {σ : Type*} (E B : ℕ) (ι : σ → ℕ) : σ → ℤ := fun i => (B : ℤ) ^ (E ^ ι i)

/-- The radix exponent `E = δ J + 1`. -/
def radixExp (δ J : ℕ) : ℕ := δ * J + 1

/-- The radix base `B = 2 (J H)^J + 1`. -/
def radixBase (J H : ℕ) : ℕ := 2 * (J * H) ^ J + 1

/-- The exponent bound `J = 2^{4^v}` for `v` unknowns. -/
def exponentBound (v : ℕ) : ℕ := 2 ^ (4 ^ v)

theorem mul_lt_radixExp (δ J : ℕ) : δ * J < radixExp δ J := Nat.lt_succ_self _

/-- The radix base exceeds `J! H^J`, since `J! ≤ J^J`. -/
theorem factorial_mul_pow_lt_radixBase (J H : ℕ) : J.factorial * H ^ J < radixBase J H := by
  have h : J.factorial * H ^ J ≤ (J * H) ^ J := by
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ (Nat.factorial_le_pow J)
  unfold radixBase
  omega

/-! ## Exponent vectors in a box -/

section Box

variable {τ : Type*} [Fintype τ] {D : ℕ}

/-- The exponent vector of `α : τ → Fin (D + 1)`, whose exponent of `w_j` is `α j`. -/
noncomputable def boxExp (α : τ → Fin (D + 1)) : τ →₀ ℕ := Finsupp.equivFunOnFinite.symm fun j => (α j : ℕ)

@[simp]
theorem boxExp_apply (α : τ → Fin (D + 1)) (j : τ) : boxExp α j = α j :=
  Finsupp.equivFunOnFinite_symm_apply_apply _ _

theorem boxExp_injective : Function.Injective (boxExp : (τ → Fin (D + 1)) → τ →₀ ℕ) := by
  intro α β h
  funext j
  exact Fin.ext (by simpa using DFunLike.congr_fun h j)

/-- The degree `|α|` of the exponent vector of `α`. -/
theorem sum_boxExp (α : τ → Fin (D + 1)) : ((boxExp α).sum fun _ e => e) = ∑ j, (α j : ℕ) := by
  rw [Finsupp.sum_fintype _ _ fun _ => rfl]
  simp

/-- Every exponent of a monomial in the support of `p` is at most the total degree of `p`. -/
theorem le_totalDegree_of_mem_support {R : Type*} [CommSemiring R] {p : MvPolynomial τ R}
    {m : τ →₀ ℕ} (hm : m ∈ p.support) (j : τ) : m j ≤ p.totalDegree := by
  have h := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ fun _ => rfl] at h
  exact (Finset.single_le_sum (fun i _ => Nat.zero_le (m i)) (mem_univ j)).trans h

theorem exists_boxExp_eq {m : τ →₀ ℕ} (h : ∀ j, m j ≤ D) :
    ∃ α : τ → Fin (D + 1), boxExp α = m :=
  ⟨fun j => ⟨m j, Nat.lt_succ_of_le (h j)⟩, by ext j; simp⟩

/-- The coefficients of `p` at the exponent vectors with all exponents at most `D`. -/
noncomputable def coeffVec {R : Type*} [CommSemiring R] (D : ℕ) (p : MvPolynomial τ R) :
    (τ → Fin (D + 1)) → R :=
  fun α => p.coeff (boxExp α)

/-- A polynomial of total degree at most `D` is determined by its coefficients at the exponent
vectors with all exponents at most `D`. -/
theorem eq_of_coeffVec_eq {R : Type*} [CommSemiring R] {p q : MvPolynomial τ R}
    (hp : p.totalDegree ≤ D) (hq : q.totalDegree ≤ D) (h : coeffVec D p = coeffVec D q) :
    p = q := by
  ext m
  by_cases hm : ∀ j, m j ≤ D
  · obtain ⟨α, rfl⟩ := exists_boxExp_eq hm
    exact congrFun h α
  · simp only [not_forall, not_le] at hm
    obtain ⟨j, hj⟩ := hm
    have hp' : m ∉ p.support := fun hmem =>
      absurd ((le_totalDegree_of_mem_support hmem j).trans hp) (not_le.mpr hj)
    have hq' : m ∉ q.support := fun hmem =>
      absurd ((le_totalDegree_of_mem_support hmem j).trans hq) (not_le.mpr hj)
    rw [notMem_support_iff.mp hp', notMem_support_iff.mp hq']

/-- A polynomial `p` with `deg p + e ≤ D` is the sum of its terms `p_β w^β` over the exponent
vectors `β` in the box with `|β| + e ≤ D`. -/
theorem sum_boxExp_monomial [DecidableEq τ] {R : Type*} [CommSemiring R] (p : MvPolynomial τ R)
    {e : ℕ}
    (hp : p.totalDegree + e ≤ D) :
    ∑ β : τ → Fin (D + 1), (if ∑ j, (β j : ℕ) + e ≤ D then
      monomial (boxExp β) (p.coeff (boxExp β)) else 0) = p := by
  classical
  ext m
  rw [coeff_sum]
  simp only [apply_ite (fun q : MvPolynomial τ R => q.coeff m), coeff_monomial]
  by_cases hm : m ∈ p.support
  · have hle : ∀ j, m j ≤ D := fun j => (le_totalDegree_of_mem_support hm j).trans (by omega)
    obtain ⟨β₀, rfl⟩ := exists_boxExp_eq hle
    rw [Finset.sum_eq_single β₀]
    · have hv : ∑ j, (β₀ j : ℕ) + e ≤ D := by
        have := le_totalDegree hm
        rw [sum_boxExp] at this
        omega
      simp [hv]
    · intro β _ hβ
      have : boxExp β ≠ boxExp β₀ := fun h => hβ (boxExp_injective h)
      simp [this]
    · intro h
      exact absurd (mem_univ β₀) h
  · rw [notMem_support_iff.mp hm]
    refine Finset.sum_eq_zero fun β _ => ?_
    split_ifs with h₁ h₂
    · rw [h₂]
      exact notMem_support_iff.mp hm
    · rfl
    · rfl

end Box

/-! ## The coefficient matrix of a certificate -/

section Columns

variable {τ κ R : Type*} [Fintype τ] [CommRing R]

/-- The column of the coefficient matrix for the pair `c = (ν, β)`: the polynomial `w^β f_ν`
when `|β| + deg f_ν ≤ D`, and `0` otherwise. -/
noncomputable def column (f : κ → MvPolynomial τ R) (D : ℕ) (c : κ × (τ → Fin (D + 1))) :
    MvPolynomial τ R :=
  if ∑ j, (c.2 j : ℕ) + (f c.1).totalDegree ≤ D then monomial (boxExp c.2) 1 * f c.1 else 0

theorem totalDegree_column_le (f : κ → MvPolynomial τ R) (D : ℕ) (c : κ × (τ → Fin (D + 1))) :
    (column f D c).totalDegree ≤ D := by
  unfold column
  split_ifs with h
  · refine (totalDegree_mul _ _).trans (le_trans (Nat.add_le_add_right ?_ _) h)
    exact (totalDegree_monomial_le _ _).trans (le_of_eq (sum_boxExp c.2))
  · simp

theorem column_mem_span (f : κ → MvPolynomial τ R) (D : ℕ) (c : κ × (τ → Fin (D + 1))) :
    column f D c ∈ Ideal.span (Set.range f) := by
  unfold column
  split_ifs
  · exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨c.1, rfl⟩)
  · exact Ideal.zero_mem _

/-- The coefficient matrix of degree `D` of the system `f`. Its rows are the exponent vectors
with all exponents at most `D`, its columns are the pairs `(ν, β)` with `β` in the same box, and
column `(ν, β)` holds the coefficients of `w^β f_ν` when `|β| + deg f_ν ≤ D` and is zero
otherwise. -/
noncomputable def coeffMatrix (f : κ → MvPolynomial τ R) (D : ℕ) :
    Matrix (τ → Fin (D + 1)) (κ × (τ → Fin (D + 1))) R :=
  Matrix.of fun α c => (column f D c).coeff (boxExp α)

theorem coeffMatrix_mulVec [Fintype κ] [DecidableEq τ] (f : κ → MvPolynomial τ R) (D : ℕ) (y : κ × (τ → Fin (D + 1)) → R) :
    coeffMatrix f D *ᵥ y = coeffVec D (∑ c, C (y c) * column f D c) := by
  funext α
  simp only [coeffMatrix, coeffVec, mulVec, dotProduct, of_apply, coeff_sum, coeff_C_mul]
  exact sum_congr rfl fun c _ => mul_comm _ _

theorem map_coeffMatrix_mulVec [Fintype κ] [DecidableEq τ] {K : Type*} [CommRing K] (φ : R →+* K)
    (f : κ → MvPolynomial τ R) (D : ℕ) (x : κ × (τ → Fin (D + 1)) → K) :
    (coeffMatrix f D).map φ *ᵥ x = coeffVec D (∑ c, C (x c) * map φ (column f D c)) := by
  funext α
  simp only [coeffMatrix, coeffVec, mulVec, dotProduct, map_apply, of_apply, coeff_sum,
    coeff_C_mul, coeff_map]
  exact sum_congr rfl fun c _ => mul_comm _ _

/-- Every entry of the coefficient matrix is zero or a coefficient of some `f_ν`. -/
theorem coeffMatrix_entry (f : κ → MvPolynomial τ R) (D : ℕ) (α : τ → Fin (D + 1))
    (c : κ × (τ → Fin (D + 1))) :
    coeffMatrix f D α c = 0 ∨ ∃ γ, coeffMatrix f D α c = (f c.1).coeff γ := by
  simp only [coeffMatrix, of_apply, column]
  split_ifs
  · rw [coeff_monomial_mul']
    split_ifs
    · exact Or.inr ⟨_, one_mul _⟩
    · exact Or.inl rfl
  · exact Or.inl (by simp)

/-- A certificate gives a solution of the linear system: with `x_{(ν, β)}` the coefficient of
`w^β` in `g_ν`, the columns combine to `∑ ν, g_ν f_ν`. -/
theorem sum_column_certificate [Fintype κ] [DecidableEq τ] {K : Type*} [CommRing K] (φ : R →+* K) (f : κ → MvPolynomial τ R)
    (D : ℕ) (g : κ → MvPolynomial τ K) (hdeg : ∀ ν, (g ν).totalDegree + (f ν).totalDegree ≤ D) :
    ∑ c : κ × (τ → Fin (D + 1)), C ((g c.1).coeff (boxExp c.2)) * map φ (column f D c) =
      ∑ ν, g ν * map φ (f ν) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun ν _ => ?_
  have h := sum_boxExp_monomial (g ν) (hdeg ν)
  conv_rhs => rw [← h]
  rw [Finset.sum_mul]
  refine sum_congr rfl fun β _ => ?_
  simp only [column]
  split_ifs
  · rw [map_mul, map_monomial, map_one, ← mul_assoc, C_mul_monomial, mul_one]
  · simp

end Columns

/-! ## The specialization lemma -/

section Specialize

variable {σ τ κ : Type*} [Fintype τ] [Fintype κ]

omit [Fintype τ] in
/-- Mapping the coefficients does not increase the total degree. -/
theorem totalDegree_map_le {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (p : MvPolynomial τ R) : (map φ p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset φ p)

/-- The polynomial `Δ` of a certificate. Let `f_ν` be polynomials in the unknowns `w_j`,
`j ∈ τ`, with coefficients in `ℤ[z]` of degree at most `δ` in each parameter and coefficient
norm at most `H`. Suppose that over a field `K` containing `ℤ[z]` some `g_ν` satisfy
`∑ ν, g_ν f_ν = 1` and `deg g_ν + deg f_ν ≤ D`. Then some nonzero `Δ ∈ ℤ[z]` lies in the ideal
generated by the `f_ν` in `ℤ[z][w]`, and for some `k ≤ (D + 1)^{|τ|}` it has degree at most
`k δ` in each parameter and `‖Δ‖₁ ≤ k! H^k`. -/
theorem exists_C_mem_span_of_certificate (f : κ → MvPolynomial τ (MvPolynomial σ ℤ))
    {δ H D : ℕ} (hδ : ∀ ν α i, ((f ν).coeff α).degreeOf i ≤ δ)
    (hH : ∀ ν α, Radix.l1Norm ((f ν).coeff α) ≤ H) {K : Type*} [Field K]
    (φ : MvPolynomial σ ℤ →+* K) (hφ : Function.Injective φ)
    (hcert : ∃ g : κ → MvPolynomial τ K, ∑ ν, g ν * map φ (f ν) = 1 ∧
      ∀ ν, (g ν).totalDegree + (f ν).totalDegree ≤ D) :
    ∃ k ≤ (D + 1) ^ Fintype.card τ, ∃ Δ : MvPolynomial σ ℤ, Δ ≠ 0 ∧
      (∀ i, Δ.degreeOf i ≤ k * δ) ∧ Radix.l1Norm Δ ≤ k.factorial * H ^ k ∧
      C Δ ∈ Ideal.span (Set.range f) := by
  classical
  obtain ⟨g, hg, hdeg⟩ := hcert
  set A := coeffMatrix f D
  set b : (τ → Fin (D + 1)) → MvPolynomial σ ℤ := coeffVec D 1
  have hsol : ∃ x : κ × (τ → Fin (D + 1)) → K, A.map φ *ᵥ x = fun α => φ (b α) := by
    refine ⟨fun c => (g c.1).coeff (boxExp c.2), ?_⟩
    rw [map_coeffMatrix_mulVec, sum_column_certificate φ f D g hdeg, hg]
    funext α
    simp only [b, coeffVec, coeff_one]
    split_ifs <;> simp
  have hδA : ∀ α c i, (A α c).degreeOf i ≤ δ := by
    intro α c i
    show (coeffMatrix f D α c).degreeOf i ≤ δ
    rcases coeffMatrix_entry f D α c with h | ⟨γ, h⟩ <;> rw [h]
    · simp
    · exact hδ _ _ _
  have hHA : ∀ α c, Radix.l1Norm (A α c) ≤ H := by
    intro α c
    show Radix.l1Norm (coeffMatrix f D α c) ≤ H
    rcases coeffMatrix_entry f D α c with h | ⟨γ, h⟩ <;> rw [h]
    · simp
    · exact hH _ _
  obtain ⟨k, hk, Δ, hΔ, hdegΔ, hnorm, y, hy⟩ := exists_minor_bounds φ hφ A b hsol hδA hHA
  refine ⟨k, ?_, Δ, hΔ, hdegΔ, hnorm, ?_⟩
  · simpa [Fintype.card_fun, Fintype.card_fin] using hk
  · have hpoly : ∑ c, C (y c) * column f D c = C Δ := by
      refine eq_of_coeffVec_eq (D := D) ?_ (by simp) ?_
      · refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun c _ => ?_)
        refine (totalDegree_mul _ _).trans ?_
        rw [totalDegree_C, zero_add]
        exact totalDegree_column_le f D c
      · rw [← coeffMatrix_mulVec, hy]
        funext α
        simp only [b, coeffVec, Pi.smul_apply, smul_eq_mul, coeff_one, coeff_C]
        split_ifs <;> simp
    rw [← hpoly]
    exact Ideal.sum_mem _ fun c _ => Ideal.mul_mem_left _ _ (column_mem_span f D c)

/-- The specialization lemma. Let `f_ν` be polynomials in at most `v` unknowns with
coefficients in `ℤ[z]` of degree at most `δ` in each parameter and coefficient norm at most
`H ≥ 1`. Suppose a certificate `∑ ν, g_ν f_ν = 1` with `deg g_ν + deg f_ν ≤ D` exists over a
field `K` containing `ℤ[z]`. Let `J`, `E` and `B` satisfy `(D + 1)^v ≤ J`, `δ J < E` and
`J! H^J < B`, and let `ι` number the parameters injectively. Then the `f_ν`, specialized at
`z_i = B^{E^{ι i}}`, have no common zero in any commutative ring of characteristic zero. -/
theorem not_exists_common_zero_of_certificate (f : κ → MvPolynomial τ (MvPolynomial σ ℤ))
    {δ H D v J E B : ℕ} (hδ : ∀ ν α i, ((f ν).coeff α).degreeOf i ≤ δ)
    (hH : ∀ ν α, Radix.l1Norm ((f ν).coeff α) ≤ H) (hH1 : 1 ≤ H) {K : Type*} [Field K]
    (φ : MvPolynomial σ ℤ →+* K) (hφ : Function.Injective φ)
    (hcert : ∃ g : κ → MvPolynomial τ K, ∑ ν, g ν * map φ (f ν) = 1 ∧
      ∀ ν, (g ν).totalDegree + (f ν).totalDegree ≤ D)
    (hv : Fintype.card τ ≤ v) (hJ : (D + 1) ^ v ≤ J) (hE : δ * J < E)
    (hB : J.factorial * H ^ J < B) (ι : σ → ℕ) (hι : Function.Injective ι)
    (S : Type*) [CommRing S] [CharZero S] :
    ¬ ∃ w : τ → S, ∀ ν, aeval w (map (eval (radixPoint E B ι)) (f ν)) = 0 := by
  rintro ⟨w, hw⟩
  obtain ⟨k, hk, Δ, hΔ, hdeg, hnorm, hmem⟩ :=
    exists_C_mem_span_of_certificate f hδ hH φ hφ hcert
  have hkJ : k ≤ J := hk.trans ((Nat.pow_le_pow_right (Nat.succ_pos D) hv).trans hJ)
  have hval : eval (radixPoint E B ι) Δ ≠ 0 := by
    refine Radix.eval_radix_ne_zero ι hι hΔ (fun i => ?_) ?_
    · calc Δ.degreeOf i ≤ k * δ := hdeg i
        _ ≤ J * δ := Nat.mul_le_mul_right _ hkJ
        _ = δ * J := mul_comm _ _
        _ < E := hE
    · calc Radix.l1Norm Δ ≤ k.factorial * H ^ k := hnorm
        _ ≤ J.factorial * H ^ J :=
          Nat.mul_le_mul (Nat.factorial_le hkJ) (Nat.pow_le_pow_right hH1 hkJ)
        _ < B := hB
  set ψ : MvPolynomial τ (MvPolynomial σ ℤ) →+* S :=
    (aeval w : MvPolynomial τ ℤ →ₐ[ℤ] S).toRingHom.comp (map (eval (radixPoint E B ι)))
  have hker : Ideal.span (Set.range f) ≤ RingHom.ker ψ := by
    rw [Ideal.span_le]
    rintro _ ⟨ν, rfl⟩
    exact RingHom.mem_ker.mpr (hw ν)
  have h0 : ψ (C Δ) = 0 := hker hmem
  have hψ : ψ (C Δ) = ((eval (radixPoint E B ι) Δ : ℤ) : S) := by
    simp [ψ, map_C]
  rw [hψ, Int.cast_eq_zero] at h0
  exact hval h0

/-- The specialization lemma with the radix parameters `E = δ J + 1` and `B = 2 (J H)^J + 1`.
Under the hypotheses of `not_exists_common_zero_of_certificate`, the inequality
`(D + 1)^v ≤ J` alone guarantees that the specialized system has no common zero. -/
theorem not_exists_common_zero_radix_of_certificate (f : κ → MvPolynomial τ (MvPolynomial σ ℤ))
    {δ H D v J : ℕ} (hδ : ∀ ν α i, ((f ν).coeff α).degreeOf i ≤ δ)
    (hH : ∀ ν α, Radix.l1Norm ((f ν).coeff α) ≤ H) (hH1 : 1 ≤ H) {K : Type*} [Field K]
    (φ : MvPolynomial σ ℤ →+* K) (hφ : Function.Injective φ)
    (hcert : ∃ g : κ → MvPolynomial τ K, ∑ ν, g ν * map φ (f ν) = 1 ∧
      ∀ ν, (g ν).totalDegree + (f ν).totalDegree ≤ D)
    (hv : Fintype.card τ ≤ v) (hJ : (D + 1) ^ v ≤ J) (ι : σ → ℕ) (hι : Function.Injective ι)
    (S : Type*) [CommRing S] [CharZero S] :
    ¬ ∃ w : τ → S, ∀ ν,
      aeval w (map (eval (radixPoint (radixExp δ J) (radixBase J H) ι)) (f ν)) = 0 :=
  not_exists_common_zero_of_certificate f hδ hH hH1 φ hφ hcert hv hJ (mul_lt_radixExp δ J)
    (factorial_mul_pow_lt_radixBase J H) ι hι S

end Specialize

/-! ## The qualitative form -/

section Qualitative

variable {σ τ κ : Type*} [Fintype τ] [Fintype κ]

/-- The weak Nullstellensatz in certificate form. Polynomials over an algebraically closed field
`K` in finitely many variables without a common zero in `K` generate the unit ideal. -/
theorem one_mem_span_of_isAlgClosed {K : Type*} [Field K] [IsAlgClosed K] {ρ η : Type*}
    [Finite ρ] (f : η → MvPolynomial ρ K) (h : ¬ ∃ w : ρ → K, ∀ ν, eval w (f ν) = 0) :
    (1 : MvPolynomial ρ K) ∈ Ideal.span (Set.range f) := by
  set I := Ideal.span (Set.range f)
  have hz : zeroLocus K I = ∅ := by
    ext w
    simp only [Set.mem_empty_iff_false, iff_false, mem_zeroLocus_iff]
    intro hw
    refine h ⟨w, fun ν => ?_⟩
    exact hw (f ν) (Ideal.subset_span ⟨ν, rfl⟩)
  have htop : I.radical = ⊤ := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), hz, vanishingIdeal_empty]
  rw [Ideal.radical_eq_top] at htop
  rw [htop]
  exact Submodule.mem_top

/-- A certificate of some degree exists. Let `φ` embed `ℤ[z]` into an algebraically closed field
`K`, and suppose the `f_ν` have no common zero over `K`. Then `∑ ν, g_ν f_ν = 1` over `K` for
some `g_ν`, and some `D` bounds every `deg g_ν + deg f_ν`. -/
theorem exists_certificate_of_isAlgClosed (f : κ → MvPolynomial τ (MvPolynomial σ ℤ))
    {K : Type*} [Field K] [IsAlgClosed K] (φ : MvPolynomial σ ℤ →+* K)
    (hno : ¬ ∃ w : τ → K, ∀ ν, eval w (map φ (f ν)) = 0) :
    ∃ D, ∃ g : κ → MvPolynomial τ K, ∑ ν, g ν * map φ (f ν) = 1 ∧
      ∀ ν, (g ν).totalDegree + (f ν).totalDegree ≤ D := by
  obtain ⟨g, hg⟩ := Ideal.mem_span_range_iff_exists_fun.mp
    (one_mem_span_of_isAlgClosed (fun ν => map φ (f ν)) hno)
  exact ⟨univ.sup fun ν => (g ν).totalDegree + (f ν).totalDegree, g, hg, fun ν =>
    le_sup (f := fun ν => (g ν).totalDegree + (f ν).totalDegree) (mem_univ ν)⟩

/-- The qualitative form. Let `f_ν` be polynomials in the unknowns `w_j`, `j ∈ τ`, with
coefficients in `ℤ[z]`, and let `φ` embed `ℤ[z]` into an algebraically closed field `K`.
Suppose the `f_ν` have no common zero over `K`. Then there is a threshold `J₀` with the
following property. Let `J ≥ J₀`, let every coefficient of every `f_ν` have degree at most `δ`
in each parameter and coefficient norm at most `H ≥ 1`, and let `ι` number the parameters
injectively. Then the `f_ν`, specialized at `z_i = B^{E^{ι i}}` with `E = δ J + 1` and
`B = 2 (J H)^J + 1`, have no common zero in any commutative ring of characteristic zero. -/
theorem exists_radix_threshold (f : κ → MvPolynomial τ (MvPolynomial σ ℤ)) {K : Type*}
    [Field K] [IsAlgClosed K] (φ : MvPolynomial σ ℤ →+* K) (hφ : Function.Injective φ)
    (hno : ¬ ∃ w : τ → K, ∀ ν, eval w (map φ (f ν)) = 0) :
    ∃ J₀ : ℕ, ∀ J, J₀ ≤ J → ∀ δ H : ℕ, (∀ ν α i, ((f ν).coeff α).degreeOf i ≤ δ) →
      (∀ ν α, Radix.l1Norm ((f ν).coeff α) ≤ H) → 1 ≤ H →
      ∀ ι : σ → ℕ, Function.Injective ι → ∀ (S : Type u) [CommRing S] [CharZero S],
        ¬ ∃ w : τ → S, ∀ ν,
          aeval w (map (eval (radixPoint (radixExp δ J) (radixBase J H) ι)) (f ν)) = 0 := by
  obtain ⟨D, hcert⟩ := exists_certificate_of_isAlgClosed f φ hno
  exact ⟨(D + 1) ^ Fintype.card τ, fun J hJ δ H hδ hH hH1 ι hι S _ _ =>
    not_exists_common_zero_radix_of_certificate f hδ hH hH1 φ hφ hcert le_rfl hJ ι hι S⟩

end Qualitative

/-! ## The explicit form -/

section Explicit

variable {σ τ κ : Type*} [Fintype τ] [Fintype κ]

/-- Certificates of degree at most `(2d)^{2^v} + d` under the hypothesis
`EffectiveCertificateBound`. Let `φ` embed `ℤ[z]` into an algebraically closed field `K`, and let
`f_ν` be polynomials in at most `v` unknowns of total degree at most `d` in the unknowns, without
a common zero over `K`. Then `∑ ν, g_ν f_ν = 1` over `K` with
`deg g_ν + deg f_ν ≤ (2d)^{2^v} + d`. The hypothesis holds by
`OpenTanuki.effectiveCertificateBound`, and `exists_certificate_of_totalDegree_le` in
`OpenTanuki.Algebra.SpecializationExplicit` states the result without it. -/
theorem exists_certificate_of_effectiveCertificateBound (hEff : EffectiveCertificateBound.{u})
    (f : κ → MvPolynomial τ (MvPolynomial σ ℤ)) {d v : ℕ} (hd : ∀ ν, (f ν).totalDegree ≤ d)
    (hv : Fintype.card τ ≤ v) {K : Type u} [Field K] [IsAlgClosed K]
    (φ : MvPolynomial σ ℤ →+* K) (hno : ¬ ∃ w : τ → K, ∀ ν, eval w (map φ (f ν)) = 0) :
    ∃ g : κ → MvPolynomial τ K, ∑ ν, g ν * map φ (f ν) = 1 ∧
      ∀ ν, (g ν).totalDegree + (f ν).totalDegree ≤ (2 * d) ^ (2 ^ v) + d := by
  obtain ⟨g, hg, hdeg⟩ := hEff.exists_certificate (fun ν => map φ (f ν))
    (fun ν => (totalDegree_map_le φ _).trans (hd ν)) (one_mem_span_of_isAlgClosed _ hno)
  refine ⟨g, hg, fun ν => Nat.add_le_add ((hdeg ν).trans ?_) (hd ν)⟩
  rcases Nat.eq_zero_or_pos (2 * d) with h0 | hpos
  · rw [h0, zero_pow (by positivity), zero_pow (by positivity)]
  · exact Nat.pow_le_pow_right hpos (Nat.pow_le_pow_right two_pos hv)

/-- The explicit form for any `J ≥ ((2d)^{2^v} + d + 1)^v`. Assume `EffectiveCertificateBound`.
Let `φ` embed `ℤ[z]` into an algebraically closed field `K`, and let `f_ν` be polynomials
in at most `v` unknowns, of total degree at most `d` in the unknowns, with coefficients of
degree at most `δ` in each parameter and coefficient norm at most `H ≥ 1`. Suppose the `f_ν`
have no common zero over `K`. Then for `E = δ J + 1`, `B = 2 (J H)^J + 1` and an injective
numbering `ι` of the parameters, the `f_ν` specialized at `z_i = B^{E^{ι i}}` have no common
zero in any commutative ring of characteristic zero. The hypothesis holds by
`OpenTanuki.effectiveCertificateBound`, and `not_exists_common_zero_radix_of_certificateRows_le`
in `OpenTanuki.Algebra.SpecializationExplicit` states the result without it. -/
theorem not_exists_common_zero_of_effectiveCertificateBound (hEff : EffectiveCertificateBound.{u})
    (f : κ → MvPolynomial τ (MvPolynomial σ ℤ)) {d v δ H J : ℕ}
    (hd : ∀ ν, (f ν).totalDegree ≤ d) (hδ : ∀ ν α i, ((f ν).coeff α).degreeOf i ≤ δ)
    (hH : ∀ ν α, Radix.l1Norm ((f ν).coeff α) ≤ H) (hH1 : 1 ≤ H) (hv : Fintype.card τ ≤ v)
    (hJ : ((2 * d) ^ (2 ^ v) + d + 1) ^ v ≤ J) {K : Type u} [Field K] [IsAlgClosed K]
    (φ : MvPolynomial σ ℤ →+* K) (hφ : Function.Injective φ)
    (hno : ¬ ∃ w : τ → K, ∀ ν, eval w (map φ (f ν)) = 0) (ι : σ → ℕ)
    (hι : Function.Injective ι) (S : Type*) [CommRing S] [CharZero S] :
    ¬ ∃ w : τ → S, ∀ ν,
      aeval w (map (eval (radixPoint (radixExp δ J) (radixBase J H) ι)) (f ν)) = 0 :=
  not_exists_common_zero_radix_of_certificate f hδ hH hH1 φ hφ
    (exists_certificate_of_effectiveCertificateBound hEff f hd hv φ hno) hv hJ ι hι S

/-- `3 v ≤ 2^v` for `v ≥ 4`. -/
theorem three_mul_le_two_pow {v : ℕ} (hv : 4 ≤ v) : 3 * v ≤ 2 ^ v := by
  induction v, hv using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [pow_succ]
    omega

/-- `6^k + 4 ≤ 8^k` for `k ≥ 2`. -/
theorem six_pow_add_four_le {k : ℕ} (hk : 2 ≤ k) : 6 ^ k + 4 ≤ 8 ^ k := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  have h₁ : 6 ^ j ≤ 8 ^ j := Nat.pow_le_pow_left (by norm_num) j
  have h₂ : 1 ≤ 8 ^ j := Nat.one_le_pow _ _ (by norm_num)
  rw [pow_add, pow_add]
  norm_num
  omega

/-- The exponent bound fits Hermann's degree bound. For `d ≤ 3` and `v ≥ 4`,
`((2d)^{2^v} + d + 1)^v ≤ 2^{4^v}`. Indeed `(2d)^{2^v} + d + 1 ≤ 8^{2^v} = 2^{3 · 2^v}`, and
`3 v · 2^v ≤ 4^v` because `3 v ≤ 2^v`. -/
theorem certificateRows_le_exponentBound {d v : ℕ} (hd : d ≤ 3) (hv : 4 ≤ v) :
    ((2 * d) ^ (2 ^ v) + d + 1) ^ v ≤ exponentBound v := by
  have hk : 2 ≤ 2 ^ v := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ v := Nat.pow_le_pow_right two_pos (by omega)
  have hbase : (2 * d) ^ (2 ^ v) + d + 1 ≤ 8 ^ (2 ^ v) := by
    have h₁ : (2 * d) ^ (2 ^ v) ≤ 6 ^ (2 ^ v) := Nat.pow_le_pow_left (by omega) _
    have h₂ := six_pow_add_four_le hk
    omega
  have hexp : 3 * (2 ^ v * v) ≤ 4 ^ v := by
    have h4 : 4 ^ v = 2 ^ v * 2 ^ v := by
      rw [← mul_pow]
      norm_num
    rw [h4]
    have := Nat.mul_le_mul_left (2 ^ v) (three_mul_le_two_pow hv)
    calc 3 * (2 ^ v * v) = 2 ^ v * (3 * v) := by ring
      _ ≤ 2 ^ v * 2 ^ v := this
  calc ((2 * d) ^ (2 ^ v) + d + 1) ^ v ≤ (8 ^ (2 ^ v)) ^ v := Nat.pow_le_pow_left hbase v
    _ = 2 ^ (3 * (2 ^ v * v)) := by
        rw [← pow_mul, show (8 : ℕ) = 2 ^ 3 by norm_num, ← pow_mul]
    _ ≤ 2 ^ (4 ^ v) := Nat.pow_le_pow_right two_pos hexp

/-- The explicit form at `J = 2^{4^v}`. Assume `EffectiveCertificateBound`. Let `φ` embed
`ℤ[z]` into an algebraically closed field `K`, and let `f_ν` be polynomials in at most `v ≥ 4`
unknowns, of total degree at most `d ≤ 3` in the unknowns, with coefficients of degree at most
`δ` in each parameter and coefficient norm at most `H ≥ 1`. Suppose the `f_ν` have no common
zero over `K`. Let `J = 2^{4^v}`, `E = δ J + 1` and `B = 2 (J H)^J + 1`, and let `ι` number the
parameters injectively. Then the `f_ν` specialized at `z_i = B^{E^{ι i}}` have no common zero
in any commutative ring of characteristic zero. The hypothesis holds by
`OpenTanuki.effectiveCertificateBound`, and `not_exists_common_zero_radix_exponentBound` in
`OpenTanuki.Algebra.SpecializationExplicit` states the result without it. -/
theorem not_exists_common_zero_exponentBound (hEff : EffectiveCertificateBound.{u})
    (f : κ → MvPolynomial τ (MvPolynomial σ ℤ)) {d v δ H : ℕ}
    (hd : ∀ ν, (f ν).totalDegree ≤ d) (hd3 : d ≤ 3)
    (hδ : ∀ ν α i, ((f ν).coeff α).degreeOf i ≤ δ)
    (hH : ∀ ν α, Radix.l1Norm ((f ν).coeff α) ≤ H) (hH1 : 1 ≤ H) (hv : Fintype.card τ ≤ v)
    (hv4 : 4 ≤ v) {K : Type u} [Field K] [IsAlgClosed K] (φ : MvPolynomial σ ℤ →+* K)
    (hφ : Function.Injective φ) (hno : ¬ ∃ w : τ → K, ∀ ν, eval w (map φ (f ν)) = 0)
    (ι : σ → ℕ) (hι : Function.Injective ι) (S : Type*) [CommRing S] [CharZero S] :
    ¬ ∃ w : τ → S, ∀ ν, aeval w (map (eval (radixPoint (radixExp δ (exponentBound v))
      (radixBase (exponentBound v) H) ι)) (f ν)) = 0 :=
  not_exists_common_zero_of_effectiveCertificateBound hEff f hd hδ hH hH1 hv
    (certificateRows_le_exponentBound hd3 hv4) φ hφ hno ι hι S

end Explicit

/-! ## The generic field -/

section Generic

variable (σ : Type*)

/-- The embedding of `ℤ[z]` into the algebraic closure of the field `ℚ(z)` of rational
functions in the parameters `z_i`, `i ∈ σ`. -/
noncomputable def genericEmbedding : MvPolynomial σ ℤ →+* RatFuncClosure ℚ σ :=
  (algebraMap (FractionRing (MvPolynomial σ ℚ)) (RatFuncClosure ℚ σ)).comp
    ((algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ))).comp
      (map (Int.castRingHom ℚ)))

theorem genericEmbedding_injective : Function.Injective (genericEmbedding σ) :=
  (algebraMap (FractionRing (MvPolynomial σ ℚ)) (RatFuncClosure ℚ σ)).injective.comp
    ((IsFractionRing.injective _ _).comp (map_injective _ (Int.castRingHom ℚ).injective_int))

/-- The embedding sends the parameter `z_j` to the variable `z_j` of the algebraic closure. -/
theorem genericEmbedding_X (j : σ) : genericEmbedding σ (X j) = closureVar ℚ σ j := by
  simp [genericEmbedding, closureVar]

variable {σ} {τ κ : Type*} [Fintype τ] [Fintype κ]

/-- The qualitative form over the algebraic closure of `ℚ(z)`: if the `f_ν` have no common zero
there, the conclusion of `exists_radix_threshold` holds. -/
theorem exists_radix_threshold_generic (f : κ → MvPolynomial τ (MvPolynomial σ ℤ))
    (hno : ¬ ∃ w : τ → RatFuncClosure ℚ σ, ∀ ν, eval w (map (genericEmbedding σ) (f ν)) = 0) :
    ∃ J₀ : ℕ, ∀ J, J₀ ≤ J → ∀ δ H : ℕ, (∀ ν α i, ((f ν).coeff α).degreeOf i ≤ δ) →
      (∀ ν α, Radix.l1Norm ((f ν).coeff α) ≤ H) → 1 ≤ H →
      ∀ ι : σ → ℕ, Function.Injective ι → ∀ (S : Type u) [CommRing S] [CharZero S],
        ¬ ∃ w : τ → S, ∀ ν,
          aeval w (map (eval (radixPoint (radixExp δ J) (radixBase J H) ι)) (f ν)) = 0 :=
  exists_radix_threshold f (genericEmbedding σ) (genericEmbedding_injective σ) hno

/-- The explicit form over the algebraic closure of `ℚ(z)`, at `J = 2^{4^v}`. Under
`EffectiveCertificateBound`, the conclusion of `not_exists_common_zero_exponentBound` holds when
the `f_ν` have no common zero there. The hypothesis holds by
`OpenTanuki.effectiveCertificateBound`, and `not_exists_common_zero_radix_exponentBound_generic`
in `OpenTanuki.Algebra.SpecializationExplicit` states the result without it. -/
theorem not_exists_common_zero_exponentBound_generic {σ : Type u}
    (hEff : EffectiveCertificateBound.{u}) (f : κ → MvPolynomial τ (MvPolynomial σ ℤ))
    {d v δ H : ℕ} (hd : ∀ ν, (f ν).totalDegree ≤ d) (hd3 : d ≤ 3)
    (hδ : ∀ ν α i, ((f ν).coeff α).degreeOf i ≤ δ)
    (hH : ∀ ν α, Radix.l1Norm ((f ν).coeff α) ≤ H) (hH1 : 1 ≤ H) (hv : Fintype.card τ ≤ v)
    (hv4 : 4 ≤ v)
    (hno : ¬ ∃ w : τ → RatFuncClosure ℚ σ, ∀ ν, eval w (map (genericEmbedding σ) (f ν)) = 0)
    (ι : σ → ℕ) (hι : Function.Injective ι) (S : Type*) [CommRing S] [CharZero S] :
    ¬ ∃ w : τ → S, ∀ ν, aeval w (map (eval (radixPoint (radixExp δ (exponentBound v))
      (radixBase (exponentBound v) H) ι)) (f ν)) = 0 :=
  not_exists_common_zero_exponentBound hEff f hd hd3 hδ hH hH1 hv hv4 (genericEmbedding σ)
    (genericEmbedding_injective σ) hno ι hι S

end Generic

end OpenTanuki.Specialization
