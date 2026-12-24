import OpenTanuki.AlgebraicGroups.Spin
import OpenTanuki.AlgebraicGroups.ClassicalLie

/-! The Lie algebra of the Spin group.

Let `ε : Fin m → R` with `2` and the `ε_i` invertible. Over a coefficient algebra `S`, the Lie
algebra of `spinGroup ε` consists of the left multiplications `L_ξ` by the elements `ξ` of the
Clifford algebra over `S` that are even, satisfy `ξ̄ = -ξ`, and have `ξ v - v ξ` a vector for every
vector `v` (`mem_lieAlgebra_spinGroup`). For such `ξ`, let `adMatrix ξ` be the matrix of the
commutator `v ↦ ξ v - v ξ` on vectors. It is skew-adjoint for `diag(ε)`, the covering map sends
`1 + δ L_ξ` over the dual numbers `S[δ]` to `1 + δ adMatrix ξ` (`spinCovering_tangentUnit`), and
`L_ξ ↦ adMatrix ξ` is an isomorphism of Lie algebras onto the Lie algebra of the isometry group of
`diag(ε)` (`spinLieEquiv`). Its inverse sends `M` to `L_ξ` with
`ξ := ¼ ∑_{a,b} M_ab ε_b⁻¹ e_a e_b` (`bivectorOf`). For `ε = (1, …, 1)` over a field in which `2` is
invertible, this identifies the Lie algebra of `Spin_m` with the catalogue's `so_m(F)`
(`lieAlgebraEquiv_Spin`), and `L_{e_i e_j / 2}` corresponds to the basis element
`A_ij := E_ij - E_ji`. -/

namespace OpenTanuki.AlgebraicGroups

open Matrix Catalogue TrivSqZeroExt

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

namespace Clifford

section Commutator

variable {R : Type*} [CommRing R] {m : ℕ} {ε : Fin m → R}

theorem leftMatrix_add (x y : StructAlg R (Blade.tensor ε)) :
    leftMatrix (x + y) = leftMatrix x + leftMatrix y := by
  ext i j
  change ((x + y) * StructAlg.basis j : StructAlg R (Blade.tensor ε)) i =
    (x * StructAlg.basis j : StructAlg R (Blade.tensor ε)) i +
      (y * StructAlg.basis j : StructAlg R (Blade.tensor ε)) i
  rw [add_mul, StructAlg.add_apply]

theorem leftMatrix_sub (x y : StructAlg R (Blade.tensor ε)) :
    leftMatrix (x - y) = leftMatrix x - leftMatrix y := by
  ext i j
  change ((x - y) * StructAlg.basis j : StructAlg R (Blade.tensor ε)) i =
    (x * StructAlg.basis j : StructAlg R (Blade.tensor ε)) i -
      (y * StructAlg.basis j : StructAlg R (Blade.tensor ε)) i
  rw [sub_mul, StructAlg.sub_apply]

theorem leftMatrix_zero : leftMatrix (0 : StructAlg R (Blade.tensor ε)) = 0 := by
  ext i j
  change ((0 : StructAlg R (Blade.tensor ε)) * StructAlg.basis j :
    StructAlg R (Blade.tensor ε)) i = 0
  rw [zero_mul, StructAlg.zero_apply]

/-- The matrix of the commutator `v ↦ ξ v - v ξ` on vectors: its column `k` holds the coordinates
of `ξ e_k - e_k ξ` at the generators. -/
noncomputable def adMatrix (ξ : StructAlg R (Blade.tensor ε)) : Matrix (Fin m) (Fin m) R :=
  fun j k => (ξ * gen k - gen k * ξ : StructAlg R (Blade.tensor ε)) (Blade.vector m j)

/-- The element `ξ` lies in the Lie algebra of the Spin group: it is even, `ξ̄ = -ξ`, and its
commutator `ξ e_i - e_i ξ` with every generator is a vector. -/
def IsSpinLie (ξ : StructAlg R (Blade.tensor ε)) : Prop :=
  IsEven ξ ∧ conjugation ξ = -ξ ∧ ∀ i, IsVector (ξ * gen i - gen i * ξ)

variable {ξ η : StructAlg R (Blade.tensor ε)}

theorem adMatrix_add (ξ η : StructAlg R (Blade.tensor ε)) :
    adMatrix (ξ + η) = adMatrix ξ + adMatrix η := by
  ext j k
  simp only [adMatrix, Matrix.add_apply, add_mul, mul_add, StructAlg.sub_apply,
    StructAlg.add_apply]
  ring

theorem adMatrix_sub (ξ η : StructAlg R (Blade.tensor ε)) :
    adMatrix (ξ - η) = adMatrix ξ - adMatrix η := by
  ext j k
  simp only [adMatrix, Matrix.sub_apply, sub_mul, mul_sub, StructAlg.sub_apply]
  ring

theorem adMatrix_smul (c : R) (ξ : StructAlg R (Blade.tensor ε)) :
    adMatrix (c • ξ) = c • adMatrix ξ := by
  ext j k
  simp only [adMatrix, Matrix.smul_apply, smul_mul_assoc, mul_smul_comm, ← smul_sub,
    StructAlg.smul_apply, smul_eq_mul]

/-- When `ξ e_i - e_i ξ` is a vector for every generator, `ξ v - v ξ` is the vector with
coordinates `adMatrix ξ *ᵥ v`. -/
theorem mul_vec_sub_vec_mul (hξ : ∀ i, IsVector (ξ * gen i - gen i * ξ)) (v : Fin m → R) :
    ξ * vec v - vec v * ξ = vec (adMatrix ξ *ᵥ v) := by
  have hcol : ∀ i, ξ * gen i - gen i * ξ = vec fun j => adMatrix ξ j i := fun i => (hξ i).eq_vec
  rw [vec_eq_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
  simp only [mul_smul_comm, smul_mul_assoc, ← smul_sub, hcol, ← map_smul, ← map_sum]
  congr 1
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

/-- The commutator with an element `ξ` whose commutators with vectors are vectors is skew-adjoint
for the form `∑ ε_i v_i w_i`, when `2` is invertible:
`(adMatrix ξ)ᵀ diag(ε) = -diag(ε) adMatrix ξ`. -/
theorem isSkewAdjoint_adMatrix [Invertible (2 : R)] (hξ : ∀ i, IsVector (ξ * gen i - gen i * ξ)) :
    (Matrix.diagonal ε).IsSkewAdjoint (adMatrix ξ) := by
  have key : ∀ u w : Fin m → R, 2 * ∑ i, ε i * (adMatrix ξ *ᵥ u) i * w i +
      2 * ∑ i, ε i * u i * (adMatrix ξ *ᵥ w) i = 0 := by
    intro u w
    refine smul_one_injective (ε := ε) ?_
    rw [add_smul, zero_smul, ← vec_mul_vec_add_vec_mul, ← vec_mul_vec_add_vec_mul,
      ← mul_vec_sub_vec_mul hξ, ← mul_vec_sub_vec_mul hξ]
    have h := vec_mul_vec_add_vec_mul (ε := ε) u w
    calc (ξ * vec u - vec u * ξ) * vec w + vec w * (ξ * vec u - vec u * ξ) +
          (vec u * (ξ * vec w - vec w * ξ) + (ξ * vec w - vec w * ξ) * vec u)
        = ξ * (vec u * vec w + vec w * vec u) - (vec u * vec w + vec w * vec u) * ξ := by
          noncomm_ring
      _ = 0 := by rw [h, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, sub_self]
  show (adMatrix ξ)ᵀ * Matrix.diagonal ε = Matrix.diagonal ε * -adMatrix ξ
  ext a b
  have h := key (Pi.single a 1) (Pi.single b 1)
  have hc : ∀ c i, (adMatrix ξ).col c i = adMatrix ξ i c := fun _ _ => rfl
  rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one] at h
  simp only [hc, Pi.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  have h2 := congrArg (⅟2 * ·) h
  simp only [mul_add, ← mul_assoc, invOf_mul_self, one_mul, mul_zero] at h2
  rw [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.neg_apply]
  linear_combination h2

/-- The commutator matrices of elements whose commutators with vectors are vectors respect the
brackets: `adMatrix (ξη - ηξ) = [adMatrix ξ, adMatrix η]`. -/
theorem adMatrix_mul_sub_mul (hξ : ∀ i, IsVector (ξ * gen i - gen i * ξ))
    (hη : ∀ i, IsVector (η * gen i - gen i * η)) :
    adMatrix (ξ * η - η * ξ) = adMatrix ξ * adMatrix η - adMatrix η * adMatrix ξ := by
  ext j k
  have e : (ξ * η - η * ξ) * gen k - gen k * (ξ * η - η * ξ) =
      (ξ * (η * gen k - gen k * η) - (η * gen k - gen k * η) * ξ) -
        (η * (ξ * gen k - gen k * ξ) - (ξ * gen k - gen k * ξ) * η) := by noncomm_ring
  have hk : ∀ ζ : StructAlg R (Blade.tensor ε), (∀ i, IsVector (ζ * gen i - gen i * ζ)) →
      ζ * gen k - gen k * ζ = vec (adMatrix ζ *ᵥ Pi.single k 1) := fun ζ hζ => by
    rw [gen_eq_vec]
    exact mul_vec_sub_vec_mul hζ _
  change ((ξ * η - η * ξ) * gen k - gen k * (ξ * η - η * ξ) : StructAlg R (Blade.tensor ε))
    (Blade.vector m j) = _
  rw [e, hk η hη, hk ξ hξ, mul_vec_sub_vec_mul hξ, mul_vec_sub_vec_mul hη, ← map_sub,
    vec_apply_vector, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.sub_mulVec,
    Matrix.mulVec_single_one]
  rfl

/-- An element of the Lie algebra of the Spin group with vanishing commutator matrix is zero, when
`2` and the coefficients `ε_i` are invertible. -/
theorem IsSpinLie.eq_zero_of_adMatrix_eq_zero [Invertible (2 : R)] (hε : ∀ i, IsUnit (ε i))
    (hξ : IsSpinLie ξ) (h : adMatrix ξ = 0) : ξ = 0 := by
  have hcomm : ∀ i, gradeInvolution ξ * gen i = gen i * ξ := fun i => by
    have e := mul_vec_sub_vec_mul hξ.2.2 (Pi.single i 1)
    rw [h, Matrix.zero_mulVec, map_zero, ← gen_eq_vec, sub_eq_zero] at e
    rw [hξ.1.gradeInvolution_eq, e]
  have hs := eq_smul_one_of_gradeInvolution_mul_gen hε hcomm
  have hc := hξ.2.1
  rw [hs, map_smul, conjugation_one, ← neg_smul] at hc
  have h0 := smul_one_injective (ε := ε) hc
  have h1 : ξ ⟨0, Nat.two_pow_pos m⟩ = 0 := by
    have h2 : (2 : R) * ξ ⟨0, Nat.two_pow_pos m⟩ = 0 := by linear_combination h0
    have h3 := congrArg (⅟2 * ·) h2
    simpa only [← mul_assoc, invOf_mul_self, one_mul, mul_zero] using h3
  rw [hs, h1, zero_smul]

theorem IsSpinLie.smul (hξ : IsSpinLie ξ) (c : R) : IsSpinLie (c • ξ) :=
  ⟨fun a ha => by rw [StructAlg.smul_apply, hξ.1 a ha, mul_zero],
    by rw [map_smul, hξ.2.1, smul_neg],
    fun i a ha => by
      rw [smul_mul_assoc, mul_smul_comm, ← smul_sub, StructAlg.smul_apply, hξ.2.2 i a ha,
        mul_zero]⟩

/-! ### Products of two generators -/

/-- The anticommutator of two generators: `e_i e_j + e_j e_i = 2 ε_j δ_ij`. -/
theorem gen_mul_gen_add_gen_mul_eq (i j : Fin m) :
    (gen i * gen j + gen j * gen i : StructAlg R (Blade.tensor ε)) =
      (if i = j then 2 * ε j else 0) • 1 := by
  split_ifs with h
  · subst h
    rw [gen_mul_self, ← add_smul, two_mul]
  · rw [gen_mul_gen_add_gen_mul h, zero_smul]

/-- The commutator of a product of two generators with a generator is a vector:
`e_a e_b e_k - e_k e_a e_b = 2 ε_k (δ_bk e_a - δ_ak e_b)`. -/
theorem gen_mul_gen_mul_gen_sub (a b k : Fin m) :
    (gen a * gen b * gen k - gen k * (gen a * gen b) : StructAlg R (Blade.tensor ε)) =
      vec ((if b = k then 2 * ε k else 0) • Pi.single a 1 -
        (if a = k then 2 * ε k else 0) • Pi.single b 1) := by
  rw [show (gen a * gen b * gen k - gen k * (gen a * gen b) : StructAlg R (Blade.tensor ε)) =
      gen a * (gen b * gen k + gen k * gen b) - (gen a * gen k + gen k * gen a) * gen b by
        noncomm_ring,
    gen_mul_gen_add_gen_mul_eq, gen_mul_gen_add_gen_mul_eq, mul_smul_comm, mul_one, smul_mul_assoc,
    one_mul, map_sub, map_smul, map_smul, ← gen_eq_vec, ← gen_eq_vec]

/-- A product of two generators is even. -/
theorem isEven_gen_mul_gen (a b : Fin m) : IsEven (gen a * gen b : StructAlg R (Blade.tensor ε)) :=
  fun k hk => by
    rw [gen, gen, basis_mul_basis, StructAlg.smul_apply, StructAlg.basis_apply]
    split_ifs with h
    · exfalso
      have h2 := grade_xor_cast (m := m) (Blade.vector m a : ℕ) (Blade.vector m b : ℕ)
      rw [grade_vector, grade_vector, ← xorIdx_val, h, Nat.cast_one] at h2
      have h0 : ((Blade.grade m (k : ℕ) : ℕ) : ZMod 2) = 0 := h2.trans (by decide)
      exact (Nat.not_even_iff_odd.mpr hk) ((ZMod.natCast_eq_zero_iff_even).mp h0)
    · rw [mul_zero]

/-- The matrix of the commutator with `e_a e_b` on vectors: `2 ε_b E_ab - 2 ε_a E_ba`. -/
theorem adMatrix_gen_mul_gen (a b : Fin m) :
    adMatrix (gen a * gen b : StructAlg R (Blade.tensor ε)) =
      Matrix.single a b (2 * ε b) - Matrix.single b a (2 * ε a) := by
  ext j k
  change (gen a * gen b * gen k - gen k * (gen a * gen b) : StructAlg R (Blade.tensor ε))
    (Blade.vector m j) = _
  rw [gen_mul_gen_mul_gen_sub, vec_apply_vector]
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, Matrix.sub_apply,
    Matrix.single_apply, @eq_comm _ a j, @eq_comm _ b j]
  by_cases h1 : b = k <;> by_cases h2 : j = a <;> by_cases h3 : a = k <;> by_cases h4 : j = b <;>
    simp_all

/-- A product `e_a e_b` of two distinct generators lies in the Lie algebra of the Spin group. -/
theorem isSpinLie_gen_mul_gen {a b : Fin m} (hab : a ≠ b) :
    IsSpinLie (gen a * gen b : StructAlg R (Blade.tensor ε)) :=
  ⟨isEven_gen_mul_gen a b,
    by rw [conjugation_mul, conjugation_gen, conjugation_gen, neg_mul_neg, eq_neg_iff_add_eq_zero,
      add_comm, gen_mul_gen_add_gen_mul hab],
    fun k => by rw [gen_mul_gen_mul_gen_sub]; exact isVector_vec _⟩

/-! ### The bivector of a skew-adjoint matrix -/

/-- The bivector `¼ ∑_{a,b} M_ab ε'_b e_a e_b` of a matrix `M`, for `ε'` the inverses of the
coefficients. -/
noncomputable def bivectorOf [Invertible (2 : R)] (ε' : Fin m → R) (M : Matrix (Fin m) (Fin m) R) :
    StructAlg R (Blade.tensor ε) :=
  ∑ a, ∑ b, (⅟2 * ⅟2 * M a b * ε' b) • (gen a * gen b)

variable [Invertible (2 : R)] {ε' : Fin m → R} {M : Matrix (Fin m) (Fin m) R}

omit [Invertible (2 : R)] in
private theorem skew_entry (hM : (Matrix.diagonal ε).IsSkewAdjoint M) (a b : Fin m) :
    M b a * ε b = -(ε a * M a b) := by
  have h := congrFun (congrFun hM a) b
  rwa [Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_mul, Matrix.neg_apply,
    mul_neg] at h

/-- The commutator of the bivector of a matrix `M` skew-adjoint for `diag(ε)` with the generator
`e_k` is the vector with the coordinates of the column `k` of `M`. -/
theorem bivectorOf_mul_gen_sub (hε' : ∀ i, ε' i * ε i = 1)
    (hM : (Matrix.diagonal ε).IsSkewAdjoint M) (k : Fin m) :
    (bivectorOf ε' M * gen k - gen k * bivectorOf ε' M : StructAlg R (Blade.tensor ε)) =
      vec fun a => M a k := by
  simp only [bivectorOf, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
    ← Finset.sum_sub_distrib, ← smul_sub, gen_mul_gen_mul_gen_sub, ← map_smul, ← map_sum]
  congr 1
  funext j
  simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_apply, smul_eq_mul,
    mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero]
  simp only [Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
    Finset.sum_ite_irrel, Finset.sum_const_zero]
  linear_combination (2 * ⅟2 ^ 2 * M j k) * hε' k - (2 * ⅟2 ^ 2 * ε' j) * skew_entry hM j k +
    (2 * ⅟2 ^ 2 * M j k) * hε' j + ((2 * ⅟2 + 1) * M j k) * invOf_mul_self (2 : R)

theorem isEven_bivectorOf : IsEven (bivectorOf ε' M : StructAlg R (Blade.tensor ε)) := by
  intro k hk
  rw [bivectorOf, StructAlg.sum_apply]
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [StructAlg.sum_apply]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [StructAlg.smul_apply, isEven_gen_mul_gen a b k hk, mul_zero]

theorem conjugation_bivectorOf (hε' : ∀ i, ε' i * ε i = 1)
    (hM : (Matrix.diagonal ε).IsSkewAdjoint M) :
    conjugation (bivectorOf ε' M : StructAlg R (Blade.tensor ε)) = -bivectorOf ε' M := by
  simp only [bivectorOf, map_sum, map_smul, conjugation_mul, conjugation_gen, neg_mul_neg]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← neg_smul]
  congr 1
  linear_combination (⅟2 ^ 2 * ε' a * ε' b) * skew_entry hM a b -
    (⅟2 ^ 2 * M b a * ε' a) * hε' b - (⅟2 ^ 2 * M a b * ε' b) * hε' a

/-- The bivector of a matrix skew-adjoint for `diag(ε)` lies in the Lie algebra of the Spin
group. -/
theorem isSpinLie_bivectorOf (hε' : ∀ i, ε' i * ε i = 1)
    (hM : (Matrix.diagonal ε).IsSkewAdjoint M) :
    IsSpinLie (bivectorOf ε' M : StructAlg R (Blade.tensor ε)) :=
  ⟨isEven_bivectorOf, conjugation_bivectorOf hε' hM, fun k => by
    rw [bivectorOf_mul_gen_sub hε' hM]
    exact isVector_vec _⟩

/-- The commutator matrix of the bivector of a matrix `M` skew-adjoint for `diag(ε)` is `M`. -/
theorem adMatrix_bivectorOf (hε' : ∀ i, ε' i * ε i = 1)
    (hM : (Matrix.diagonal ε).IsSkewAdjoint M) :
    adMatrix (bivectorOf ε' M : StructAlg R (Blade.tensor ε)) = M := by
  ext j k
  change (bivectorOf ε' M * gen k - gen k * bivectorOf ε' M : StructAlg R (Blade.tensor ε))
    (Blade.vector m j) = M j k
  rw [bivectorOf_mul_gen_sub hε' hM, vec_apply_vector]

end Commutator

/-! ### The Clifford algebra over the dual numbers -/

section DualNumber

variable {m : ℕ} {S : Type*} [CommRing S] {ε : Fin m → S} {ε' : Fin m → DualNumber S}

/-- The infinitesimal element `δ x` of the Clifford algebra over the dual numbers `S[δ]`, for `x`
in the Clifford algebra over `S`. -/
def inrCl (x : StructAlg S (Blade.tensor ε)) : StructAlg (DualNumber S) (Blade.tensor ε') :=
  fun k => inr (x k)

@[simp] theorem inrCl_apply (x : StructAlg S (Blade.tensor ε)) (k : Fin (2 ^ m)) :
    (inrCl x : StructAlg (DualNumber S) (Blade.tensor ε')) k = inr (x k) := rfl

theorem inrCl_add (x y : StructAlg S (Blade.tensor ε)) :
    (inrCl (x + y) : StructAlg (DualNumber S) (Blade.tensor ε')) = inrCl x + inrCl y :=
  StructAlg.ext fun k => by simp only [inrCl_apply, StructAlg.add_apply, inr_add]

theorem inrCl_zero :
    (inrCl (0 : StructAlg S (Blade.tensor ε)) : StructAlg (DualNumber S) (Blade.tensor ε')) = 0 :=
  StructAlg.ext fun k => by simp only [inrCl_apply, StructAlg.zero_apply, inr_zero]

theorem inrCl_injective :
    Function.Injective
      (inrCl : StructAlg S (Blade.tensor ε) → StructAlg (DualNumber S) (Blade.tensor ε')) :=
  fun _ _ h => StructAlg.ext fun k => inr_injective (congrFun h k)

private theorem neg_one_pow_mul_inr (k : ℕ) (y : S) :
    (-1 : DualNumber S) ^ k * inr y = inr ((-1) ^ k * y) := by
  rw [show (-1 : DualNumber S) = inl (-1) by rw [inl_neg, inl_one], inl_pow, inl_mul_inr,
    smul_eq_mul]

theorem conjugation_inrCl (x : StructAlg S (Blade.tensor ε)) :
    conjugation (inrCl x : StructAlg (DualNumber S) (Blade.tensor ε')) = inrCl (conjugation x) :=
  StructAlg.ext fun k => by
    rw [conjugation_apply, inrCl_apply, inrCl_apply, conjugation_apply, mul_assoc,
      neg_one_pow_mul_inr, neg_one_pow_mul_inr, mul_assoc]

theorem gradeInvolution_inrCl (x : StructAlg S (Blade.tensor ε)) :
    gradeInvolution (inrCl x : StructAlg (DualNumber S) (Blade.tensor ε')) =
      inrCl (gradeInvolution x) :=
  StructAlg.ext fun k => by
    rw [gradeInvolution_apply, inrCl_apply, inrCl_apply, gradeInvolution_apply, neg_one_pow_mul_inr]

theorem isEven_one_add_inrCl (x : StructAlg S (Blade.tensor ε)) :
    IsEven ((1 : StructAlg (DualNumber S) (Blade.tensor ε')) + inrCl x) ↔ IsEven x := by
  constructor
  · intro h a ha
    have e := h a ha
    rw [StructAlg.add_apply, isEven_one a ha, zero_add, inrCl_apply] at e
    exact inr_injective (e.trans (inr_zero S).symm)
  · intro h a ha
    rw [StructAlg.add_apply, isEven_one a ha, zero_add, inrCl_apply, h a ha, inr_zero]

theorem isVector_mapCl_add_inrCl {y : StructAlg S (Blade.tensor ε)} (hy : IsVector y)
    (w : StructAlg S (Blade.tensor ε)) :
    IsVector (mapCl (inlHom S S) y + inrCl w : StructAlg (DualNumber S) (Blade.tensor ε')) ↔
      IsVector w := by
  constructor
  · intro h a ha
    have e := h a ha
    rw [StructAlg.add_apply, mapCl_apply, hy a ha, map_zero, zero_add, inrCl_apply] at e
    exact inr_injective (e.trans (inr_zero S).symm)
  · intro h a ha
    rw [StructAlg.add_apply, mapCl_apply, hy a ha, map_zero, zero_add, inrCl_apply, h a ha,
      inr_zero]

variable (hε : ∀ i, inl (ε i) = ε' i)
include hε

theorem tensor_eq_inl (a b c : Fin (2 ^ m)) :
    Blade.tensor ε' a b c = inl (Blade.tensor ε a b c) :=
  (map_tensor (inlHom S S) hε a b c).symm

omit hε in
/-- Infinitesimal elements multiply to zero. -/
theorem inrCl_mul_inrCl (x y : StructAlg S (Blade.tensor ε)) :
    (inrCl x * inrCl y : StructAlg (DualNumber S) (Blade.tensor ε')) = 0 :=
  StructAlg.ext fun k => by
    simp only [StructAlg.mul_apply, inrCl_apply, mul_assoc, inr_mul_inr, mul_zero,
      Finset.sum_const_zero, StructAlg.zero_apply]

theorem mapCl_mul_inrCl (a x : StructAlg S (Blade.tensor ε)) :
    (mapCl (inlHom S S) a * inrCl x : StructAlg (DualNumber S) (Blade.tensor ε')) =
      inrCl (a * x) :=
  StructAlg.ext fun k => by
    simp only [StructAlg.mul_apply, inrCl_apply, mapCl_apply, tensor_eq_inl hε, inlHom_apply,
      inl_mul_inl, inl_mul_inr, smul_eq_mul, ← inr_sum]

theorem inrCl_mul_mapCl (x a : StructAlg S (Blade.tensor ε)) :
    (inrCl x * mapCl (inlHom S S) a : StructAlg (DualNumber S) (Blade.tensor ε')) =
      inrCl (x * a) :=
  StructAlg.ext fun k => by
    simp only [StructAlg.mul_apply, inrCl_apply, mapCl_apply, tensor_eq_inl hε, inlHom_apply,
      inl_mul_inr, inr_mul_inl, op_smul_eq_mul, smul_eq_mul, ← inr_sum]

/-- The left multiplication by an infinitesimal element is the infinitesimal matrix. -/
theorem leftMatrix_inrCl (x : StructAlg S (Blade.tensor ε)) :
    leftMatrix (inrCl x : StructAlg (DualNumber S) (Blade.tensor ε')) = (leftMatrix x).map inr := by
  refine Matrix.ext fun i j => ?_
  change (inrCl x * StructAlg.basis j : StructAlg (DualNumber S) (Blade.tensor ε')) i =
    inr ((x * StructAlg.basis j : StructAlg S (Blade.tensor ε)) i)
  rw [← mapCl_basis (ε := ε) (inlHom S S) j, inrCl_mul_mapCl hε, inrCl_apply]

/-- The twisted conjugation of a generator by `1 + δ x`:
`α(1 + δx) e_i (1 + δx)‾ = e_i + δ (α(x) e_i + e_i x̄)`. -/
theorem twisted_one_add_inrCl (x : StructAlg S (Blade.tensor ε)) (i : Fin m) :
    (gradeInvolution (1 + inrCl x) * gen i * conjugation (1 + inrCl x) :
        StructAlg (DualNumber S) (Blade.tensor ε')) =
      mapCl (inlHom S S) (gen i : StructAlg S (Blade.tensor ε)) +
        inrCl (gradeInvolution x * gen i + gen i * conjugation x) := by
  have hgen : (gen i : StructAlg (DualNumber S) (Blade.tensor ε')) =
      mapCl (inlHom S S) (gen i : StructAlg S (Blade.tensor ε)) :=
    (mapCl_basis (ε := ε) (inlHom S S) (Blade.vector m i)).symm
  rw [map_add, map_add, gradeInvolution_one, conjugation_one, gradeInvolution_inrCl,
    conjugation_inrCl, hgen]
  set A : StructAlg (DualNumber S) (Blade.tensor ε') := inrCl (gradeInvolution x)
  set B : StructAlg (DualNumber S) (Blade.tensor ε') := mapCl (inlHom S S) (gen i)
  set C : StructAlg (DualNumber S) (Blade.tensor ε') := inrCl (conjugation x)
  calc (1 + A) * B * (1 + C) = B + A * B + (B * C + A * B * C) := by noncomm_ring
    _ = _ := by
      rw [inrCl_mul_mapCl hε, mapCl_mul_inrCl hε, inrCl_mul_inrCl, add_zero, add_assoc,
        ← inrCl_add]

/-- The element `1 + δ x` satisfies the equations of the Pin group exactly when `x̄ = -x` and
`α(x) e_i + e_i x̄` is a vector for every generator. -/
theorem isNormOne_one_add_inrCl (x : StructAlg S (Blade.tensor ε)) :
    IsNormOne ((1 : StructAlg (DualNumber S) (Blade.tensor ε')) + inrCl x) ↔
      conjugation x = -x ∧ ∀ i, IsVector (gradeInvolution x * gen i + gen i * conjugation x) := by
  have e1 : ((1 : StructAlg (DualNumber S) (Blade.tensor ε')) + inrCl x) *
      conjugation (1 + inrCl x) = 1 + inrCl (x + conjugation x) := by
    rw [map_add, conjugation_one, conjugation_inrCl]
    calc ((1 : StructAlg (DualNumber S) (Blade.tensor ε')) + inrCl x) *
          (1 + inrCl (conjugation x)) =
        1 + (inrCl x + inrCl (conjugation x)) + inrCl x * inrCl (conjugation x) := by noncomm_ring
      _ = _ := by rw [inrCl_mul_inrCl, add_zero, ← inrCl_add]
  unfold IsNormOne
  simp only [e1, twisted_one_add_inrCl hε, isVector_mapCl_add_inrCl (isVector_gen _)]
  refine and_congr ⟨fun h => ?_, fun h => ?_⟩ Iff.rfl
  · have h' : (inrCl (x + conjugation x) : StructAlg (DualNumber S) (Blade.tensor ε')) =
        inrCl (0 : StructAlg S (Blade.tensor ε)) := by rw [inrCl_zero]; exact add_eq_left.mp h
    rw [eq_neg_iff_add_eq_zero, add_comm]
    exact inrCl_injective h'
  · rw [eq_neg_iff_add_eq_zero, add_comm] at h
    rw [h, inrCl_zero, add_zero]

end DualNumber

end Clifford

open Clifford

namespace MatrixAlgGroup

section FirstColumn

variable {R : Type u} [CommRing R] {m : ℕ}

/-- The first column of a square matrix of size `2^m` as an element of the Clifford algebra of
`ε` over the coefficient algebra. -/
def matrixFirstColumn {S : Type*} [CommRing S] [Algebra R S] (ε : Fin m → R)
    (X : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) S) : StructAlg S (Blade.tensor (algebraMap R S ∘ ε)) :=
  fun k => X k ⟨0, Nat.two_pow_pos m⟩

variable {ε : Fin m → R} {S : Type v} [CommRing S] [Algebra R S]

theorem matrixFirstColumn_leftMatrix (x : StructAlg S (Blade.tensor (algebraMap R S ∘ ε))) :
    matrixFirstColumn ε (leftMatrix x) = x :=
  StructAlg.ext fun k => leftMatrix_apply_zero x k

theorem matrixFirstColumn_add (X Y : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) S) :
    matrixFirstColumn ε (X + Y) = matrixFirstColumn ε X + matrixFirstColumn ε Y := rfl

theorem matrixFirstColumn_sub (X Y : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) S) :
    matrixFirstColumn ε (X - Y) = matrixFirstColumn ε X - matrixFirstColumn ε Y := rfl

theorem matrixFirstColumn_smul (c : S) (X : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) S) :
    matrixFirstColumn ε (c • X) = c • matrixFirstColumn ε X := rfl

private theorem inl_algebraMap_comp (i : Fin m) :
    inl ((algebraMap R S ∘ ε) i) = (algebraMap R (DualNumber S) ∘ ε) i :=
  rfl

/-- The first column of `1 + δX` over the dual numbers is `1 + δ ξ` for the first column `ξ` of
`X`. -/
theorem firstColumn_tangentUnit (X : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) S) :
    firstColumn ε (tangentUnit X : GL (Fin (2 ^ m)) (DualNumber S)) =
      (1 + inrCl (matrixFirstColumn ε X) :
        StructAlg (DualNumber S) (Blade.tensor (algebraMap R (DualNumber S) ∘ ε))) :=
  StructAlg.ext fun k => by
    change tangentMatrix X k ⟨0, Nat.two_pow_pos m⟩ = _
    rw [tangentMatrix_apply, StructAlg.add_apply, Clifford.one_apply, inrCl_apply, Matrix.one_apply]
    congr 1
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (congrArg Fin.val h1) h2
    · exact absurd (Fin.ext h2) h1
    · rfl

private abbrev invertibleTwo [Invertible (2 : R)] (S : Type*) [CommRing S] [Algebra R S] :
    Invertible (2 : S) :=
  (Invertible.map (algebraMap R S) 2).copy 2 (by rw [map_ofNat])

end FirstColumn

section Lie

variable {R : Type u} [CommRing R] {m : ℕ} {ε : Fin m → R} [Invertible (2 : R)]
  {hε : ∀ i, IsUnit (ε i)} {S : Type v} [CommRing S] [Algebra R S]

/-- The Lie algebra of the Spin group consists of the left multiplications `L_ξ` by the elements
`ξ` of the Clifford algebra over `S` that are even, satisfy `ξ̄ = -ξ`, and have `ξ e_i - e_i ξ` a
vector for every generator. -/
theorem mem_lieAlgebra_spinGroup {X : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) S} :
    X ∈ (spinGroup ε hε).lieAlgebra S ↔
      X = leftMatrix (matrixFirstColumn ε X) ∧ IsSpinLie (matrixFirstColumn ε X) := by
  rw [mem_lieAlgebra, mem_spinGroup_points, firstColumn_tangentUnit, tangentUnit_val,
    leftMatrix_add, leftMatrix_one, leftMatrix_inrCl inl_algebraMap_comp,
    isNormOne_one_add_inrCl inl_algebraMap_comp, isEven_one_add_inrCl]
  have htm : tangentMatrix X = 1 + (leftMatrix (matrixFirstColumn ε X)).map inr ↔
      X = leftMatrix (matrixFirstColumn ε X) :=
    ⟨fun h => tangentUnit_injective (Units.ext h), fun h => by
      conv_lhs => rw [h]
      rfl⟩
  rw [htm]
  constructor
  · rintro ⟨⟨hX, hc, hv⟩, he⟩
    refine ⟨hX, he, hc, fun i => ?_⟩
    have e := hv i
    rwa [he.gradeInvolution_eq, hc, mul_neg, ← sub_eq_add_neg] at e
  · rintro ⟨hX, he, hc, hv⟩
    refine ⟨⟨hX, hc, fun i => ?_⟩, he⟩
    rw [he.gradeInvolution_eq, hc, mul_neg, ← sub_eq_add_neg]
    exact hv i

/-- The covering map of the Spin group sends `1 + δ L_ξ` over the dual numbers to
`1 + δ adMatrix ξ`: its differential is the commutator `v ↦ ξ v - v ξ`. -/
theorem spinCovering_tangentUnit {X : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) S}
    (hX : X ∈ (spinGroup ε hε).lieAlgebra S) :
    (spinCovering hε (DualNumber S)
      ⟨(tangentUnit X : GL (Fin (2 ^ m)) (DualNumber S)), hX⟩).val.val =
      tangentMatrix (adMatrix (matrixFirstColumn ε X)) := by
  obtain ⟨-, he, hc, -⟩ := mem_lieAlgebra_spinGroup.mp hX
  rw [spinCovering_apply]
  refine Matrix.ext fun j i => ?_
  change (gradeInvolution (firstColumn ε (tangentUnit X : GL (Fin (2 ^ m)) (DualNumber S))) *
    gen i * conjugation (firstColumn ε (tangentUnit X : GL (Fin (2 ^ m)) (DualNumber S))) :
      StructAlg (DualNumber S) _) (Blade.vector m j) = _
  rw [firstColumn_tangentUnit, twisted_one_add_inrCl inl_algebraMap_comp, he.gradeInvolution_eq,
    hc, mul_neg, ← sub_eq_add_neg, StructAlg.add_apply, mapCl_apply, inrCl_apply,
    tangentMatrix_apply, Matrix.one_apply, gen, StructAlg.basis_apply]
  congr 1
  by_cases h : j = i
  · subst h
    simp
  · simp [h, vector_injective.ne (Ne.symm h)]

variable (hε) (S)

/-- The differential of the covering map of the Spin group: `L_ξ ↦ adMatrix ξ`, the matrix of the
commutator `v ↦ ξ v - v ξ` on vectors, a Lie algebra homomorphism into the Lie algebra of the
isometry group of `diag(ε)`. -/
noncomputable def spinLieHom :
    (spinGroup ε hε).lieAlgebra S →ₗ⁅S⁆ (formIsometry.{u, v} (Matrix.diagonal ε)).lieAlgebra S where
  toFun X := ⟨adMatrix (matrixFirstColumn ε X.val), by
    let _ := invertibleTwo (R := R) S
    rw [lieAlgebra_formIsometry, Matrix.diagonal_map (map_zero _),
      mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
    exact isSkewAdjoint_adMatrix (mem_lieAlgebra_spinGroup.mp X.2).2.2.2⟩
  map_add' X Y := Subtype.ext (by
    change adMatrix (matrixFirstColumn ε (X.val + Y.val)) =
      adMatrix (matrixFirstColumn ε X.val) + adMatrix (matrixFirstColumn ε Y.val)
    rw [matrixFirstColumn_add, adMatrix_add])
  map_smul' c X := Subtype.ext (by
    change adMatrix (matrixFirstColumn ε (c • X.val)) = c • adMatrix (matrixFirstColumn ε X.val)
    rw [matrixFirstColumn_smul, adMatrix_smul])
  map_lie' {X Y} := Subtype.ext (by
    change adMatrix (matrixFirstColumn ε (X.val * Y.val - Y.val * X.val)) =
      adMatrix (matrixFirstColumn ε X.val) * adMatrix (matrixFirstColumn ε Y.val) -
        adMatrix (matrixFirstColumn ε Y.val) * adMatrix (matrixFirstColumn ε X.val)
    obtain ⟨hX, hξ⟩ := mem_lieAlgebra_spinGroup.mp X.2
    obtain ⟨hY, hη⟩ := mem_lieAlgebra_spinGroup.mp Y.2
    have e : X.val * Y.val - Y.val * X.val = leftMatrix
        (matrixFirstColumn ε X.val * matrixFirstColumn ε Y.val -
          matrixFirstColumn ε Y.val * matrixFirstColumn ε X.val) := by
      rw [leftMatrix_sub, leftMatrix_mul, leftMatrix_mul, ← hX, ← hY]
    rw [e, matrixFirstColumn_leftMatrix, adMatrix_mul_sub_mul hξ.2.2 hη.2.2])

theorem spinLieHom_apply (X : (spinGroup ε hε).lieAlgebra S) :
    (spinLieHom hε S X : Matrix (Fin m) (Fin m) S) = adMatrix (matrixFirstColumn ε X.val) := rfl

variable {hε} {S}

theorem spinLieHom_injective : Function.Injective (spinLieHom hε S) := by
  intro X Y h
  let _ := invertibleTwo (R := R) S
  have hZ := mem_lieAlgebra_spinGroup.mp (X - Y).2
  have h0 : adMatrix (matrixFirstColumn ε (X - Y).val) = 0 := by
    change adMatrix (matrixFirstColumn ε (X.val - Y.val)) = 0
    rw [matrixFirstColumn_sub, adMatrix_sub, sub_eq_zero]
    exact congrArg Subtype.val h
  have hξ := hZ.2.eq_zero_of_adMatrix_eq_zero (fun i => (hε i).map (algebraMap R S)) h0
  have hXY : (X - Y).val = 0 := by rw [hZ.1, hξ, leftMatrix_zero]
  exact sub_eq_zero.mp (Subtype.ext hXY)

omit [Invertible (2 : R)] in
private theorem inv_mul_coeff (i : Fin m) :
    algebraMap R S ↑(hε i).unit⁻¹ * (algebraMap R S ∘ ε) i = 1 := by
  rw [Function.comp_apply, ← map_mul, (hε i).val_inv_mul, map_one]

omit [Invertible (2 : R)] in
private theorem isSkewAdjoint_of_mem (Y : (formIsometry.{u, v} (Matrix.diagonal ε)).lieAlgebra S) :
    (Matrix.diagonal (algebraMap R S ∘ ε)).IsSkewAdjoint Y.val := by
  have key : ∀ Z : Matrix (Fin m) (Fin m) S,
      Z ∈ (formIsometry.{u, v} (Matrix.diagonal ε)).lieAlgebra S →
        (Matrix.diagonal (algebraMap R S ∘ ε)).IsSkewAdjoint Z := fun Z hZ => by
    rwa [lieAlgebra_formIsometry, Matrix.diagonal_map (map_zero _),
      mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hZ
  exact key _ Y.2

/-- The left multiplication by the bivector `¼ ∑_{a,b} Y_ab ε_b⁻¹ e_a e_b` of an element `Y` of the
Lie algebra of the isometry group of `diag(ε)` lies in the Lie algebra of the Spin group. -/
theorem leftMatrix_bivectorOf_mem [Invertible (2 : S)]
    (Y : (formIsometry.{u, v} (Matrix.diagonal ε)).lieAlgebra S) :
    leftMatrix (bivectorOf (fun i => algebraMap R S ↑(hε i).unit⁻¹) Y.val :
      StructAlg S (Blade.tensor (algebraMap R S ∘ ε))) ∈ (spinGroup ε hε).lieAlgebra S := by
  rw [mem_lieAlgebra_spinGroup, matrixFirstColumn_leftMatrix]
  exact ⟨rfl, isSpinLie_bivectorOf inv_mul_coeff (isSkewAdjoint_of_mem Y)⟩

theorem spinLieHom_bivectorOf [Invertible (2 : S)]
    (Y : (formIsometry.{u, v} (Matrix.diagonal ε)).lieAlgebra S) :
    spinLieHom hε S ⟨_, leftMatrix_bivectorOf_mem Y⟩ = Y := by
  apply Subtype.ext
  rw [spinLieHom_apply, matrixFirstColumn_leftMatrix,
    adMatrix_bivectorOf inv_mul_coeff (isSkewAdjoint_of_mem Y)]

theorem spinLieHom_surjective : Function.Surjective (spinLieHom hε S) := fun Y => by
  let _ := invertibleTwo (R := R) S
  exact ⟨_, spinLieHom_bivectorOf Y⟩

variable (hε) (S)

/-- The Lie algebra of the Spin group of `∑ ε_i v_i²`, for `2` and the `ε_i` invertible, is the Lie
algebra of the isometry group of `diag(ε)`, by the differential `L_ξ ↦ (v ↦ ξ v - v ξ)` of the
covering map, over every coefficient algebra. -/
noncomputable def spinLieEquiv :
    (spinGroup ε hε).lieAlgebra S ≃ₗ⁅S⁆ (formIsometry.{u, v} (Matrix.diagonal ε)).lieAlgebra S :=
  LieEquiv.ofBijective (spinLieHom hε S) ⟨spinLieHom_injective, spinLieHom_surjective⟩

theorem spinLieEquiv_apply (X : (spinGroup ε hε).lieAlgebra S) :
    (spinLieEquiv hε S X : Matrix (Fin m) (Fin m) S) = adMatrix (matrixFirstColumn ε X.val) := rfl

/-- The inverse of `spinLieEquiv` sends `Y` to the left multiplication by the bivector
`¼ ∑_{a,b} Y_ab ε_b⁻¹ e_a e_b`. -/
theorem spinLieEquiv_symm_apply [Invertible (2 : S)]
    (Y : (formIsometry.{u, v} (Matrix.diagonal ε)).lieAlgebra S) :
    (((spinLieEquiv hε S).symm Y : (spinGroup ε hε).lieAlgebra S) :
      Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) S) =
        leftMatrix (bivectorOf (fun i => algebraMap R S ↑(hε i).unit⁻¹) Y.val :
          StructAlg S (Blade.tensor (algebraMap R S ∘ ε))) := by
  have h : (spinLieEquiv hε S).symm Y = ⟨_, leftMatrix_bivectorOf_mem Y⟩ :=
    (LieEquiv.symm_apply_eq _).mpr (spinLieHom_bivectorOf Y).symm
  rw [h]

end Lie

section Catalogue

variable (m : ℕ) (F : Type u) [Field F] [Invertible (2 : F)]

/-- The Lie algebra of `Spin_m` is `so_m`: over a field `F` in which `2` is invertible, the Lie
algebra of the Spin group of `v₁² + ⋯ + v_m²` is the catalogue's `so_m(F)`, by the differential
`L_ξ ↦ (v ↦ ξ v - v ξ)` of the covering map. -/
noncomputable def lieAlgebraEquiv_Spin :
    (spinGroup.{u, u} (1 : Fin m → F) fun _ => isUnit_one).lieAlgebra F ≃ₗ⁅F⁆
      OrthogonalLieAlgebras m F :=
  (spinLieEquiv (fun _ => isUnit_one) F).trans
    (lieAlgebraEquiv_orthogonal m F (Invertible.ne_zero 2))

/-- The isomorphism `lieAlgebraEquiv_Spin` sends `L_{e_i e_j / 2}` to the basis element
`A_ij := E_ij - E_ji` of `so_m(F)`, `i < j`. -/
theorem lieAlgebraEquiv_Spin_symm_basis (k : Fin (m * (m - 1) / 2)) :
    (((lieAlgebraEquiv_Spin m F).symm (OrthogonalLieAlgebras.basis m F k) :
      (spinGroup.{u, u} (1 : Fin m → F) fun _ => isUnit_one).lieAlgebra F) :
        Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) F) =
      leftMatrix ((⅟2 : F) • (gen (OrthogonalLieAlgebras.pair m k).1 *
        gen (OrthogonalLieAlgebras.pair m k).2) :
          StructAlg F (Blade.tensor (algebraMap F F ∘ (1 : Fin m → F)))) := by
  set i := (OrthogonalLieAlgebras.pair m k).1
  set j := (OrthogonalLieAlgebras.pair m k).2
  have hij : i ≠ j := ne_of_lt (OrthogonalLieAlgebras.pair_lt k)
  set ξ : StructAlg F (Blade.tensor (algebraMap F F ∘ (1 : Fin m → F))) :=
    (⅟2 : F) • (gen i * gen j)
  have hmem : leftMatrix ξ ∈
      (spinGroup.{u, u} (1 : Fin m → F) fun _ => isUnit_one).lieAlgebra F := by
    rw [mem_lieAlgebra_spinGroup, matrixFirstColumn_leftMatrix]
    exact ⟨rfl, (isSpinLie_gen_mul_gen hij).smul _⟩
  have hD : adMatrix ξ = OrthogonalLieAlgebras.basisMatrix m F k := by
    rw [adMatrix_smul, adMatrix_gen_mul_gen, smul_sub, Matrix.smul_single, Matrix.smul_single]
    simp only [Function.comp_apply, Pi.one_apply, map_one, mul_one, smul_eq_mul, invOf_mul_self]
    rfl
  have h : lieAlgebraEquiv_Spin m F ⟨leftMatrix ξ, hmem⟩ = OrthogonalLieAlgebras.basis m F k := by
    change lieAlgebraEquiv_orthogonal m F (Invertible.ne_zero 2)
      (spinLieEquiv _ F ⟨leftMatrix ξ, hmem⟩) = _
    rw [lieAlgebraEquiv_orthogonal, LieEquiv.symm_apply_eq]
    apply Subtype.ext
    rw [orthogonalLieEquiv_basis, spinLieEquiv_apply, matrixFirstColumn_leftMatrix, hD]
  rw [← h, LieEquiv.symm_apply_apply]

end Catalogue

end MatrixAlgGroup

end OpenTanuki.AlgebraicGroups
