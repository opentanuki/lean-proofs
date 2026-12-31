import Catalogue.PinGroups
import Catalogue.Properties.Support.LieGroups

/-! Compactness of the real points of the spin and pin groups of a positive definite form.

Let `ε_i = 1` for every `i`, so that the Clifford algebra is that of the form `∑ v_i²`. The
scalar part of `x̃ y`, for the reversion `x̃`, is the standard inner product `∑_A x_A y_A` of the
coordinates in the basis of blades (`reversion_mul_apply_zero`), and the reversion is an
anti-automorphism fixing the scalar part, so the matrix of left multiplication by `x̃` is the
transpose of that of `x` (`leftMatrix_reversion`).

Over a field in which `2` and the `ε_i` are invertible, an element `x` of the Pin group satisfies
`α(x) = μ x` for a sign `μ` (`exists_gradeInvolution_eq_smul`): with `c := x x̄` and `y := x + α(x)`,
the element `x̄ y` satisfies `α(x̄ y) e_i = e_i x̄ y` for every generator, so it is a scalar `λ`, and
then `c y = λ x`. For the positive definite form over `ℝ` this gives `x̃ x = μ c`, a scalar of
square `1` whose value `∑_A x_A²` is not negative, so `x̃ x = 1` (`reversion_mul_self_eq_one`).
Hence the real points of the Pin group are orthogonal matrices (`transpose_mul_self_of_mem`), and
the real points of `Pin(p, 0)` and of its subgroup `Spin(p, 0)` form compact sets of matrices
(`isCompactAlgGroup_pinGroups`, `isCompactAlgGroup_spinGroups`). -/

namespace Catalogue.Properties.SpinPinCompact

open OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.Clifford Matrix

/-! ### The reversion and the inner product of the blades -/

section Reversion

variable {R : Type*} [CommRing R] {m : ℕ} {ε : Fin m → R}

private theorem neg_one_pow_mul_self' (k : ℕ) : (-1 : R) ^ k * (-1) ^ k = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The reversion is an involution. -/
theorem reversion_reversion (x : StructAlg R (Blade.tensor ε)) : reversion (reversion x) = x :=
  StructAlg.ext fun a => by
    rw [reversion_apply, reversion_apply, ← mul_assoc, neg_one_pow_mul_self', one_mul]

/-- The reversion fixes the scalar part. -/
theorem reversion_apply_zero (x : StructAlg R (Blade.tensor ε)) :
    reversion x ⟨0, Nat.two_pow_pos m⟩ = x ⟨0, Nat.two_pow_pos m⟩ := by
  rw [reversion_apply]
  simp [Blade.swaps]

/-- Let `ε_i = 1` for every `i`. Then the scalar part of `x̃ y` is `∑_A x_A y_A`. -/
theorem reversion_mul_apply_zero (hε : ∀ i, ε i = 1) (x y : StructAlg R (Blade.tensor ε)) :
    (reversion x * y) ⟨0, Nat.two_pow_pos m⟩ = ∑ a, x a * y a := by
  rw [mul_apply_xor]
  refine Finset.sum_congr rfl fun a _ => ?_
  have ha : xorIdx a ⟨0, Nat.two_pow_pos m⟩ = a := Fin.ext (by simp)
  rw [ha, reversion_apply]
  simp only [Nat.xor_zero, Blade.sign, hε, ite_self, Finset.prod_const_one, mul_one]
  calc (-1 : R) ^ Blade.swaps m a a * ((-1) ^ Blade.swaps m a a * x a) * y a
      = ((-1) ^ Blade.swaps m a a * (-1) ^ Blade.swaps m a a) * x a * y a := by ring
    _ = x a * y a := by rw [neg_one_pow_mul_self', one_mul]

/-- Let `ε_i = 1` for every `i`. Then the coordinate of `z` at the blade `e_A` is the scalar part
of `ẽ_A z`. -/
theorem apply_eq_reversion_basis_mul (hε : ∀ i, ε i = 1) (z : StructAlg R (Blade.tensor ε))
    (i : Fin (2 ^ m)) : z i = (reversion (StructAlg.basis i) * z : StructAlg R (Blade.tensor ε))
      ⟨0, Nat.two_pow_pos m⟩ := by
  rw [reversion_mul_apply_zero hε, Finset.sum_eq_single i]
  · rw [StructAlg.basis_apply, ite_eq_left rfl, one_mul]
  · intro b _ hb
    rw [StructAlg.basis_apply, ite_eq_right (Ne.symm hb), zero_mul]
  · simp

/-- Let `ε_i = 1` for every `i`. Then the matrix of left multiplication by the reversion `x̃` is
the transpose of the matrix of left multiplication by `x`. -/
theorem leftMatrix_reversion (hε : ∀ i, ε i = 1) (x : StructAlg R (Blade.tensor ε)) :
    leftMatrix (reversion x) = (leftMatrix x)ᵀ := by
  ext i j
  change (reversion x * StructAlg.basis j : StructAlg R (Blade.tensor ε)) i =
    (x * StructAlg.basis i : StructAlg R (Blade.tensor ε)) j
  rw [apply_eq_reversion_basis_mul hε (reversion x * StructAlg.basis j) i,
    apply_eq_reversion_basis_mul hε (x * StructAlg.basis i) j,
    ← reversion_apply_zero (reversion (StructAlg.basis j) * (x * StructAlg.basis i)),
    reversion_mul, reversion_mul, reversion_reversion, mul_assoc]

/-- The grade involution negates the generators. -/
theorem gradeInvolution_gen (i : Fin m) :
    gradeInvolution (gen i : StructAlg R (Blade.tensor ε)) = -gen i := by
  rw [gen_eq_vec, gradeInvolution_vec]

end Reversion

/-! ### Elements of the Pin group are homogeneous -/

section Homogeneous

variable {K : Type*} [Field K] [Invertible (2 : K)] {m : ℕ} {ε : Fin m → K}

/-- Let `K` be a field in which `2` and the `ε_i` are invertible, and let `x` be an element of the
Pin group of `∑ ε_i v_i²` over `K`. Then `α(x) = μ x` for some `μ ∈ K` with `μ² = 1`: the element
`x` is even or odd. -/
theorem exists_gradeInvolution_eq_smul (hε : ∀ i, IsUnit (ε i))
    {x : StructAlg K (Blade.tensor ε)} (hx : IsPin x) :
    ∃ μ : K, μ * μ = 1 ∧ gradeInvolution x = μ • x := by
  set c := pinNorm x with hcdef
  have hxc : x * conjugation x = c • 1 := hx.mul_conjugation_self
  have hcx : conjugation x * x = c • 1 := hx.conjugation_mul_self
  have hc : c * c = 1 := hx.pinNorm_mul_self
  set y := x + gradeInvolution x with hydef
  have hαy : gradeInvolution y = y := by
    rw [hydef, map_add, gradeInvolution_gradeInvolution, add_comm]
  have hαc : gradeInvolution (conjugation x) * gradeInvolution x = c • 1 := by
    rw [← gradeInvolution_mul, hcx, map_smul, gradeInvolution_one]
  -- `y e_i = c (w_i y)` for the vector `w_i := α(x) e_i x̄`.
  have hy : ∀ i, y * gen i = c • (gradeInvolution x * gen i * conjugation x * y) := by
    intro i
    obtain ⟨v, hv⟩ : ∃ v : Fin m → K, gradeInvolution x * gen i * conjugation x = vec v :=
      ⟨_, (hx.2 i).eq_vec⟩
    rw [hv]
    have h1 : gradeInvolution x * gen i = c • (vec v * x) := by
      rw [← hv, mul_assoc _ (conjugation x), hcx, mul_smul_comm, mul_one, smul_smul, hc, one_smul]
    have h2 : x * gen i = c • (vec v * gradeInvolution x) := by
      have := congrArg gradeInvolution h1
      rw [gradeInvolution_mul, gradeInvolution_gradeInvolution, gradeInvolution_gen, map_smul,
        gradeInvolution_mul, gradeInvolution_vec] at this
      rw [← neg_neg (x * gen i), ← mul_neg, this, neg_mul, smul_neg, neg_neg]
    rw [hydef, add_mul, h2, h1, mul_add, smul_add]
    abel
  -- The element `t := x̄ y` lies in the twisted centre, so it is a scalar.
  set t := conjugation x * y with htdef
  have ht : t = t ⟨0, Nat.two_pow_pos m⟩ • 1 := by
    refine eq_smul_one_of_gradeInvolution_mul_gen hε fun i => ?_
    rw [htdef, gradeInvolution_mul, hαy, mul_assoc, hy i]
    calc gradeInvolution (conjugation x) * c • (gradeInvolution x * gen i * conjugation x * y)
        = c • ((gradeInvolution (conjugation x) * gradeInvolution x) * gen i *
            (conjugation x * y)) := by
          rw [mul_smul_comm]
          simp only [mul_assoc]
      _ = gen i * (conjugation x * y) := by
          rw [hαc, smul_mul_assoc, one_mul, smul_mul_assoc, smul_smul, hc, one_smul]
  set l := t ⟨0, Nat.two_pow_pos m⟩
  have hcy : c • y = l • x := by
    have h : x * t = x * (l • 1) := by rw [← ht]
    rw [htdef, ← mul_assoc, hxc, smul_mul_assoc, one_mul, mul_smul_comm, mul_one] at h
    exact h
  refine ⟨c * l - 1, ?_, ?_⟩
  · have hα : gradeInvolution x = (c * l - 1) • x := by
      have h := congrArg (c • ·) hcy
      simp only [smul_smul, hc, one_smul] at h
      rw [hydef] at h
      rw [sub_smul, one_smul, ← h, add_sub_cancel_left]
    have hαα : x = ((c * l - 1) * (c * l - 1)) • x := by
      have := congrArg gradeInvolution hα
      rw [gradeInvolution_gradeInvolution, map_smul, hα, smul_smul] at this
      exact this
    by_contra hne
    have h0 : ((c * l - 1) * (c * l - 1) - 1) • x = 0 := by
      rw [sub_smul, ← hαα, one_smul, sub_self]
    have hx0 : x = 0 := (smul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hne)
    have h1 : (c • (1 : StructAlg K (Blade.tensor ε))) ⟨0, Nat.two_pow_pos m⟩ = c * 1 := by
      rw [StructAlg.smul_apply, Clifford.one_apply, ite_eq_left rfl]
    rw [← hxc, hx0, zero_mul] at h1
    have : c = 0 := by simpa using h1.symm
    rw [this, zero_mul] at hc
    exact zero_ne_one hc
  · have h := congrArg (c • ·) hcy
    simp only [smul_smul, hc, one_smul] at h
    rw [hydef] at h
    rw [sub_smul, one_smul, ← h, add_sub_cancel_left]

end Homogeneous

/-! ### The real points of the Pin group of a positive definite form -/

section Real

variable {m : ℕ} {ε : Fin m → ℝ}

/-- Let `ε_i = 1` for every `i`, and let `x` be a real element of the Pin group of `∑ v_i²`.
Then `x̃ x = 1`. -/
theorem reversion_mul_self_eq_one [Invertible (2 : ℝ)] (hε : ∀ i, ε i = 1)
    {x : StructAlg ℝ (Blade.tensor ε)} (hx : IsPin x) : reversion x * x = 1 := by
  have hu : ∀ i, IsUnit (ε i) := fun i => by rw [hε i]; exact isUnit_one
  obtain ⟨μ, hμ, hα⟩ := exists_gradeInvolution_eq_smul hu hx
  have hrev : reversion x = μ • conjugation x := by
    have h := congrArg gradeInvolution (conjugation_eq x)
    rw [gradeInvolution_gradeInvolution] at h
    rw [← h, gradeInvolution_conjugation, hα, map_smul]
  set c := pinNorm x
  have hd : reversion x * x = (μ * c) • 1 := by
    rw [hrev, smul_mul_assoc, hx.conjugation_mul_self, smul_smul]
  have hdd : (μ * c) * (μ * c) = 1 := by
    rw [mul_mul_mul_comm, hμ, hx.pinNorm_mul_self, one_mul]
  have hpos : 0 ≤ μ * c := by
    have h := reversion_mul_apply_zero hε x x
    rw [hd, StructAlg.smul_apply, Clifford.one_apply, ite_eq_left rfl, mul_one] at h
    rw [h]
    exact Finset.sum_nonneg fun a _ => mul_self_nonneg (x a)
  have h1 : μ * c = 1 := by nlinarith
  rw [hd, h1, one_smul]

/-- Let `ε_i = 1` for every `i`. Then every real point `g` of the Pin group of `∑ v_i²` is an
orthogonal matrix, `gᵀ g = 1`. -/
theorem transpose_mul_self_of_mem [Invertible (2 : ℝ)] (hε : ∀ i, ε i = 1)
    (hu : ∀ i, IsUnit (ε i)) {g : GL (Fin (2 ^ m)) ℝ}
    (hg : g ∈ (MatrixAlgGroup.pinGroup.{0, 0} ε hu).points ℝ) :
    (g : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℝ)ᵀ * g = 1 := by
  rw [MatrixAlgGroup.mem_pinGroup_points] at hg
  have hε' : ∀ i, (algebraMap ℝ ℝ ∘ ε) i = 1 := fun i => by
    rw [Function.comp_apply, Algebra.algebraMap_self, RingHom.id_apply, hε i]
  rw [hg.1, ← leftMatrix_reversion hε', ← leftMatrix_mul, reversion_mul_self_eq_one hε' hg.2,
    leftMatrix_one]

/-- The signature of `Cl_{p,0}` is the constant form `1`. -/
theorem signature_eq_one (p : ℕ) (i : Fin (p + 0)) : LieGroups.signature p 0 ℝ i = 1 := by
  have := i.2
  unfold LieGroups.signature
  rw [ite_eq_right (by omega)]

/-- Let `p` be a natural number. Then the real points of the pin group `Pin(p, 0)` form a compact
set of real matrices. -/
theorem isCompactAlgGroup_pinGroups (p : ℕ) [Invertible (2 : ℝ)] :
    IsCompactAlgGroup (PinGroups.{0, 0} p 0 ℝ) :=
  isCompactAlgGroup_of_orthogonal _ fun _ hg =>
    transpose_mul_self_of_mem (signature_eq_one p) (LieGroups.isUnit_signature p 0 ℝ) hg

/-- Let `p` be a natural number. Then the real points of the spin group `Spin(p, 0)` form a compact
set of real matrices. -/
theorem isCompactAlgGroup_spinGroups (p : ℕ) [Invertible (2 : ℝ)] :
    IsCompactAlgGroup (SpinGroups.{0, 0} p 0 ℝ) :=
  isCompactAlgGroup_of_orthogonal _ fun _ hg =>
    transpose_mul_self_of_mem (signature_eq_one p) (LieGroups.isUnit_signature p 0 ℝ)
      (MatrixAlgGroup.spinGroup_points_le hg)

end Real

end Catalogue.Properties.SpinPinCompact
