import OpenTanuki.RepresentationTheory.Wigner
import OpenTanuki.RepresentationTheory.ClebschGordan

/-! Spherical harmonics, the sphere mean, the Gaunt tensor, and orthonormal bases.

The solid harmonics of degree `l` evaluated at a point form a polynomial map `K³ → K^(2l+1)`,
and a special orthogonal matrix acts on it by its Wigner D-matrix. For a homogeneous polynomial
`f` of degree `2s` in three variables, `Δˢ f / (2s+1)!` is the mean of `f` over the unit sphere.
This functional is invariant under orthogonal substitutions and vanishes on the image of every
skew-symmetric vector field.

The solid harmonics of each degree are orthogonal for the sphere mean, and the sphere mean of the
square of the harmonic of degree `l` and order `a` is `w(l, a)`, which is `1/(2l+1)` for `a = 0`
and `4ᵃ (a!)² (l-a)! / (2 (l+a)! (2l+1))` for `a ≥ 1`. In the orthonormal bases `Yᵢ / √wᵢ` the
generators of rotations act by skew-symmetric real matrices. The real Clebsch–Gordan tensor in
these bases, divided by its Frobenius norm, is equivalent over `ℝ` to the rational one, so it has
the same border rank.

The Gaunt tensor of degrees `l, m, k` is the sphere mean of products of three solid harmonics. It
vanishes when `l + m + k` is odd, and it is a rational multiple of the Clebsch–Gordan tensor
contracted with the diagonal Gram matrix of degree `k`.

The Gaunt tensor is nonzero when `l + m + k` is even and the triangle condition holds. The proof
uses the Fischer pairing `⟨p, f⟩ = ∑ α! p_α f_α`, for which multiplication by a polynomial `q` is
adjoint to the differential operator `q(∂)`, so that `Δˢ f` at zero is `⟨r^(2s), f⟩` with
`r² = x² + y² + z²`, and Hobson's formula `h(∂) r^(2s) = 2ᵏ s!/(s-k)! r^(2(s-k)) h` for a harmonic
`h` of degree `k`. With `s = k + t`, the mean of `F h` is then a nonzero multiple of `⟨Δᵗ F, h⟩`;
for `F = Re (x + iy)^l (x - iy)^m` and `h` the cosine solid harmonic of degree `k` and order
`|l - m|` this pairing is a nonzero multiple of the square norm of `Re (x + iy)^a (x - iy)^b`,
`a + b = k`. -/

namespace OpenTanuki.RepresentationTheory

open MvPolynomial Module LieAlgebra.Orthogonal
open scoped Matrix

namespace SO3Rep

section Evaluation

/-- Evaluating a linear substitution: `(linearSubst A p)(x) = p(Aᵀx)`. -/
theorem eval_linearSubst {R σ : Type*} [CommRing R] [Fintype σ] (A : Matrix σ σ R) (x : σ → R)
    (p : MvPolynomial σ R) : eval x (linearSubst A p) = eval (Aᵀ *ᵥ x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, linearSubst_X, eval_X, map_sum, eval_C, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply]

variable {K : Type*} [Field K] [CharZero K]

/-- The solid harmonics transform under a special orthogonal matrix `g` by its Wigner D-matrix:
`Yⱼ(gᵀx) = ∑ᵢ D(g)ᵢⱼ Yᵢ(x)`. -/
theorem eval_solidHarmonic (l : ℕ) (g : Matrix.specialOrthogonalGroup (Fin 3) K) (x : Fin 3 → K)
    (j : Fin (2 * l + 1)) :
    eval ((g : Matrix (Fin 3) (Fin 3) K)ᵀ *ᵥ x) (solidHarmonic l j) =
      ∑ i, (wignerSO3 l).map
          (aeval fun ab : Fin 3 × Fin 3 => (g : Matrix (Fin 3) (Fin 3) K) ab.1 ab.2) i j *
        eval x (solidHarmonic l i) := by
  rw [aeval_wignerSO3, ← eval_linearSubst]
  have h := congrArg Subtype.val ((basis K l).sum_repr (representation K l g (basis K l j)))
  simp only [Submodule.coe_sum, Submodule.coe_smul, basis_apply, representation_apply_coe] at h
  rw [← h, map_sum]
  simp only [smul_eval, MatrixRep.ofRepresentation_apply]

end Evaluation

section SphereMean

variable {K : Type*} [Field K]

/-- The mean over the unit sphere of a homogeneous polynomial `f` of degree `d` in three
variables: `Δ^⌊d/2⌋ f / (d + 1)!`, which is the constant `Δˢ f / (2s + 1)!` when `d = 2s`. -/
noncomputable def sphereMean (d : ℕ) : MvPolynomial (Fin 3) K →ₗ[K] K :=
  ((d + 1).factorial : K)⁻¹ • (lcoeff K 0 ∘ₗ laplacian ^ (d / 2))

theorem sphereMean_apply (d : ℕ) (f : MvPolynomial (Fin 3) K) :
    sphereMean d f = ((d + 1).factorial : K)⁻¹ * ((laplacian ^ (d / 2)) f).coeff 0 := by
  simp [sphereMean]

theorem isHomogeneous_laplacian {f : MvPolynomial (Fin 3) K} {d : ℕ} (hf : f.IsHomogeneous d) :
    (laplacian f).IsHomogeneous (d - 2) := by
  rw [laplacian_apply]
  refine IsHomogeneous.sum _ _ _ fun i _ => ?_
  have h := (hf.pderiv (i := i)).pderiv (i := i)
  rwa [show d - 1 - 1 = d - 2 by omega] at h

theorem isHomogeneous_laplacian_pow {f : MvPolynomial (Fin 3) K} {d : ℕ}
    (hf : f.IsHomogeneous d) (s : ℕ) : ((laplacian ^ s) f).IsHomogeneous (d - 2 * s) := by
  induction s with
  | zero => simpa using hf
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply]
    have h := isHomogeneous_laplacian ih
    rwa [show d - 2 * s - 2 = d - 2 * (s + 1) by omega] at h

/-- The sphere mean of a homogeneous polynomial of odd degree is zero. -/
theorem sphereMean_of_odd {f : MvPolynomial (Fin 3) K} {d : ℕ} (hf : f.IsHomogeneous d)
    (hd : Odd d) : sphereMean d f = 0 := by
  rw [sphereMean_apply]
  have h := isHomogeneous_laplacian_pow hf (d / 2)
  obtain ⟨s, rfl⟩ := hd
  rw [show 2 * s + 1 - 2 * ((2 * s + 1) / 2) = 1 by omega] at h
  rw [h.coeff_eq_zero (by simp), mul_zero]

theorem coeff_zero_linearSubst {R σ : Type*} [CommRing R] [Fintype σ] (A : Matrix σ σ R)
    (p : MvPolynomial σ R) : (linearSubst A p).coeff 0 = p.coeff 0 := by
  have h : (constantCoeff : MvPolynomial σ R →+* R).comp
      (linearSubst A : MvPolynomial σ R →ₐ[R] MvPolynomial σ R).toRingHom = constantCoeff := by
    apply MvPolynomial.ringHom_ext
    · intro r
      simp
    · intro i
      simp [linearSubst_X]
  exact RingHom.congr_fun h p

theorem coeff_zero_vectorField {R σ : Type*} [CommRing R] [Fintype σ] (A : Matrix σ σ R)
    (p : MvPolynomial σ R) : (vectorField A p).coeff 0 = 0 := by
  rw [vectorField_apply]
  change constantCoeff _ = 0
  simp

theorem laplacian_pow_linearSubst {g : Matrix (Fin 3) (Fin 3) K} (hg : gᵀ * g = 1) (s : ℕ)
    (p : MvPolynomial (Fin 3) K) :
    (laplacian ^ s) (linearSubst g p) = linearSubst g ((laplacian ^ s) p) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, laplacian_linearSubst hg]

/-- The sphere mean is invariant under orthogonal substitutions. -/
theorem sphereMean_linearSubst {g : Matrix (Fin 3) (Fin 3) K} (hg : gᵀ * g = 1) (d : ℕ)
    (f : MvPolynomial (Fin 3) K) : sphereMean d (linearSubst g f) = sphereMean d f := by
  rw [sphereMean_apply, sphereMean_apply, laplacian_pow_linearSubst hg, coeff_zero_linearSubst]

variable [CharZero K]

theorem laplacian_pow_vectorField {A : Matrix (Fin 3) (Fin 3) K} (hA : Aᵀ = -A) (s : ℕ)
    (p : MvPolynomial (Fin 3) K) :
    (laplacian ^ s) (vectorField A p) = vectorField A ((laplacian ^ s) p) := by
  induction s with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, laplacian_vectorField hA]

/-- The sphere mean vanishes on the image of a skew-symmetric vector field. -/
theorem sphereMean_vectorField {A : Matrix (Fin 3) (Fin 3) K} (hA : Aᵀ = -A) (d : ℕ)
    (f : MvPolynomial (Fin 3) K) : sphereMean d (vectorField A f) = 0 := by
  rw [sphereMean_apply, laplacian_pow_vectorField hA, coeff_zero_vectorField, mul_zero]

theorem sphereMean_vectorField_mul {A : Matrix (Fin 3) (Fin 3) K} (hA : Aᵀ = -A) (d : ℕ)
    (p q : MvPolynomial (Fin 3) K) :
    sphereMean d (vectorField A p * q) + sphereMean d (p * vectorField A q) = 0 := by
  have h := sphereMean_vectorField hA d (p * q)
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul] at h
  rw [← map_add, ← h]
  congr 1
  ring

theorem sphereMean_vectorField_mul₃ {A : Matrix (Fin 3) (Fin 3) K} (hA : Aᵀ = -A) (d : ℕ)
    (p q r : MvPolynomial (Fin 3) K) :
    sphereMean d (vectorField A p * q * r) + sphereMean d (p * vectorField A q * r) +
      sphereMean d (p * q * vectorField A r) = 0 := by
  have h := sphereMean_vectorField hA d (p * q * r)
  rw [Derivation.leibniz, Derivation.leibniz, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    smul_eq_mul] at h
  rw [← map_add, ← map_add, ← h]
  congr 1
  ring

end SphereMean

section Gaunt

/-- The action of an element of so(3) with matrix `M` in the basis of solid harmonics. -/
theorem vectorField_solidHarmonic {l : ℕ} {A : so (Fin 3) ℚ}
    {M : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℚ}
    (hM : ∀ a i, (basis ℚ l).repr ⁅A, basis ℚ l i⁆ a = M a i) (i : Fin (2 * l + 1)) :
    vectorField A.val (solidHarmonic l i) = ∑ a, M a i • solidHarmonic l a := by
  have h := congrArg Subtype.val ((basis ℚ l).sum_repr ⁅A, basis ℚ l i⁆)
  simp only [Submodule.coe_sum, Submodule.coe_smul, basis_apply, coe_lie, hM] at h
  exact h.symm

theorem repr_lie_soX_rat (l : ℕ) (a i : Fin (2 * l + 1)) :
    (basis ℚ l).repr ⁅soX ℚ, basis ℚ l i⁆ a = rotXMatrix l a i := by
  rw [repr_lie_soX, Rat.cast_id]

theorem repr_lie_soZ_rat (l : ℕ) (a i : Fin (2 * l + 1)) :
    (basis ℚ l).repr ⁅soZ ℚ, basis ℚ l i⁆ a = rotZMatrix l a i := by
  rw [repr_lie_soZ, Rat.cast_id]

theorem isHomogeneous_solidHarmonic {K : Type*} [Field K] [CharZero K] (l : ℕ) (i : Fin (2 * l + 1)) :
    (solidHarmonic (K := K) l i).IsHomogeneous l :=
  (mem_harmonicSubmodule.mp (solidHarmonic_mem l i)).1

/-- The Gaunt tensor of degrees `l, m, k`: the sphere mean of the product of three solid
harmonics, `G(i, j, o) = mean(Yᵢ Yⱼ Yₒ)`. -/
noncomputable def gaunt (l m k : ℕ) : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) ℚ :=
  fun i j o => sphereMean (l + m + k) (solidHarmonic l i * solidHarmonic m j * solidHarmonic k o)

/-- The Gaunt tensor vanishes when `l + m + k` is odd. -/
theorem gaunt_of_odd {l m k : ℕ} (h : Odd (l + m + k)) : gaunt l m k = 0 := by
  funext i j o
  exact sphereMean_of_odd (((isHomogeneous_solidHarmonic l i).mul
    (isHomogeneous_solidHarmonic m j)).mul (isHomogeneous_solidHarmonic k o)) h

/-- The Gaunt tensor is an invariant trilinear form: for an element of so(3) with matrices
`Mₗ, Mₘ, Mₖ` in the three bases of solid harmonics, its coordinate equivariance holds with
`-Mₖᵀ` on the third mode. -/
theorem gaunt_invariant {l m k : ℕ} {A : so (Fin 3) ℚ}
    {Ml : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℚ}
    {Mm : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) ℚ}
    {Mk : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℚ}
    (hl : ∀ a i, (basis ℚ l).repr ⁅A, basis ℚ l i⁆ a = Ml a i)
    (hm : ∀ a i, (basis ℚ m).repr ⁅A, basis ℚ m i⁆ a = Mm a i)
    (hk : ∀ a i, (basis ℚ k).repr ⁅A, basis ℚ k i⁆ a = Mk a i) :
    TensorEquivariantFor Ml Mm (-Mkᵀ) (gaunt l m k) := by
  intro i j o
  have h := sphereMean_vectorField_mul₃ ((mem_so _ _ A.val).mp A.property) (l + m + k)
    (solidHarmonic l i) (solidHarmonic m j) (solidHarmonic k o)
  rw [vectorField_solidHarmonic hl, vectorField_solidHarmonic hm,
    vectorField_solidHarmonic hk] at h
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    smul_eq_mul] at h
  simp only [gaunt, Matrix.neg_apply, Matrix.transpose_apply, neg_mul, Finset.sum_neg_distrib]
  linear_combination h

/-- The Gram matrix of the sphere mean on the solid harmonics of degree `l`. -/
noncomputable def gram (l : ℕ) : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℚ :=
  Matrix.of fun i j => sphereMean (2 * l) (solidHarmonic l i * solidHarmonic l j)

theorem gram_transpose (l : ℕ) : (gram l)ᵀ = gram l := by
  ext i j
  simp [gram, mul_comm]

/-- The sphere mean is an invariant bilinear form: `Mᵀ W + W M = 0` for the matrix `M` of an
element of so(3). -/
theorem gram_invariant {l : ℕ} {A : so (Fin 3) ℚ}
    {M : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℚ}
    (hM : ∀ a i, (basis ℚ l).repr ⁅A, basis ℚ l i⁆ a = M a i) :
    Mᵀ * gram l + gram l * M = 0 := by
  ext i j
  have h := sphereMean_vectorField_mul ((mem_so _ _ A.val).mp A.property) (2 * l)
    (solidHarmonic l i) (solidHarmonic l j)
  rw [vectorField_solidHarmonic hM, vectorField_solidHarmonic hM] at h
  simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, map_sum, map_smul,
    smul_eq_mul] at h
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, gram, Matrix.of_apply,
    Matrix.zero_apply]
  have e : ∀ b, sphereMean (2 * l) (solidHarmonic l i * solidHarmonic l b) * M b j =
      M b j * sphereMean (2 * l) (solidHarmonic l i * solidHarmonic l b) := fun b => mul_comm _ _
  simp only [e]
  linear_combination h

theorem rotXMatrix_zero : rotXMatrix 0 = 0 := by
  decide

theorem rotZMatrix_zero : rotZMatrix 0 = 0 := by
  decide +kernel

/-- A square matrix as a tensor of format `n × n × 1`. -/
def formTensor {n : ℕ} (W : Matrix (Fin n) (Fin n) ℚ) : Tensor n n (2 * 0 + 1) ℚ :=
  fun i j _ => W i j

/-- A bilinear form on the harmonic polynomials of degree `l` that is invariant under rotations
about the `x`- and `z`-axes is an equivariant tensor into the trivial representation. -/
theorem formTensor_isEquivariant {l : ℕ} {W : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℚ}
    (hX : (rotXMatrix l)ᵀ * W + W * rotXMatrix l = 0)
    (hZ : (rotZMatrix l)ᵀ * W + W * rotZMatrix l = 0) :
    IsEquivariantTensor l l 0 (formTensor W) := by
  have key {M : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℚ} (h : Mᵀ * W + W * M = 0) :
      TensorEquivariantFor M M (0 : Matrix (Fin (2 * 0 + 1)) (Fin (2 * 0 + 1)) ℚ)
        (formTensor W) := by
    intro i j o
    have hij := congrFun (congrFun h i) j
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.zero_apply] at hij
    simp only [formTensor, Matrix.zero_apply, zero_mul, Finset.sum_const_zero]
    have e : ∀ b, W i b * M b j = M b j * W i b := fun b => mul_comm _ _
    simp only [e] at hij
    linear_combination hij
  rw [isEquivariantTensor_rat_iff, rotXMatrix_zero, rotZMatrix_zero]
  exact ⟨key hX, key hZ⟩

/-- A nonzero rational equivariant tensor is concise in the first mode: a vector whose
contraction with the first index vanishes is zero. -/
theorem IsEquivariantTensor.eq_zero_of_contract {l m k : ℕ}
    {T : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) ℚ} (hT : IsEquivariantTensor l m k T)
    (h0 : T ≠ 0) {v : Fin (2 * l + 1) → ℚ} (hv : ∀ j o, ∑ i, v i * T i j o = 0) : v = 0 := by
  have hC : IsEquivariantTensor l m k (castTensor ℂ T) := isEquivariantTensor_cast.mpr hT
  have hf := (isEquivariantTensor_iff_tensorBilin _).mp hC
  have hf0 : tensorBilin (basis ℂ l) (basis ℂ m) (basis ℂ k) (castTensor ℂ T) ≠ 0 :=
    fun h => castTensor_ne_zero h0 ((tensorBilin_eq_zero_iff _).mp h)
  have _ := isIrreducible Complex.I Complex.I_mul_I l
  have hinj := LieEquivariant.injective_curry (hf.toLieModuleHom_ne_zero hf0)
  rw [curry_toLieModuleHom] at hinj
  have hu : tensorBilin (basis ℂ l) (basis ℂ m) (basis ℂ k) (castTensor ℂ T)
      (∑ i, (v i : ℂ) • basis ℂ l i) = 0 := by
    refine (basis ℂ m).ext fun j => ?_
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply,
      tensorBilin_basis, LinearMap.zero_apply, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun o _ => ?_
    rw [← Finset.sum_smul]
    have h := hv j o
    have hc : ∑ i, (v i : ℂ) * castTensor ℂ T i j o = ((∑ i, v i * T i j o : ℚ) : ℂ) := by
      simp [castTensor]
    rw [hc, h, Rat.cast_zero, zero_smul]
  have hz := hinj (hu.trans (map_zero _).symm)
  funext i
  have := Fintype.linearIndependent_iff.mp (basis ℂ l).linearIndependent _ hz i
  exact_mod_cast this

private theorem pderiv_sumSq_pow (i : Fin 3) (e : ℚ)
    (hi : pderiv i (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 3) ℚ) = C (2 * e) * X i) (j : ℕ) :
    pderiv i ((X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 3) ℚ) ^ (j + 1)) =
      C (2 * e * ((j : ℚ) + 1)) * X i * (X 0 ^ 2 + X 1 ^ 2) ^ j := by
  induction j with
  | zero => simp [hi]
  | succ j ih =>
    rw [pow_succ, Derivation.leibniz, ih, hi, smul_eq_mul, smul_eq_mul]
    simp only [Nat.cast_succ, map_mul, map_add, map_ofNat, map_one, map_natCast]
    ring

private theorem pderiv_zero_sumSq :
    pderiv 0 (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 3) ℚ) = C (2 * 1) * X 0 := by
  rw [mul_one, map_ofNat]
  simp [pderiv_X]

private theorem pderiv_one_sumSq :
    pderiv 1 (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 3) ℚ) = C (2 * 1) * X 1 := by
  rw [mul_one, map_ofNat]
  simp [pderiv_X]

private theorem pderiv_two_sumSq :
    pderiv 2 (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 3) ℚ) = C (2 * 0) * X 2 := by
  simp [pderiv_X]

/-- `Δ (x² + y²)^(j+1) = 4 (j+1)² (x² + y²)^j`. -/
theorem laplacian_sumSq_pow (j : ℕ) :
    laplacian ((X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 3) ℚ) ^ (j + 1)) =
      C (4 * ((j : ℚ) + 1) ^ 2) * (X 0 ^ 2 + X 1 ^ 2) ^ j := by
  rw [laplacian_apply, Fin.sum_univ_three, pderiv_sumSq_pow 0 1 pderiv_zero_sumSq,
    pderiv_sumSq_pow 1 1 pderiv_one_sumSq, pderiv_sumSq_pow 2 0 pderiv_two_sumSq]
  rcases j with _ | j
  · simp only [pow_zero, mul_one, Derivation.leibniz, pderiv_C, pderiv_X, smul_eq_mul]
    simp only [Pi.single_apply]
    simp only [map_ofNat, map_mul, map_add, map_one, Nat.cast_zero]
    norm_num
  · simp only [Derivation.leibniz, pderiv_C, smul_eq_mul, pderiv_X,
      pderiv_sumSq_pow 0 1 pderiv_zero_sumSq, pderiv_sumSq_pow 1 1 pderiv_one_sumSq,
      pderiv_sumSq_pow 2 0 pderiv_two_sumSq]
    simp only [Pi.single_apply]
    simp only [Nat.cast_succ, map_mul, map_add, map_ofNat, map_one, map_natCast]
    norm_num
    ring

/-- `Δˢ (x² + y²)^(j+s) = 4ˢ ((j+s)!/j!)² (x² + y²)^j`. -/
theorem laplacian_pow_sumSq_pow (s j : ℕ) :
    (laplacian ^ s) ((X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 3) ℚ) ^ (j + s)) =
      C (4 ^ s * (((j + s).factorial : ℚ) / j.factorial) ^ 2) * (X 0 ^ 2 + X 1 ^ 2) ^ j := by
  induction s generalizing j with
  | zero => simp [Nat.factorial_ne_zero]
  | succ s ih =>
    rw [pow_succ', Module.End.mul_apply, show j + (s + 1) = j + 1 + s by omega, ih (j + 1),
      ← smul_eq_C_mul, map_smul, laplacian_sumSq_pow, smul_eq_C_mul, ← mul_assoc, ← map_mul]
    congr 2
    rw [Nat.factorial_succ j]
    push_cast
    field_simp
    ring

theorem cosPoly_sq_add_sinPoly_sq (m : ℕ) :
    (cosPoly m : MvPolynomial (Fin 3) ℚ) ^ 2 + sinPoly m ^ 2 = (X 0 ^ 2 + X 1 ^ 2) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [cosPoly_succ, sinPoly_succ, pow_succ (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 3) ℚ), ← ih]
    ring

/-- The sphere mean of `(x² + y²)^l` is `4ˡ (l!)² / (2l + 1)!`. -/
theorem sphereMean_sumSq_pow (l : ℕ) :
    sphereMean (2 * l) ((X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 3) ℚ) ^ l) =
      4 ^ l * (l.factorial : ℚ) ^ 2 / (2 * l + 1).factorial := by
  have h := laplacian_pow_sumSq_pow l 0
  simp only [zero_add, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one] at h
  rw [sphereMean_apply, show 2 * l / 2 = l by omega, h, coeff_C]
  simp only [↓reduceIte]
  ring

theorem solidHarmonic_top (l : ℕ) : solidHarmonic (K := ℚ) l ⟨2 * l, by omega⟩ = cosPoly l := by
  simp [solidHarmonic, cosHarmonic, show 2 * l - l = l by omega, show ¬ (2 * l < l) by omega,
    zonalPoly_zero]

theorem solidHarmonic_bot {l : ℕ} (hl : 0 < l) :
    solidHarmonic (K := ℚ) l ⟨0, by omega⟩ = sinPoly l := by
  simp [solidHarmonic, sinHarmonic, show ¬ l ≤ 0 by omega, zonalPoly_zero]

theorem gram_bot_add_top {l : ℕ} (hl : 0 < l) :
    gram l ⟨0, by omega⟩ ⟨0, by omega⟩ + gram l ⟨2 * l, by omega⟩ ⟨2 * l, by omega⟩ =
      4 ^ l * (l.factorial : ℚ) ^ 2 / (2 * l + 1).factorial := by
  rw [← sphereMean_sumSq_pow, ← cosPoly_sq_add_sinPoly_sq, add_comm (cosPoly l ^ 2), map_add]
  simp only [gram, Matrix.of_apply, solidHarmonic_top, solidHarmonic_bot hl, sq]

theorem gram_zero : gram 0 = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  simp [gram, solidHarmonic, cosHarmonic, zonalPoly_zero, sphereMean_apply]

/-- The order `|i - l|` of the solid harmonic with index `i`. -/
def order (l : ℕ) (i : Fin (2 * l + 1)) : ℕ := if l ≤ i.val then i.val - l else l - i.val

/-- The weight `w(l, a)`: `1 / (2l + 1)` for `a = 0`, and `4ᵃ (a!)² (l - a)! / (2 (l + a)! (2l + 1))`
for `a ≥ 1`. -/
def weightOrder (l a : ℕ) : ℚ :=
  if a = 0 then 1 / (2 * l + 1) else
    4 ^ a * (a.factorial : ℚ) ^ 2 * (l - a).factorial / (2 * (l + a).factorial * (2 * l + 1))

/-- The weight of the solid harmonic with index `i`: `w(l, |i - l|)`. -/
def weight (l : ℕ) (i : Fin (2 * l + 1)) : ℚ := weightOrder l (order l i)

theorem weightOrder_pos (l a : ℕ) : 0 < weightOrder l a := by
  unfold weightOrder
  split_ifs <;> positivity

theorem weight_pos (l : ℕ) (i : Fin (2 * l + 1)) : 0 < weight l i := weightOrder_pos _ _

theorem ladderRat_weightOrder_zero {l : ℕ} (hl : 1 ≤ l) :
    2 * ladderRat l 0 * weightOrder l 1 = weightOrder l 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by omega⟩
  simp only [weightOrder, ladderRat, one_ne_zero, ite_false, ite_true, Nat.factorial_zero,
    Nat.sub_zero, show n + 1 - 1 = n by omega, show n + 1 + 1 = n + 2 by omega, Nat.factorial_succ]
  push_cast
  field_simp
  ring

theorem ladderRat_weightOrder {l a : ℕ} (ha : 1 ≤ a) (hal : a + 1 ≤ l) :
    ladderRat l a * weightOrder l (a + 1) = (a + 1) * weightOrder l a := by
  obtain ⟨n, rfl⟩ : ∃ n, l = a + 1 + n := ⟨l - a - 1, by omega⟩
  simp only [weightOrder, show a ≠ 0 by omega, show a + 1 ≠ 0 by omega, ite_false, ladderRat,
    show a + 1 + n - (a + 1) = n by omega, show a + 1 + n - a = n + 1 by omega,
    show a + 1 + n + (a + 1) = (2 * a + n + 1) + 1 by omega,
    show a + 1 + n + a = 2 * a + n + 1 by omega, Nat.factorial_succ]
  push_cast
  field_simp
  ring

private theorem weight_aux1 {l a b : ℕ} {c : ℚ} (hb : b = a + 1) (ha : 1 ≤ a) (hbl : b ≤ l)
    (hc : c = a + 1) : (-ladderRat l a + 0) * weightOrder l b + (0 + c) * weightOrder l a = 0 := by
  subst hb hc
  linear_combination (-1 : ℚ) * ladderRat_weightOrder ha hbl

private theorem weight_aux2 {l a b : ℕ} {c : ℚ} (hb : b = a + 1) (ha : 1 ≤ a) (hbl : b ≤ l)
    (hc : c = a + 1) : (0 + -c) * weightOrder l a + (ladderRat l a + 0) * weightOrder l b = 0 := by
  subst hb hc
  linear_combination ladderRat_weightOrder ha hbl

private theorem weight_aux3 {l a b : ℕ} {c : ℚ} (hb : b = 1) (ha : a = 0) (hl : 1 ≤ l)
    (hc : c = 1) : -2 * ladderRat l 0 * weightOrder l b + (0 + c) * weightOrder l a = 0 := by
  subst hb ha hc
  linear_combination (-1 : ℚ) * ladderRat_weightOrder_zero hl

/-- The weights make the matrix of rotations about the `x`-axis skew: `Mᵢⱼ wᵢ + Mⱼᵢ wⱼ = 0`. -/
theorem rotXMatrix_weight (l : ℕ) (i j : Fin (2 * l + 1)) :
    rotXMatrix l i j * weight l i + rotXMatrix l j i * weight l j = 0 := by
  have hi := i.isLt
  have hj := j.isLt
  simp only [rotXMatrix, Matrix.of_apply, weight, order]
  split_ifs <;> (try omega)
  all_goals (try (simp; done))
  · exact weight_aux1 (a := j - l) (by omega) (by omega) (by omega) (by
      have h1 : ((i : ℕ) : ℚ) + 1 + ((j - l : ℕ) : ℚ) = l := by exact_mod_cast (by omega)
      linarith)
  · exact weight_aux2 (a := l - i) (by omega) (by omega) (by omega) (by
      have h1 : ((i : ℕ) : ℚ) + ((l - i : ℕ) : ℚ) = l := by exact_mod_cast (by omega)
      have h2 : ((i : ℕ) : ℚ) + ((j : ℕ) : ℚ) = 2 * l + 1 := by exact_mod_cast (by omega)
      linarith)
  · exact weight_aux3 (by omega) (by omega) (by omega) (by
      have h1 : ((i : ℕ) : ℚ) + 1 = l := by exact_mod_cast (by omega)
      linarith)
  · rw [add_comm]
    exact weight_aux2 (a := l - j) (by omega) (by omega) (by omega) (by
      have h1 : ((j : ℕ) : ℚ) + ((l - j : ℕ) : ℚ) = l := by exact_mod_cast (by omega)
      have h2 : ((i : ℕ) : ℚ) + ((j : ℕ) : ℚ) = 2 * l + 1 := by exact_mod_cast (by omega)
      linarith)
  · rw [add_comm]
    exact weight_aux1 (a := i - l) (by omega) (by omega) (by omega) (by
      have h1 : ((j : ℕ) : ℚ) + 1 + ((i - l : ℕ) : ℚ) = l := by exact_mod_cast (by omega)
      linarith)
  · rw [add_comm]
    exact weight_aux3 (by omega) (by omega) (by omega) (by
      have h1 : ((j : ℕ) : ℚ) + 1 = l := by exact_mod_cast (by omega)
      linarith)

/-- The weights make the matrix of rotations about the `z`-axis skew: `Mᵢⱼ wᵢ + Mⱼᵢ wⱼ = 0`. -/
theorem rotZMatrix_weight (l : ℕ) (i j : Fin (2 * l + 1)) :
    rotZMatrix l i j * weight l i + rotZMatrix l j i * weight l j = 0 := by
  by_cases h : i.val + j.val = 2 * l
  · have hw : weight l i = weight l j := by
      simp only [weight, order]
      congr 1
      split_ifs <;> omega
    have h' : j.val + i.val = 2 * l := by omega
    have hq : ((i : ℕ) : ℚ) + ((j : ℕ) : ℚ) = 2 * l := by exact_mod_cast h
    simp only [rotZMatrix, Matrix.of_apply, h, h', ↓reduceIte, hw]
    linear_combination (weight l j) * hq
  · have h' : ¬ j.val + i.val = 2 * l := by omega
    simp [rotZMatrix, h, h']

theorem diagonal_weight_invariant {l : ℕ} {M : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℚ}
    (h : ∀ i j, M i j * weight l i + M j i * weight l j = 0) :
    Mᵀ * Matrix.diagonal (weight l) + Matrix.diagonal (weight l) * M = 0 := by
  ext i j
  simp only [Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.transpose_apply,
    Matrix.zero_apply]
  linear_combination h j i

/-- The solid harmonics are orthogonal for the sphere mean, and the sphere mean of the square of
the solid harmonic of degree `l` and order `a` is `w(l, a)`. -/
theorem gram_eq_diagonal (l : ℕ) : gram l = Matrix.diagonal (weight l) := by
  have hD := formTensor_isEquivariant (diagonal_weight_invariant (rotXMatrix_weight l))
    (diagonal_weight_invariant (rotZMatrix_weight l))
  have hG := formTensor_isEquivariant (gram_invariant (repr_lie_soX_rat l))
    (gram_invariant (repr_lie_soZ_rat l))
  have hD0 : formTensor (Matrix.diagonal (weight l)) ≠ 0 := by
    intro h0
    have h1 := congrFun (congrFun (congrFun h0 ⟨l, by omega⟩) ⟨l, by omega⟩) 0
    simp only [formTensor, Matrix.diagonal_apply_eq, Pi.zero_apply] at h1
    exact (weight_pos l _).ne' h1
  obtain ⟨c, hc⟩ := rat_tensor_eq_smul hG hD hD0
  have hgc : gram l = c • Matrix.diagonal (weight l) := by
    ext i j
    exact congrFun (congrFun (congrFun hc i) j) 0
  suffices hc1 : c = 1 by rw [hgc, hc1, one_smul]
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl
    have h := congrFun (congrFun hgc 0) 0
    rw [gram_zero] at h
    simp [weight, order, weightOrder] at h
    exact h.symm
  · have h := gram_bot_add_top hl
    rw [hgc] at h
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, weight, order,
      show ¬ l ≤ 0 by omega, show l ≤ 2 * l by omega, ↓reduceIte, Nat.sub_zero,
      show 2 * l - l = l by omega] at h
    have hw : weightOrder l l + weightOrder l l =
        4 ^ l * (l.factorial : ℚ) ^ 2 / (2 * l + 1).factorial := by
      simp only [weightOrder, show l ≠ 0 by omega, ↓reduceIte, Nat.sub_self, Nat.factorial_zero,
        show l + l = 2 * l by omega, Nat.factorial_succ (2 * l)]
      push_cast
      field_simp
      ring
    rw [← hw] at h
    have hpos := weightOrder_pos l l
    have h2 : c * (weightOrder l l + weightOrder l l) = 1 * (weightOrder l l + weightOrder l l) := by
      linear_combination h
    exact mul_right_cancel₀ (by positivity) h2

/-- The Gram matrix of the sphere mean on the solid harmonics of each degree is invertible. -/
theorem isUnit_det_gram (l : ℕ) : IsUnit (gram l).det := by
  rw [gram_eq_diagonal, Matrix.det_diagonal, isUnit_iff_ne_zero]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => (weight_pos l i).ne'

/-- Contracting the third index of an invariant trilinear form with the inverse of an invariant
nondegenerate bilinear form gives an equivariant tensor. -/
theorem TensorEquivariantFor.mapThird_of_invariant {K : Type*} [Field K] {m n k : ℕ}
    {A : Matrix (Fin m) (Fin m) K} {B : Matrix (Fin n) (Fin n) K} {C W S : Matrix (Fin k) (Fin k) K}
    {G : Tensor m n k K} (hG : TensorEquivariantFor A B (-Cᵀ) G) (hW : Cᵀ * W + W * C = 0)
    (hSW : S * W = 1) (hWS : W * S = 1) : TensorEquivariantFor A B C (Tensor.mapThird S G) := by
  have hS : S * Cᵀ = -(C * S) := by
    have h1 : S * (Cᵀ * W + W * C) * S = 0 := by rw [hW, Matrix.mul_zero, Matrix.zero_mul]
    rw [Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_assoc S Cᵀ W, Matrix.mul_assoc (S * Cᵀ) W S,
      hWS, Matrix.mul_one, ← Matrix.mul_assoc S W C, hSW, Matrix.one_mul] at h1
    exact eq_neg_of_add_eq_zero_left h1
  intro i j o
  have key : ∀ c, ∑ a, A a i * G a j c + ∑ b, B b j * G i b c = -∑ d, C d c * G i j d := by
    intro c
    rw [hG i j c]
    simp [Matrix.neg_apply, Matrix.transpose_apply, Finset.sum_neg_distrib]
  simp only [Tensor.mapThird]
  calc ∑ a, A a i * ∑ c, S o c * G a j c + ∑ b, B b j * ∑ c, S o c * G i b c
      = ∑ c, S o c * (∑ a, A a i * G a j c + ∑ b, B b j * G i b c) := by
        simp only [Finset.mul_sum, mul_add, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => ?_
          ring
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
          ring
    _ = -∑ d, (S * Cᵀ) o d * G i j d := by
        simp only [key, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum,
          mul_neg, Finset.sum_neg_distrib]
        rw [Finset.sum_comm]
        refine congrArg _ (Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_)
        ring
    _ = ∑ c, C o c * ∑ d, S c d * G i j d := by
        rw [hS]
        simp only [Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib, neg_neg, Matrix.mul_apply,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        ring

theorem mapThird_smul {K : Type*} [CommRing K] {m n k : ℕ} (S : Matrix (Fin k) (Fin k) K)
    (t : K) (T : Tensor m n k K) : Tensor.mapThird S (t • T) = t • Tensor.mapThird S T := by
  funext i j o
  simp only [Tensor.mapThird, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  ring

/-- The Gaunt tensor is a rational multiple of the Clebsch–Gordan tensor contracted in the third
mode with the Gram matrix `W` of the sphere mean in degree `k`:
`G(i, j, o) = t ∑_c W(o, c) CG(i, j, c)`. -/
theorem gaunt_eq_smul (l m k : ℕ) :
    ∃ t : ℚ, gaunt l m k = t • Tensor.mapThird (gram k) (clebschGordan l m k) := by
  have hu := isUnit_det_gram k
  have hT : IsEquivariantTensor l m k (Tensor.mapThird (gram k)⁻¹ (gaunt l m k)) := by
    rw [isEquivariantTensor_rat_iff]
    exact ⟨TensorEquivariantFor.mapThird_of_invariant (gaunt_invariant (repr_lie_soX_rat l)
        (repr_lie_soX_rat m) (repr_lie_soX_rat k)) (gram_invariant (repr_lie_soX_rat k))
        (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu),
      TensorEquivariantFor.mapThird_of_invariant (gaunt_invariant (repr_lie_soZ_rat l)
        (repr_lie_soZ_rat m) (repr_lie_soZ_rat k)) (gram_invariant (repr_lie_soZ_rat k))
        (Matrix.nonsing_inv_mul _ hu) (Matrix.mul_nonsing_inv _ hu)⟩
  obtain ⟨t, ht⟩ := eq_smul_clebschGordan hT
  refine ⟨t, ?_⟩
  have h := congrArg (Tensor.mapThird (gram k)) ht
  rwa [Tensor.mapThird_mapThird, Matrix.mul_nonsing_inv _ hu, Tensor.mapThird_one,
    mapThird_smul] at h

/-- A nonzero Gaunt tensor has `l + m + k` even and satisfies the triangle condition. -/
theorem even_and_triangle_of_gaunt_ne_zero {l m k : ℕ} (h : gaunt l m k ≠ 0) :
    Even (l + m + k) ∧ Triangle l m k := by
  refine ⟨Nat.not_odd_iff_even.mp fun ho => h (gaunt_of_odd ho), ?_⟩
  by_contra hT
  obtain ⟨t, ht⟩ := gaunt_eq_smul l m k
  apply h
  rw [ht, clebschGordan_of_not_triangle hT]
  funext i j o
  simp [Tensor.mapThird]

end Gaunt


section Orthonormal

/-- The scale `√w(l, i)` of the solid harmonic `Yᵢ`; by `gram_eq_diagonal` the scaled harmonics
`Yᵢ / √w(l, i)` are orthonormal for the sphere mean. -/
noncomputable def realScale (l : ℕ) (i : Fin (2 * l + 1)) : ℝ := Real.sqrt (weight l i)

theorem realScale_pos (l : ℕ) (i : Fin (2 * l + 1)) : 0 < realScale l i :=
  Real.sqrt_pos.mpr (by exact_mod_cast weight_pos l i)

theorem realScale_sq (l : ℕ) (i : Fin (2 * l + 1)) : realScale l i ^ 2 = weight l i :=
  Real.sq_sqrt (by exact_mod_cast (weight_pos l i).le)

/-- The matrix, in the orthonormal basis `Yᵢ / √wᵢ`, of the operator with rational matrix `M` in
the basis `Yᵢ`: `M̂ᵢⱼ = Mᵢⱼ √wᵢ / √wⱼ`. -/
noncomputable def orthoMatrix (l : ℕ) (M : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℚ) :
    Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℝ :=
  Matrix.of fun i j => (M i j : ℝ) * realScale l i / realScale l j

theorem orthoMatrix_transpose {l : ℕ} {M : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℚ}
    (h : ∀ i j, M i j * weight l i + M j i * weight l j = 0) :
    (orthoMatrix l M)ᵀ = -orthoMatrix l M := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply, orthoMatrix, Matrix.of_apply]
  have hi := (realScale_pos l i).ne'
  have hj := (realScale_pos l j).ne'
  have hq : ((M j i : ℚ) : ℝ) * (weight l j : ℝ) + (M i j : ℝ) * (weight l i : ℝ) = 0 := by
    exact_mod_cast h j i
  rw [← realScale_sq, ← realScale_sq] at hq
  field_simp
  linear_combination hq

/-- In the orthonormal bases the generators of rotations about the `x`- and `z`-axes act by
skew-symmetric matrices. -/
theorem orthoMatrix_rotX_transpose (l : ℕ) :
    (orthoMatrix l (rotXMatrix l))ᵀ = -orthoMatrix l (rotXMatrix l) :=
  orthoMatrix_transpose (rotXMatrix_weight l)

theorem orthoMatrix_rotZ_transpose (l : ℕ) :
    (orthoMatrix l (rotZMatrix l))ᵀ = -orthoMatrix l (rotZMatrix l) :=
  orthoMatrix_transpose (rotZMatrix_weight l)

/-- Rescaling the three bases of an equivariant tensor by nonzero scalars rescales the matrices
of the action by conjugation. -/
theorem TensorEquivariantFor.scale {m n k : ℕ} {A : Matrix (Fin m) (Fin m) ℚ}
    {B : Matrix (Fin n) (Fin n) ℚ} {C : Matrix (Fin k) (Fin k) ℚ} {T : Tensor m n k ℚ}
    (h : TensorEquivariantFor A B C T) (d : Fin m → ℝ) (f : Fin n → ℝ) (e : Fin k → ℝ)
    (hd : ∀ i, d i ≠ 0) (hf : ∀ j, f j ≠ 0) (he : ∀ o, e o ≠ 0) :
    TensorEquivariantFor (Matrix.of fun a i => (A a i : ℝ) * d a / d i)
      (Matrix.of fun b j => (B b j : ℝ) * f b / f j) (Matrix.of fun o c => (C o c : ℝ) * e o / e c)
      (fun i j o => (T i j o : ℝ) * e o / (d i * f j)) := by
  intro i j o
  have h0 : ((∑ a, A a i * T a j o + ∑ b, B b j * T i b o : ℚ) : ℝ) =
      ((∑ c, C o c * T i j c : ℚ) : ℝ) := by rw [h i j o]
  push_cast at h0
  have e1 : ∀ a, (A a i : ℝ) * d a / d i * ((T a j o : ℝ) * e o / (d a * f j)) =
      e o / (d i * f j) * ((A a i : ℝ) * T a j o) := fun a => by
    have := hd a; have := hd i; have := hf j
    field_simp
  have e2 : ∀ b, (B b j : ℝ) * f b / f j * ((T i b o : ℝ) * e o / (d i * f b)) =
      e o / (d i * f j) * ((B b j : ℝ) * T i b o) := fun b => by
    have := hf b; have := hd i; have := hf j
    field_simp
  have e3 : ∀ c, (C o c : ℝ) * e o / e c * ((T i j c : ℝ) * e c / (d i * f j)) =
      e o / (d i * f j) * ((C o c : ℝ) * T i j c) := fun c => by
    have := he c; have := hd i; have := hf j
    field_simp
  simp only [Matrix.of_apply, e1, e2, e3, ← Finset.mul_sum, ← mul_add, h0]

/-- The tensor of the Clebsch–Gordan map in the orthonormal bases `Yᵢ / √wᵢ`:
`CG(i, j, o) √wₒ / (√wᵢ √wⱼ)`. -/
noncomputable def orthoTensor (l m k : ℕ) : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) ℝ :=
  fun i j o => (clebschGordan l m k i j o : ℝ) * realScale k o / (realScale l i * realScale m j)

/-- The real Clebsch–Gordan tensor of SO(3) in the orthonormal bases of scaled solid harmonics,
divided by its Frobenius norm. -/
noncomputable def realClebschGordan (l m k : ℕ) : Tensor (2 * l + 1) (2 * m + 1) (2 * k + 1) ℝ :=
  (Real.sqrt (∑ i, ∑ j, ∑ o, orthoTensor l m k i j o ^ 2))⁻¹ • orthoTensor l m k

theorem orthoTensor_equivariant (l m k : ℕ) :
    TensorEquivariantFor (orthoMatrix l (rotXMatrix l)) (orthoMatrix m (rotXMatrix m))
        (orthoMatrix k (rotXMatrix k)) (orthoTensor l m k) ∧
      TensorEquivariantFor (orthoMatrix l (rotZMatrix l)) (orthoMatrix m (rotZMatrix m))
        (orthoMatrix k (rotZMatrix k)) (orthoTensor l m k) := by
  obtain ⟨hX, hZ⟩ := (isEquivariantTensor_rat_iff _).mp (clebschGordan_isEquivariant l m k)
  exact ⟨TensorEquivariantFor.scale hX _ _ _ (fun i => (realScale_pos l i).ne')
      (fun j => (realScale_pos m j).ne') (fun o => (realScale_pos k o).ne'),
    TensorEquivariantFor.scale hZ _ _ _ (fun i => (realScale_pos l i).ne')
      (fun j => (realScale_pos m j).ne') (fun o => (realScale_pos k o).ne')⟩

/-- The real Clebsch–Gordan tensor is equivariant for the skew-symmetric generators of rotations
about the `x`- and `z`-axes in the orthonormal bases. -/
theorem realClebschGordan_equivariant (l m k : ℕ) :
    TensorEquivariantFor (orthoMatrix l (rotXMatrix l)) (orthoMatrix m (rotXMatrix m))
        (orthoMatrix k (rotXMatrix k)) (realClebschGordan l m k) ∧
      TensorEquivariantFor (orthoMatrix l (rotZMatrix l)) (orthoMatrix m (rotZMatrix m))
        (orthoMatrix k (rotZMatrix k)) (realClebschGordan l m k) :=
  ⟨(orthoTensor_equivariant l m k).1.smul _, (orthoTensor_equivariant l m k).2.smul _⟩

theorem orthoTensor_ne_zero {l m k : ℕ} (hT : Triangle l m k) : orthoTensor l m k ≠ 0 := by
  intro h0
  apply (clebschGordan_ne_zero_iff l m k).mpr hT
  funext i j o
  have h1 := congrFun (congrFun (congrFun h0 i) j) o
  have hi := (realScale_pos l i).ne'
  have hj := (realScale_pos m j).ne'
  have ho := (realScale_pos k o).ne'
  simp only [orthoTensor, Pi.zero_apply, div_eq_zero_iff, mul_eq_zero, Rat.cast_eq_zero, hi, hj,
    ho, or_false] at h1
  exact h1

theorem sum_sq_orthoTensor_pos {l m k : ℕ} (hT : Triangle l m k) :
    0 < ∑ i, ∑ j, ∑ o, orthoTensor l m k i j o ^ 2 := by
  obtain ⟨i, j, o, h⟩ : ∃ i j o, orthoTensor l m k i j o ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    exact orthoTensor_ne_zero hT (funext fun i => funext fun j => funext fun o => hall i j o)
  refine lt_of_lt_of_le (pow_pos (abs_pos.mpr h) 2 |>.trans_eq (sq_abs _)) ?_
  calc orthoTensor l m k i j o ^ 2 ≤ ∑ o, orthoTensor l m k i j o ^ 2 :=
        Finset.single_le_sum (fun o _ => sq_nonneg _) (Finset.mem_univ o)
    _ ≤ ∑ j, ∑ o, orthoTensor l m k i j o ^ 2 :=
        Finset.single_le_sum (f := fun j => ∑ o, orthoTensor l m k i j o ^ 2)
          (fun j _ => Finset.sum_nonneg fun o _ => sq_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i, ∑ j, ∑ o, orthoTensor l m k i j o ^ 2 :=
        Finset.single_le_sum (f := fun i => ∑ j, ∑ o, orthoTensor l m k i j o ^ 2)
          (fun i _ => Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun o _ => sq_nonneg _)
          (Finset.mem_univ i)

/-- Under the triangle condition the real Clebsch–Gordan tensor has unit Frobenius norm. -/
theorem sum_sq_realClebschGordan {l m k : ℕ} (hT : Triangle l m k) :
    ∑ i, ∑ j, ∑ o, realClebschGordan l m k i j o ^ 2 = 1 := by
  have hpos := sum_sq_orthoTensor_pos hT
  simp only [realClebschGordan, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, inv_pow,
    Real.sq_sqrt hpos.le]
  exact inv_mul_cancel₀ hpos.ne'

theorem transform_diagonal {R : Type*} [CommRing R] {m n k : ℕ} (T : Tensor m n k R)
    (p : Fin m → R) (q : Fin n → R) (r : Fin k → R) :
    T.transform (Matrix.diagonal p) (Matrix.diagonal q) (Matrix.diagonal r) =
      fun i j o => p i * (q j * (r o * T i j o)) := by
  funext i j o
  simp [Tensor.transform_apply, Matrix.diagonal_apply]

/-- The real Clebsch–Gordan tensor is equivalent over `ℝ` to the rational Clebsch–Gordan
tensor: they differ by invertible diagonal changes of basis. -/
theorem realClebschGordan_equivalent {l m k : ℕ} (hT : Triangle l m k) :
    Equivalent (realClebschGordan l m k) (castTensor ℝ (clebschGordan l m k)) := by
  set s := (Real.sqrt (∑ i, ∑ j, ∑ o, orthoTensor l m k i j o ^ 2))⁻¹ with hs
  have hs0 : s ≠ 0 := inv_ne_zero (Real.sqrt_pos.mpr (sum_sq_orthoTensor_pos hT)).ne'
  have hR : realClebschGordan l m k = s • orthoTensor l m k := rfl
  clear_value s
  rw [hR]
  have hl := fun i => (realScale_pos l i).ne'
  have hm := fun j => (realScale_pos m j).ne'
  have hk := fun o => (realScale_pos k o).ne'
  refine ⟨⟨Matrix.diagonal fun i => s / realScale l i, Matrix.diagonal fun j => 1 / realScale m j,
      Matrix.diagonal fun o => realScale k o, ?_⟩,
    ⟨Matrix.diagonal fun i => realScale l i / s, Matrix.diagonal fun j => realScale m j,
      Matrix.diagonal fun o => 1 / realScale k o, ?_⟩⟩
  · rw [transform_diagonal]
    funext i j o
    simp only [orthoTensor, castTensor, Pi.smul_apply, smul_eq_mul]
    have := hl i; have := hm j
    field_simp
  · rw [transform_diagonal]
    funext i j o
    simp only [orthoTensor, castTensor, Pi.smul_apply, smul_eq_mul]
    have := hl i; have := hm j; have := hk o
    field_simp

/-- The real Clebsch–Gordan tensor has the border rank of the rational Clebsch–Gordan tensor. -/
theorem borderRank_realClebschGordan {l m k : ℕ} (hT : Triangle l m k) :
    borderRank (realClebschGordan l m k) = borderRank (clebschGordan l m k) := by
  have hmap := borderRank_map (L := ℝ) (clebschGordan l m k)
  have hcast : (fun i j o => algebraMap ℚ ℝ (clebschGordan l m k i j o)) =
      castTensor ℝ (clebschGordan l m k) := by
    funext i j o
    simp [castTensor]
  rw [(realClebschGordan_equivalent hT).borderRank_eq, ← hmap, hcast]

/-- The real Clebsch–Gordan tensor has the tensor rank over `ℝ` of the rational Clebsch–Gordan
tensor viewed over `ℝ`. -/
theorem tensorRank_realClebschGordan {l m k : ℕ} (hT : Triangle l m k) :
    tensorRank (realClebschGordan l m k) = tensorRank (castTensor ℝ (clebschGordan l m k)) :=
  (realClebschGordan_equivalent hT).tensorRank_eq

/-- The border rank of the real Clebsch–Gordan tensor is at least the largest of the three
dimensions under the triangle condition. -/
theorem le_borderRank_realClebschGordan {l m k : ℕ} (hT : Triangle l m k) :
    max (2 * l + 1) (max (2 * m + 1) (2 * k + 1)) ≤ borderRank (realClebschGordan l m k) := by
  rw [borderRank_realClebschGordan hT]
  exact le_borderRank_clebschGordan hT

end Orthonormal

end SO3Rep

namespace SO3Rep

section Fischer

/-- The product `α₀! α₁! α₂!` of the factorials of the exponents of a monomial in three
variables. -/
def monomialFactorial (α : Fin 3 →₀ ℕ) : ℕ := ∏ i, (α i).factorial

theorem monomialFactorial_pos (α : Fin 3 →₀ ℕ) : 0 < monomialFactorial α :=
  Finset.prod_pos fun _ _ => Nat.factorial_pos _

theorem monomialFactorial_add_single (α : Fin 3 →₀ ℕ) (i : Fin 3) :
    monomialFactorial (α + Finsupp.single i 1) = monomialFactorial α * (α i + 1) := by
  unfold monomialFactorial
  simp only [Fin.prod_univ_three, Finsupp.add_apply, Finsupp.single_apply]
  fin_cases i <;> simp [Nat.factorial_succ] <;> ring

/-- The Fischer pairing `⟨p, f⟩ = ∑ α! p_α f_α` of polynomials in three variables over `ℚ`, for
which multiplication by `xᵢ` is adjoint to `∂ᵢ`. -/
noncomputable def fischer (p f : MvPolynomial (Fin 3) ℚ) : ℚ :=
  ∑ α ∈ p.support, (monomialFactorial α : ℚ) * p.coeff α * f.coeff α

theorem fischer_eq_sum {p : MvPolynomial (Fin 3) ℚ} {s : Finset (Fin 3 →₀ ℕ)}
    (hs : p.support ⊆ s) (f : MvPolynomial (Fin 3) ℚ) :
    fischer p f = ∑ α ∈ s, (monomialFactorial α : ℚ) * p.coeff α * f.coeff α := by
  refine Finset.sum_subset hs fun α _ hα => ?_
  rw [notMem_support_iff.mp hα, mul_zero, zero_mul]

theorem fischer_comm (p f : MvPolynomial (Fin 3) ℚ) : fischer p f = fischer f p := by
  rw [fischer_eq_sum (Finset.subset_union_left (s₂ := f.support)),
    fischer_eq_sum (Finset.subset_union_right (s₁ := p.support)) p]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

theorem fischer_add_right (p f g : MvPolynomial (Fin 3) ℚ) :
    fischer p (f + g) = fischer p f + fischer p g := by
  simp only [fischer, AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, mul_add,
    Finset.sum_add_distrib]

theorem fischer_smul_right (p f : MvPolynomial (Fin 3) ℚ) (c : ℚ) :
    fischer p (c • f) = c * fischer p f := by
  simp only [fischer, coeff_smul, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

theorem fischer_zero_right (p : MvPolynomial (Fin 3) ℚ) : fischer p 0 = 0 := by
  simp [fischer]

theorem fischer_sum_right {ι : Type*} (s : Finset ι) (p : MvPolynomial (Fin 3) ℚ)
    (f : ι → MvPolynomial (Fin 3) ℚ) : fischer p (∑ j ∈ s, f j) = ∑ j ∈ s, fischer p (f j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fischer_zero_right]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, fischer_add_right, ih]

theorem fischer_add_left (p q f : MvPolynomial (Fin 3) ℚ) :
    fischer (p + q) f = fischer p f + fischer q f := by
  rw [fischer_comm, fischer_add_right, fischer_comm f, fischer_comm f]

theorem fischer_smul_left (p f : MvPolynomial (Fin 3) ℚ) (c : ℚ) :
    fischer (c • p) f = c * fischer p f := by
  rw [fischer_comm, fischer_smul_right, fischer_comm]

theorem fischer_monomial_left (α : Fin 3 →₀ ℕ) (c : ℚ) (f : MvPolynomial (Fin 3) ℚ) :
    fischer (monomial α c) f = monomialFactorial α * c * f.coeff α := by
  classical
  rw [fischer_eq_sum (s := {α}) (by rw [support_monomial]; split_ifs <;> simp)]
  simp

theorem fischer_one_left (f : MvPolynomial (Fin 3) ℚ) : fischer 1 f = f.coeff 0 := by
  rw [← C_1, C_apply, fischer_monomial_left]
  simp [monomialFactorial]

/-- Multiplication by `xᵢ` is adjoint to `∂ᵢ` for the Fischer pairing. -/
theorem fischer_X_mul (i : Fin 3) (p f : MvPolynomial (Fin 3) ℚ) :
    fischer (X i * p) f = fischer p (pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [fischer_comm, fischer_monomial_left, fischer_comm, pderiv_monomial, fischer_monomial_left,
      coeff_X_mul']
    by_cases hα : i ∈ α.support
    · simp only [hα, ↓reduceIte]
      have hle : Finsupp.single i 1 ≤ α := by
        rw [Finsupp.single_le_iff]
        exact Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hα)
      have h1 : α = (α - Finsupp.single i 1) + Finsupp.single i 1 := (tsub_add_cancel_of_le hle).symm
      have hw := monomialFactorial_add_single (α - Finsupp.single i 1) i
      rw [← h1] at hw
      have hai : α i = (α - Finsupp.single i 1 : Fin 3 →₀ ℕ) i + 1 := by
        conv_lhs => rw [h1]
        simp
      rw [hw, hai]
      push_cast
      ring
    · simp only [hα, ↓reduceIte, Finsupp.notMem_support_iff.mp hα]
      simp
  | add f g hf hg =>
    rw [fischer_add_right, hf, hg, map_add, fischer_add_right]

theorem fischer_self_pos {p : MvPolynomial (Fin 3) ℚ} (hp : p ≠ 0) : 0 < fischer p p := by
  apply Finset.sum_pos
  · intro α hα
    have h := mem_support_iff.mp hα
    have hw : (0 : ℚ) < monomialFactorial α := by exact_mod_cast monomialFactorial_pos α
    rw [mul_assoc]
    exact mul_pos hw (mul_self_pos.mpr h)
  · exact Finset.nonempty_iff_ne_empty.mpr fun h => hp (support_eq_empty.mp h)

/-- The square radius `x² + y² + z²`. -/
noncomputable def radiusSq : MvPolynomial (Fin 3) ℚ := X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2

theorem fischer_radiusSq_mul (p f : MvPolynomial (Fin 3) ℚ) :
    fischer (radiusSq * p) f = fischer p (laplacian f) := by
  have e : radiusSq * p = X 0 * (X 0 * p) + X 1 * (X 1 * p) + X 2 * (X 2 * p) := by
    unfold radiusSq
    ring
  rw [e, fischer_add_left, fischer_add_left, fischer_X_mul, fischer_X_mul, fischer_X_mul,
    fischer_X_mul, fischer_X_mul, fischer_X_mul, laplacian_apply, Fin.sum_univ_three,
    fischer_add_right, fischer_add_right]

theorem fischer_radiusSq_pow_mul (s : ℕ) (p f : MvPolynomial (Fin 3) ℚ) :
    fischer (radiusSq ^ s * p) f = fischer p ((laplacian ^ s) f) := by
  induction s generalizing f with
  | zero => simp
  | succ s ih =>
    rw [pow_succ', mul_assoc, fischer_radiusSq_mul, ih, ← Module.End.mul_apply, ← pow_succ]

/-- The Fischer pairing with `(x² + y² + z²)ˢ` is the constant term of `Δˢ f`. -/
theorem fischer_radiusSq_pow (s : ℕ) (f : MvPolynomial (Fin 3) ℚ) :
    fischer (radiusSq ^ s) f = ((laplacian ^ s) f).coeff 0 := by
  rw [← mul_one (radiusSq ^ s), fischer_radiusSq_pow_mul, fischer_one_left]

end Fischer

section DiffOp

/-- The partial derivative `∂ᵢ` as a linear endomorphism of polynomials in three variables. -/
noncomputable abbrev pderivEnd (i : Fin 3) : Module.End ℚ (MvPolynomial (Fin 3) ℚ) :=
  (pderiv i).toLinearMap

theorem commute_pderivEnd (i j : Fin 3) : Commute (pderivEnd i) (pderivEnd j) :=
  LinearMap.ext fun p => pderiv_comm i j p

/-- The differential operator `∂₀^α₀ ∂₁^α₁ ∂₂^α₂` of a monomial. -/
noncomputable def monomialDiffOp (α : Fin 3 →₀ ℕ) : Module.End ℚ (MvPolynomial (Fin 3) ℚ) :=
  pderivEnd 0 ^ α 0 * pderivEnd 1 ^ α 1 * pderivEnd 2 ^ α 2

theorem monomialDiffOp_zero : monomialDiffOp 0 = 1 := by
  simp [monomialDiffOp]

theorem monomialDiffOp_add_single (α : Fin 3 →₀ ℕ) (i : Fin 3) :
    monomialDiffOp (α + Finsupp.single i 1) = pderivEnd i * monomialDiffOp α := by
  unfold monomialDiffOp
  fin_cases i <;> simp [pow_succ', mul_assoc]
  · rw [← mul_assoc, ((commute_pderivEnd 0 1).pow_left _).eq, mul_assoc]
  · rw [← mul_assoc (pderivEnd 1 ^ α 1), ((commute_pderivEnd 1 2).pow_left _).eq, mul_assoc,
      ← mul_assoc (pderivEnd 0 ^ α 0), ((commute_pderivEnd 0 2).pow_left _).eq, mul_assoc]

/-- The differential operator `p(∂)` of a polynomial `p` in three variables, obtained by
substituting `∂ᵢ` for `xᵢ`. -/
noncomputable def diffOp : MvPolynomial (Fin 3) ℚ →ₗ[ℚ] Module.End ℚ (MvPolynomial (Fin 3) ℚ) :=
  (basisMonomials (Fin 3) ℚ).constr ℚ monomialDiffOp

theorem diffOp_monomial (α : Fin 3 →₀ ℕ) (c : ℚ) : diffOp (monomial α c) = c • monomialDiffOp α := by
  have e : monomial α c = c • (basisMonomials (Fin 3) ℚ α) := by
    rw [coe_basisMonomials, smul_monomial, smul_eq_mul, mul_one]
  rw [e, map_smul, diffOp, Basis.constr_basis]

theorem diffOp_C (a : ℚ) : diffOp (C a) = a • 1 := by
  rw [C_apply, diffOp_monomial, monomialDiffOp_zero]

theorem diffOp_mul_X (q : MvPolynomial (Fin 3) ℚ) (i : Fin 3) :
    diffOp (q * X i) = pderivEnd i * diffOp q := by
  induction q using MvPolynomial.induction_on' with
  | monomial α c =>
    rw [X, monomial_mul_monomial, mul_one, diffOp_monomial, diffOp_monomial, monomialDiffOp_add_single,
      mul_smul_comm]
  | add p q hp hq => rw [add_mul, map_add, hp, hq, map_add, mul_add]

/-- The Fischer pairing makes multiplication by `q` adjoint to the differential operator
`q(∂)`. -/
theorem fischer_mul_left (q p f : MvPolynomial (Fin 3) ℚ) :
    fischer (q * p) f = fischer p (diffOp q f) := by
  induction q using MvPolynomial.induction_on generalizing p f with
  | C a =>
    rw [diffOp_C, ← smul_eq_C_mul, fischer_smul_left, LinearMap.smul_apply, Module.End.one_apply,
      fischer_smul_right]
  | add q r hq hr =>
    rw [add_mul, fischer_add_left, hq, hr, map_add, LinearMap.add_apply, fischer_add_right]
  | mul_X q i hq =>
    rw [mul_assoc, hq, fischer_X_mul, diffOp_mul_X, Module.End.mul_apply]
    rfl

/-- The commutator of a differential operator with multiplication by `xᵢ`. -/
theorem diffOp_X_mul (q : MvPolynomial (Fin 3) ℚ) (i : Fin 3) (f : MvPolynomial (Fin 3) ℚ) :
    diffOp q (X i * f) = X i * diffOp q f + diffOp (pderiv i q) f := by
  induction q using MvPolynomial.induction_on generalizing f with
  | C a =>
    rw [diffOp_C, pderiv_C, map_zero, LinearMap.smul_apply, LinearMap.smul_apply,
      Module.End.one_apply, Module.End.one_apply, LinearMap.zero_apply, add_zero, mul_smul_comm]
  | add q r hq hr =>
    rw [map_add, LinearMap.add_apply, hq, hr, map_add, map_add, LinearMap.add_apply,
      LinearMap.add_apply]
    ring
  | mul_X q j hq =>
    have e1 : diffOp (q * X j) (X i * f) = pderiv j (diffOp q (X i * f)) := by
      rw [diffOp_mul_X]
      rfl
    have e2 : diffOp (q * X j) f = pderiv j (diffOp q f) := by
      rw [diffOp_mul_X]
      rfl
    have e3 : diffOp (pderiv i q * X j) f = pderiv j (diffOp (pderiv i q) f) := by
      rw [diffOp_mul_X]
      rfl
    rw [e1, e2, pderiv_mul, map_add, LinearMap.add_apply, e3, hq, map_add, pderiv_mul, pderiv_X,
      pderiv_X]
    by_cases hij : i = j
    · subst hij
      simp only [Pi.single_eq_same, mul_one, one_mul]
      ring
    · simp only [Pi.single_eq_of_ne hij, Pi.single_eq_of_ne (Ne.symm hij), mul_zero, zero_mul,
        zero_add, map_zero, LinearMap.zero_apply, add_zero]

theorem diffOp_one (q : MvPolynomial (Fin 3) ℚ) : diffOp q 1 = C (q.coeff 0) := by
  induction q using MvPolynomial.induction_on with
  | C a =>
    rw [diffOp_C, LinearMap.smul_apply, Module.End.one_apply, coeff_zero_C, smul_eq_C_mul, mul_one]
  | add q r hq hr =>
    rw [map_add, LinearMap.add_apply, hq, hr]
    simp
  | mul_X q i hq =>
    rw [diffOp_mul_X, Module.End.mul_apply, hq]
    simp [coeff_mul_X']

theorem laplacian_pderiv (i : Fin 3) (p : MvPolynomial (Fin 3) ℚ) :
    laplacian (pderiv i p) = pderiv i (laplacian p) := by
  rw [laplacian_apply, laplacian_apply, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_comm j i, pderiv_comm j i]

theorem diffOp_radiusSq_mul (q f : MvPolynomial (Fin 3) ℚ) :
    diffOp q (radiusSq * f) = radiusSq * diffOp q f + 2 * ∑ i, X i * diffOp (pderiv i q) f +
      diffOp (laplacian q) f := by
  have e : radiusSq * f = X 0 * (X 0 * f) + X 1 * (X 1 * f) + X 2 * (X 2 * f) := by
    unfold radiusSq
    ring
  rw [e, laplacian_apply, Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [map_add, LinearMap.add_apply, diffOp_X_mul]
  unfold radiusSq
  ring

/-- Hobson's formula: for a harmonic polynomial `h` homogeneous of degree `k`,
`h(∂) (x² + y² + z²)ˢ = 2ᵏ s!/(s - k)! (x² + y² + z²)^(s-k) h`. -/
theorem diffOp_radiusSq_pow {k : ℕ} {h : MvPolynomial (Fin 3) ℚ} (hh : h.IsHomogeneous k)
    (hΔ : laplacian h = 0) (s : ℕ) :
    diffOp h (radiusSq ^ s) = ((2 ^ k * s.descFactorial k : ℕ) : ℚ) • (radiusSq ^ (s - k) * h) := by
  induction k generalizing h s with
  | zero =>
    rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hh
    rw [hh, diffOp_C, LinearMap.smul_apply, Module.End.one_apply]
    simp [smul_eq_C_mul, mul_comm]
  | succ k ih =>
    induction s with
    | zero =>
      rw [pow_zero, diffOp_one, hh.coeff_eq_zero (by simp)]
      simp
    | succ s ihs =>
      have hd : ∀ i, diffOp (pderiv i h) (radiusSq ^ s) =
          ((2 ^ k * s.descFactorial k : ℕ) : ℚ) • (radiusSq ^ (s - k) * pderiv i h) :=
        fun i => ih hh.pderiv (by rw [laplacian_pderiv, hΔ, map_zero]) s
      have he := hh.sum_X_mul_pderiv
      rw [pow_succ', diffOp_radiusSq_mul, hΔ, map_zero, LinearMap.zero_apply, add_zero, ihs]
      have hsum : ∑ i, X i * diffOp (pderiv i h) (radiusSq ^ s) =
          ((2 ^ k * s.descFactorial k : ℕ) : ℚ) • (radiusSq ^ (s - k) * ((k + 1) • h)) := by
        rw [← he, Finset.mul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hd i, mul_smul_comm, mul_left_comm]
      rw [hsum, Nat.succ_descFactorial_succ, Nat.descFactorial_succ]
      rcases Nat.lt_or_ge s (k + 1) with hs | hs
      · have h3 : s - k = 0 := by omega
        have h4 : s + 1 - (k + 1) = 0 := by omega
        have h5 : ((s.descFactorial k : ℕ) : ℚ) * (k + 1) = (s + 1) * s.descFactorial k := by
          rcases Nat.lt_or_ge s k with h | h
          · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]
            simp
          · rw [show s = k by omega]
            ring
        rw [h3, h4]
        simp only [smul_eq_C_mul, nsmul_eq_mul, pow_zero, one_mul, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, map_mul, map_pow, map_ofNat, map_natCast,
          map_add, map_one, zero_mul, mul_zero]
        have h5' := congrArg (C : ℚ → MvPolynomial (Fin 3) ℚ) h5
        simp only [map_mul, map_add, map_natCast, map_one] at h5'
        linear_combination (2 * 2 ^ k * h) * h5'
      · obtain ⟨u, rfl⟩ : ∃ u, s = k + 1 + u := ⟨s - (k + 1), by omega⟩
        rw [show k + 1 + u - (k + 1) = u by omega, show k + 1 + u - k = u + 1 by omega,
          show k + 1 + u + 1 - (k + 1) = u + 1 by omega]
        simp only [smul_eq_C_mul, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
          Nat.cast_add, Nat.cast_one, map_mul, map_pow, map_ofNat, map_natCast, map_add, map_one]
        ring

end DiffOp

section GauntNonzero

/-- The real part `cos_a cos_b + sin_a sin_b` of `(x + iy)^a (x - iy)^b`. -/
noncomputable def sectoralPair (a b : ℕ) : MvPolynomial (Fin 3) ℚ :=
  cosPoly a * cosPoly b + sinPoly a * sinPoly b

theorem sectoralPair_comm (a b : ℕ) : sectoralPair a b = sectoralPair b a := by
  unfold sectoralPair
  ring

theorem sectoralPair_succ_succ (a b : ℕ) :
    sectoralPair (a + 1) (b + 1) = (X 0 ^ 2 + X 1 ^ 2) * sectoralPair a b := by
  unfold sectoralPair
  rw [cosPoly_succ, sinPoly_succ, cosPoly_succ, sinPoly_succ]
  ring

/-- `(x + iy)^(q+b) (x - iy)^b = (x² + y²)ᵇ (x + iy)^q`, on real parts. -/
theorem sectoralPair_add_right (q b : ℕ) :
    sectoralPair (q + b) b = (X 0 ^ 2 + X 1 ^ 2) ^ b * cosPoly q := by
  induction b with
  | zero => simp [sectoralPair]
  | succ b ih => rw [← add_assoc, sectoralPair_succ_succ, ih, pow_succ' (X 0 ^ 2 + X 1 ^ 2) b,
    mul_assoc]

theorem laplacian_sectoralPair (a b : ℕ) :
    laplacian (sectoralPair (a + 1) (b + 1)) = (4 * (a + 1) * (b + 1)) • sectoralPair a b := by
  obtain ⟨c0, c1, s0, s1⟩ := pderiv_sectoral (K := ℚ) a
  obtain ⟨d0, d1, t0, t1⟩ := pderiv_sectoral (K := ℚ) b
  unfold sectoralPair
  rw [map_add, laplacian_mul, laplacian_mul, laplacian_cosPoly, laplacian_cosPoly,
    laplacian_sinPoly, laplacian_sinPoly, Fin.sum_univ_three, Fin.sum_univ_three, c0, c1, s0, s1,
    d0, d1, t0, t1, (pderiv_two_sectoral (a + 1)).1, (pderiv_two_sectoral (a + 1)).2,
    (pderiv_two_sectoral (b + 1)).1, (pderiv_two_sectoral (b + 1)).2]
  simp only [nsmul_eq_mul]
  push_cast
  ring

theorem laplacian_pow_sectoralPair (t : ℕ) :
    ∀ a b : ℕ, t ≤ a → t ≤ b → (laplacian ^ t) (sectoralPair a b) =
      (4 ^ t * a.descFactorial t * b.descFactorial t) • sectoralPair (a - t) (b - t) := by
  induction t with
  | zero => intro a b _ _; simp
  | succ t ih =>
    intro a b ha hb
    obtain ⟨a, rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    obtain ⟨b, rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rw [pow_succ, Module.End.mul_apply, laplacian_sectoralPair, map_nsmul,
      ih a b (by omega) (by omega), smul_smul, Nat.succ_descFactorial_succ,
      Nat.succ_descFactorial_succ, show a + 1 - (t + 1) = a - t by omega,
      show b + 1 - (t + 1) = b - t by omega]
    congr 1
    ring

theorem pderiv_two_sumSqXY_pow_mul_cosPoly (b q : ℕ) :
    pderiv 2 ((X 0 ^ 2 + X 1 ^ 2) ^ b * cosPoly q : MvPolynomial (Fin 3) ℚ) = 0 := by
  rw [pderiv_mul, (pderiv_two_sectoral q).1, mul_zero, add_zero, pderiv_pow]
  simp [pderiv_X]

theorem fischer_X_mul_right (i : Fin 3) (p f : MvPolynomial (Fin 3) ℚ) :
    fischer p (X i * f) = fischer (pderiv i p) f := by
  rw [fischer_comm, fischer_X_mul, fischer_comm]

theorem zonalCoeff_ne_zero (b q : ℕ) : zonalCoeff (K := ℚ) (2 * b) q b ≠ 0 := by
  unfold zonalCoeff
  have h1 : ((2 * b).descFactorial (2 * b) : ℚ) ≠ 0 := by
    rw [Nat.descFactorial_self]
    exact_mod_cast Nat.factorial_ne_zero _
  have h2 : (q.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  have h3 : (4 : ℚ) ^ b * (b.factorial : ℚ) * ((b + q).factorial : ℚ) ≠ 0 := by
    have := Nat.factorial_ne_zero b
    have := Nat.factorial_ne_zero (b + q)
    positivity
  exact div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num)) h1) h2) h3

/-- The Fischer pairing of `(x² + y²)ᵇ Re (x + iy)^q` with the cosine solid harmonic of degree
`q + 2b` and order `q` is the coefficient of `(x² + y²)ᵇ` in its zonal factor times the square
norm of `(x² + y²)ᵇ Re (x + iy)^q`. -/
theorem fischer_sectoralPair_cosHarmonic (q b : ℕ) :
    fischer (sectoralPair (q + b) b) (cosHarmonic (q + 2 * b) q) =
      zonalCoeff (2 * b) q b *
        fischer ((X 0 ^ 2 + X 1 ^ 2) ^ b * cosPoly q) ((X 0 ^ 2 + X 1 ^ 2) ^ b * cosPoly q) := by
  rw [sectoralPair_add_right, cosHarmonic, show q + 2 * b - q = 2 * b by omega, zonalPoly,
    map_sum, Finset.sum_mul, fischer_sum_right, Finset.sum_eq_single b]
  · rw [zsSubst_monomial, show 2 * b - 2 * b = 0 by omega, pow_zero, mul_one, mul_assoc,
      ← smul_eq_C_mul, fischer_smul_right]
  · intro j hj hjb
    simp only [Finset.mem_range] at hj
    rw [zsSubst_monomial, show 2 * b - 2 * j = (2 * b - 2 * j - 1) + 1 by omega,
      pow_succ' (X 2 : MvPolynomial (Fin 3) ℚ), mul_assoc, ← smul_eq_C_mul, fischer_smul_right]
    rw [show ((X 0 ^ 2 + X 1 ^ 2) ^ j * (X 2 * X 2 ^ (2 * b - 2 * j - 1)) * cosPoly q :
        MvPolynomial (Fin 3) ℚ) = X 2 * ((X 0 ^ 2 + X 1 ^ 2) ^ j * X 2 ^ (2 * b - 2 * j - 1) *
          cosPoly q) by ring, fischer_X_mul_right, pderiv_two_sumSqXY_pow_mul_cosPoly]
    simp [fischer]
  · intro hb
    simp at hb

theorem sumSqXY_pow_mul_cosPoly_ne_zero (b q : ℕ) :
    ((X 0 ^ 2 + X 1 ^ 2) ^ b * cosPoly q : MvPolynomial (Fin 3) ℚ) ≠ 0 := by
  intro h
  have := congrArg (eval ![(1 : ℚ), 0, 0]) h
  simp [(eval_sectoral (K := ℚ) q).1] at this

/-- For a harmonic polynomial `h` homogeneous of degree `k`, the constant term of `Δ^(k+t) (F h)`
is `2ᵏ (k+t)!/t!` times the Fischer pairing of `Δᵗ F` with `h`. -/
theorem coeff_laplacian_pow_mul_harmonic {k : ℕ} (t : ℕ) {h : MvPolynomial (Fin 3) ℚ}
    (hh : h.IsHomogeneous k) (hΔ : laplacian h = 0) (F : MvPolynomial (Fin 3) ℚ) :
    ((laplacian ^ (k + t)) (F * h)).coeff 0 =
      ((2 ^ k * (k + t).descFactorial k : ℕ) : ℚ) * fischer ((laplacian ^ t) F) h := by
  rw [← fischer_radiusSq_pow, fischer_comm, mul_comm F h, fischer_mul_left, diffOp_radiusSq_pow hh hΔ,
    fischer_smul_right, Nat.add_sub_cancel_left, fischer_comm, fischer_radiusSq_pow_mul,
    fischer_comm]

end GauntNonzero


/-- The Gaunt tensor is nonzero when `l + m + k` is even and the triangle condition holds. -/
theorem gaunt_ne_zero {l m k : ℕ} (hT : Triangle l m k) (he : Even (l + m + k)) :
    gaunt l m k ≠ 0 := by
  obtain ⟨n, hn⟩ := he
  obtain ⟨h1, h2, h3⟩ := hT
  obtain ⟨t, rfl⟩ : ∃ t, n = k + t := ⟨n - k, by omega⟩
  have hta : t ≤ l := by omega
  have htb : t ≤ m := by omega
  obtain ⟨q, b, hqb, hP⟩ : ∃ q b, k = q + 2 * b ∧
      sectoralPair (l - t) (m - t) = sectoralPair (q + b) b := by
    rcases le_total (m - t) (l - t) with h | h
    · exact ⟨l - t - (m - t), m - t, by omega, by rw [show l - t - (m - t) + (m - t) = l - t by omega]⟩
    · exact ⟨m - t - (l - t), l - t, by omega, by
        rw [sectoralPair_comm, show m - t - (l - t) + (l - t) = m - t by omega]⟩
  have hqk : q ≤ k := by omega
  intro hG
  let o : Fin (2 * k + 1) := ⟨k + q, by omega⟩
  have hY : solidHarmonic (K := ℚ) k o = cosHarmonic k q := by
    simp [solidHarmonic, o]
  have hcc : sphereMean (K := ℚ) (l + m + k) (cosPoly l * cosPoly m * cosHarmonic k q) = 0 := by
    have h := congrFun (congrFun (congrFun hG ⟨2 * l, by omega⟩) ⟨2 * m, by omega⟩) o
    simp only [gaunt, Pi.zero_apply] at h
    rwa [solidHarmonic_top, solidHarmonic_top, hY] at h
  have hss : sphereMean (K := ℚ) (l + m + k) (sinPoly l * sinPoly m * cosHarmonic k q) = 0 := by
    rcases Nat.eq_zero_or_pos l with hl | hl
    · rw [hl, sinPoly_zero, zero_mul, zero_mul, map_zero]
    rcases Nat.eq_zero_or_pos m with hm | hm
    · rw [hm, sinPoly_zero, mul_zero, zero_mul, map_zero]
    have h := congrFun (congrFun (congrFun hG ⟨0, by omega⟩) ⟨0, by omega⟩) o
    simp only [gaunt, Pi.zero_apply] at h
    rwa [solidHarmonic_bot hl, solidHarmonic_bot hm, hY] at h
  have hsum : sphereMean (K := ℚ) (l + m + k) (sectoralPair l m * cosHarmonic k q) = 0 := by
    rw [sectoralPair, add_mul, map_add, hcc, hss, add_zero]
  have hh := mem_harmonicSubmodule.mp (cosHarmonic_mem (K := ℚ) hqk)
  rw [sphereMean_apply, show (l + m + k) / 2 = k + t by omega,
    coeff_laplacian_pow_mul_harmonic t hh.1 hh.2, laplacian_pow_sectoralPair t l m hta htb,
    ← Nat.cast_smul_eq_nsmul ℚ, fischer_smul_left, hP] at hsum
  have hk : cosHarmonic (K := ℚ) k q = cosHarmonic (q + 2 * b) q := by rw [← hqb]
  rw [hk, fischer_sectoralPair_cosHarmonic] at hsum
  have hpos := fischer_self_pos (sumSqXY_pow_mul_cosPoly_ne_zero b q)
  have hd1 : (k + t).descFactorial k ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have hd2 : l.descFactorial t ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have hd3 : m.descFactorial t ≠ 0 := by
    rw [Ne, Nat.descFactorial_eq_zero_iff_lt]
    omega
  have hf : ((l + m + k + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simp only [mul_eq_zero, inv_eq_zero, Nat.cast_eq_zero, pow_eq_zero_iff', OfNat.ofNat_ne_zero,
    ne_eq, false_and, hf, hd1, hd2, hd3, zonalCoeff_ne_zero, hpos.ne', or_self] at hsum

/-- When `l + m + k` is even and the triangle condition holds, the Gaunt tensor is a nonzero
rational multiple of the Clebsch–Gordan tensor contracted in the third mode with the Gram matrix
of the sphere mean. -/
theorem gaunt_eq_smul_of_even {l m k : ℕ} (hT : Triangle l m k) (he : Even (l + m + k)) :
    ∃ t : ℚ, t ≠ 0 ∧ gaunt l m k = t • Tensor.mapThird (gram k) (clebschGordan l m k) := by
  obtain ⟨t, ht⟩ := gaunt_eq_smul l m k
  refine ⟨t, fun h0 => gaunt_ne_zero hT he ?_, ht⟩
  rw [ht, h0, zero_smul]

/-- The Gaunt tensor is nonzero exactly when `l + m + k` is even and the triangle condition
holds. -/
theorem gaunt_ne_zero_iff (l m k : ℕ) : gaunt l m k ≠ 0 ↔ Even (l + m + k) ∧ Triangle l m k :=
  ⟨even_and_triangle_of_gaunt_ne_zero, fun h => gaunt_ne_zero h.2 h.1⟩

end SO3Rep

end OpenTanuki.RepresentationTheory
