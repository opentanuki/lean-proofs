import OpenTanuki.AlgebraicGroups.Basic
import Mathlib.RingTheory.Nilpotent.Exp
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.RingTheory.Polynomial.Nilpotent

/-! The truncated exponential `exp_N(X) := ∑_{k < N} X^k / k!` in an algebra over a commutative
ring `R`, where `1 / k!` is the inverse of `k!` in `R` when it is a unit, and its coordinate
polynomials on square matrices. For commuting `X` and `Y` with `X^a = 0` and `Y^b = 0`,
`exp_N(X + Y) = exp_N(X) exp_N(Y)` when `a + b - 1 ≤ N` and `(N - 1)!` is a unit in `R`.
Algebra homomorphisms, in particular conjugation by a unit, commute with `exp_N`, and over a
`ℚ`-algebra `exp_N(X)` is Mathlib's `IsNilpotent.exp X` when `X^N = 0`.

A nilpotent `n × n` matrix over a reduced ring satisfies `X^n = 0`, so the exponential of
nilpotent `n × n` matrices is the polynomial map `exp_n` of degree `n - 1` in the entries; it
needs `(n - 1)!` to be a unit, so characteristic `0` or a prime characteristic `p ≥ n`. For commuting
nilpotent `n × n` matrices over a field every product `X^i Y^j` with `i + j ≥ n` vanishes (the
spans of the images of the products of each degree strictly decrease until they vanish), so
`exp_n(X + Y) = exp_n(X) exp_n(Y)` whenever `(n - 1)!` is nonzero. -/

namespace OpenTanuki.AlgebraicGroups

open Finset MvPolynomial GroupTheory.Coordinates
open scoped Nat

variable (R : Type*) [CommRing R] {A : Type*} [Ring A] [Algebra R A]

/-- The truncated exponential `exp_N(X) := ∑_{k < N} (k!)⁻¹ X^k`, with `(k!)⁻¹` the inverse of
`k!` in `R` when `k!` is a unit. -/
noncomputable def expTrunc (N : ℕ) (X : A) : A :=
  ∑ k ∈ range N, Ring.inverse (k ! : R) • X ^ k

variable {R}

/-- The exponential of `0` is `1` for every positive truncation. -/
theorem expTrunc_zero (N : ℕ) (hN : 0 < N) : expTrunc R N (0 : A) = 1 := by
  rw [expTrunc, Finset.sum_eq_single 0 (fun k _ hk => by rw [zero_pow hk, smul_zero])
    (fun h => absurd (Finset.mem_range.mpr hN) h)]
  simp

/-- Terms of degree at least `a` vanish when `X^a = 0`, so the truncation can be lowered to `a`. -/
theorem expTrunc_of_pow_eq_zero {X : A} {a N : ℕ} (hX : X ^ a = 0) (haN : a ≤ N) :
    expTrunc R N X = expTrunc R a X := by
  refine (Finset.sum_subset (Finset.range_subset_range.mpr haN) fun k hk hka => ?_).symm
  rw [Finset.mem_range, not_lt] at hka
  rw [pow_eq_zero_of_le hka hX, smul_zero]

/-- An algebra homomorphism commutes with the truncated exponential. -/
theorem map_expTrunc {B : Type*} [Ring B] [Algebra R B] (f : A →ₐ[R] B) (N : ℕ) (X : A) :
    f (expTrunc R N X) = expTrunc R N (f X) := by
  simp only [expTrunc, map_sum, map_smul, map_pow]

/-- Conjugation by a unit commutes with the truncated exponential:
`exp_N(g X g⁻¹) = g exp_N(X) g⁻¹`. -/
theorem expTrunc_conj (g : Aˣ) (N : ℕ) (X : A) :
    expTrunc R N (↑g * X * ↑g⁻¹) = ↑g * expTrunc R N X * ↑g⁻¹ := by
  simp only [expTrunc, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Units.conj_pow]

private theorem isUnit_factorial_of_le {k N : ℕ} (hk : k ≤ N) (hN : IsUnit (N ! : R)) :
    IsUnit (k ! : R) := by
  obtain ⟨c, hc⟩ := Nat.factorial_dvd_factorial hk
  rw [hc, Nat.cast_mul] at hN
  exact isUnit_of_mul_isUnit_left hN

/-- The double sum over `k < N` and the pairs `(i, j)` with `i + j = k` is the sum over `i < N`
and `j < N` of a function vanishing when `i + j ≥ N`. -/
private theorem sum_antidiagonal_eq_sum_product {M : Type*} [AddCommMonoid M] (g : ℕ → ℕ → M)
    {N : ℕ} (hg : ∀ i j, N ≤ i + j → g i j = 0) :
    ∑ k ∈ range N, ∑ p ∈ antidiagonal k, g p.1 p.2 = ∑ i ∈ range N, ∑ j ∈ range N, g i j := by
  rw [Finset.sum_sigma', ← Finset.sum_product']
  refine (Finset.sum_bij_ne_zero (fun p _ _ => ⟨p.1 + p.2, p⟩) ?_ ?_ ?_ ?_).symm
  · intro p _ hne
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal, and_true]
    by_contra h
    exact hne (hg _ _ (by omega))
  · intro p _ _ q _ _ h
    simp only [Sigma.mk.injEq] at h
    exact eq_of_heq h.2
  · intro s hs hne
    simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hs
    refine ⟨s.2, ?_, hne, ?_⟩
    · simp only [Finset.mem_product, Finset.mem_range]
      omega
    · rcases s with ⟨k, p⟩
      simp only at hs ⊢
      rw [hs.2]
  · intro p _ _
    rfl

/-- The exponential of a sum of commuting elements is the product of their exponentials when
`X^i Y^j = 0` for all `i + j ≥ N` and `(N - 1)!` is a unit. -/
theorem expTrunc_add_of_commute_of_mul_eq_zero {X Y : A} (hc : Commute X Y) {N : ℕ}
    (h : ∀ i j, N ≤ i + j → X ^ i * Y ^ j = 0) (hu : IsUnit ((N - 1)! : R)) :
    expTrunc R N (X + Y) = expTrunc R N X * expTrunc R N Y := by
  have hunit : ∀ k, k < N → IsUnit (k ! : R) := fun k hk =>
    isUnit_factorial_of_le (by omega) hu
  let g : ℕ → ℕ → A := fun i j => (Ring.inverse (i ! : R) * Ring.inverse (j ! : R)) •
    (X ^ i * Y ^ j)
  have hg : ∀ i j, N ≤ i + j → g i j = 0 := fun i j hij => by
    simp only [g, h i j hij, smul_zero]
  have hprod : expTrunc R N X * expTrunc R N Y = ∑ i ∈ range N, ∑ j ∈ range N, g i j := by
    rw [expTrunc, expTrunc, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [g, smul_mul_smul_comm]
  rw [hprod, ← sum_antidiagonal_eq_sum_product g hg, expTrunc]
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Commute.add_pow' hc, Finset.smul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.mem_antidiagonal] at hp
  rw [Finset.mem_range] at hk
  have hk' := hunit k hk
  have hi := hunit p.1 (by omega)
  have hj := hunit p.2 (by omega)
  have hchoose : (k.choose p.1 : R) * (p.1 ! : R) * (p.2 ! : R) = (k ! : R) := by
    have h := Nat.choose_mul_factorial_mul_factorial (n := k) (k := p.1) (by omega)
    rw [show k - p.1 = p.2 by omega] at h
    have h' := congrArg (Nat.cast : ℕ → R) h
    push_cast at h'
    exact h'
  have hc' : (k.choose p.1 : R) =
      (k ! : R) * (Ring.inverse (p.1 ! : R) * Ring.inverse (p.2 ! : R)) := by
    rw [← hchoose, show (k.choose p.1 : R) * (p.1 ! : R) * (p.2 ! : R) *
        (Ring.inverse (p.1 ! : R) * Ring.inverse (p.2 ! : R)) = (k.choose p.1 : R) *
        ((p.1 ! : R) * Ring.inverse (p.1 ! : R)) * ((p.2 ! : R) * Ring.inverse (p.2 ! : R)) by ring,
      Ring.mul_inverse_cancel _ hi, Ring.mul_inverse_cancel _ hj, mul_one, mul_one]
  have hcoef : Ring.inverse (k ! : R) * (k.choose p.1 : R) =
      Ring.inverse (p.1 ! : R) * Ring.inverse (p.2 ! : R) := by
    rw [hc', ← mul_assoc, Ring.inverse_mul_cancel _ hk', one_mul]
  simp only [g]
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, hcoef]

/-- The exponential of a sum of commuting elements with `X^a = 0` and `Y^b = 0` is the product
of their exponentials, for every truncation `N ≥ a + b - 1` such that `(N - 1)!` is a unit. -/
theorem expTrunc_add_of_commute {X Y : A} (hc : Commute X Y) {a b N : ℕ} (hX : X ^ a = 0)
    (hY : Y ^ b = 0) (hN : a + b ≤ N + 1) (hu : IsUnit ((N - 1)! : R)) :
    expTrunc R N (X + Y) = expTrunc R N X * expTrunc R N Y := by
  refine expTrunc_add_of_commute_of_mul_eq_zero hc (fun i j hij => ?_) hu
  rcases le_or_gt a i with hi | hi
  · rw [pow_eq_zero_of_le hi hX, zero_mul]
  · rw [pow_eq_zero_of_le (by omega : b ≤ j) hY, mul_zero]

/-- The exponential of `-X` is the inverse of the exponential of `X` when `X^a = 0` and
`(N - 1)!` is a unit for some `N ≥ 2a - 1`. -/
theorem expTrunc_mul_expTrunc_neg {X : A} {a N : ℕ} (hX : X ^ a = 0) (hN : a + a ≤ N + 1)
    (hu : IsUnit ((N - 1)! : R)) : expTrunc R N X * expTrunc R N (-X) = 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN0
  · have : Subsingleton A := subsingleton_of_zero_eq_one (by
      rw [← hX, show a = 0 by omega, pow_zero])
    exact Subsingleton.elim _ _
  rw [← expTrunc_add_of_commute (Commute.neg_right (Commute.refl X)) hX
    (by rw [neg_pow, hX, mul_zero]) hN hu, add_neg_cancel, expTrunc_zero N hN0]

/-- Over a `ℚ`-algebra the truncated exponential of an element with `X^N = 0` is Mathlib's
exponential `IsNilpotent.exp X`. -/
theorem expTrunc_eq_exp [Algebra ℚ R] [Module ℚ A] [IsScalarTower ℚ R A] {X : A} {N : ℕ}
    (h : X ^ N = 0) : expTrunc R N X = IsNilpotent.exp X := by
  rw [IsNilpotent.exp_eq_sum h, expTrunc]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : (k ! : R) * algebraMap ℚ R (k ! : ℚ)⁻¹ = 1 := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_inv_cancel₀ (by positivity), map_one]
  have hinv : Ring.inverse (k ! : R) = algebraMap ℚ R (k ! : ℚ)⁻¹ := by
    have h := (Ring.inverse_mul_eq_iff_eq_mul (k ! : R) 1 _
      (IsUnit.of_mul_eq_one _ hk)).mpr hk.symm
    rwa [mul_one] at h
  rw [hinv, algebraMap_smul]

section Matrix

variable {n : ℕ}

/-- A nilpotent `n × n` matrix over a reduced commutative ring satisfies `X^n = 0`. -/
theorem pow_eq_zero_of_isNilpotent {K : Type*} [CommRing K] [IsReduced K]
    {X : Matrix (Fin n) (Fin n) K} (hX : IsNilpotent X) : X ^ n = 0 := by
  have hc : X.charpoly = Polynomial.X ^ n := by
    have h := Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hX
    rw [Fintype.card_fin] at h
    refine sub_eq_zero.mp (Polynomial.ext fun k => ?_)
    rw [Polynomial.coeff_zero]
    exact (Polynomial.isNilpotent_iff.mp h k).eq_zero
  have h := Matrix.aeval_self_charpoly X
  rwa [hc, map_pow, Polynomial.aeval_X] at h

/-- The coordinate polynomials of the truncated exponential `exp_N` on `n × n` matrices, as
polynomials of degree `N - 1` in the row-major entries. -/
noncomputable def expPoly (R : Type*) [CommRing R] (n N : ℕ) :
    Fin (n * n) → MvPolynomial (Fin (n * n)) R :=
  vecOfMatrix (expTrunc R N (matrixVariables R (n := n) id))

/-- Evaluating the exponential polynomials at the entries of a matrix gives the entries of its
truncated exponential. -/
theorem aeval_expPoly {S : Type*} [CommRing S] [Algebra R S] (N : ℕ)
    (X : Matrix (Fin n) (Fin n) S) (i : Fin (n * n)) :
    aeval (vecOfMatrix X) (expPoly R n N i) = vecOfMatrix (expTrunc R N X) i := by
  have hX : (aeval (vecOfMatrix X) : MvPolynomial (Fin (n * n)) R →ₐ[R] S).mapMatrix
      (matrixVariables R id) = X := by
    rw [MatrixAlgGroup.aeval_matrixVariables]
    ext a b
    simp only [Matrix.of_apply, id_eq, vecOfMatrix, Equiv.symm_apply_apply]
  calc aeval (vecOfMatrix X) (expPoly R n N i)
      = vecOfMatrix ((aeval (vecOfMatrix X) : MvPolynomial (Fin (n * n)) R →ₐ[R] S).mapMatrix
          (expTrunc R N (matrixVariables R id))) i := rfl
    _ = vecOfMatrix (expTrunc R N X) i := by rw [map_expTrunc, hX]

/-- The span of the images of the products `X^p Y^q` with `p + q ≥ k`. -/
private def imageFrom {K : Type*} [Field K] (X Y : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    Submodule K (Fin n → K) :=
  ⨆ (p : ℕ × ℕ) (_ : k ≤ p.1 + p.2), LinearMap.range (X ^ p.1 * Y ^ p.2).mulVecLin

private theorem range_le_imageFrom {K : Type*} [Field K] (X Y : Matrix (Fin n) (Fin n) K)
    {k : ℕ} (p : ℕ × ℕ) (hp : k ≤ p.1 + p.2) :
    LinearMap.range (X ^ p.1 * Y ^ p.2).mulVecLin ≤ imageFrom X Y k :=
  le_iSup₂_of_le (f := fun (p : ℕ × ℕ) (_ : k ≤ p.1 + p.2) =>
    LinearMap.range (X ^ p.1 * Y ^ p.2).mulVecLin) p hp le_rfl

private theorem imageFrom_succ_le {K : Type*} [Field K] (X Y : Matrix (Fin n) (Fin n) K) (k : ℕ) :
    imageFrom X Y (k + 1) ≤ imageFrom X Y k :=
  iSup₂_le fun p hp => range_le_imageFrom X Y p (by omega)

private theorem imageFrom_succ_le_map {K : Type*} [Field K] (X Y : Matrix (Fin n) (Fin n) K)
    (k : ℕ) : imageFrom X Y (k + 1) ≤
      (imageFrom X Y k).map X.mulVecLin ⊔ (imageFrom X Y k).map Y.mulVecLin := by
  refine iSup₂_le fun p hp => ?_
  rcases p with ⟨a, b⟩
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · obtain ⟨b, rfl⟩ := Nat.exists_eq_add_of_lt (show 0 < b by simp at hp; omega)
    refine le_sup_of_le_right ?_
    rw [show X ^ 0 * Y ^ (0 + b + 1) = Y * (X ^ 0 * Y ^ b) by rw [pow_zero, one_mul, one_mul,
      zero_add, pow_succ'], Matrix.mulVecLin_mul, LinearMap.range_comp]
    exact Submodule.map_mono (range_le_imageFrom X Y (0, b) (by simp at hp ⊢; omega))
  · obtain ⟨a, rfl⟩ := Nat.exists_eq_add_of_lt ha
    refine le_sup_of_le_left ?_
    rw [show X ^ (0 + a + 1) * Y ^ b = X * (X ^ a * Y ^ b) by rw [zero_add, pow_succ', mul_assoc],
      Matrix.mulVecLin_mul, LinearMap.range_comp]
    exact Submodule.map_mono (range_le_imageFrom X Y (a, b) (by simp at hp ⊢; omega))

private theorem map_imageFrom_le {K : Type*} [Field K] {X Y : Matrix (Fin n) (Fin n) K}
    (hc : Commute X Y) (k : ℕ) :
    (imageFrom X Y k).map X.mulVecLin ⊔ (imageFrom X Y k).map Y.mulVecLin ≤
      imageFrom X Y (k + 1) := by
  refine sup_le ?_ ?_ <;> rw [imageFrom, Submodule.map_iSup] <;>
    refine iSup_le fun p => ?_ <;> rw [Submodule.map_iSup] <;> refine iSup_le fun hp => ?_ <;>
    rw [← LinearMap.range_comp, ← Matrix.mulVecLin_mul]
  · rw [← mul_assoc, ← pow_succ']
    exact range_le_imageFrom X Y (p.1 + 1, p.2) (by simp only; omega)
  · rw [← mul_assoc, (hc.symm.pow_right p.1).eq, mul_assoc, ← pow_succ']
    exact range_le_imageFrom X Y (p.1, p.2 + 1) (by simp only; omega)

private theorem imageFrom_eq_bot {K : Type*} [Field K] {X Y : Matrix (Fin n) (Fin n) K}
    {a b : ℕ} (hX : X ^ a = 0) (hY : Y ^ b = 0) : imageFrom X Y (a + b) = ⊥ := by
  refine eq_bot_iff.mpr (iSup₂_le fun p hp => ?_)
  rcases le_or_gt a p.1 with h | h
  · rw [pow_eq_zero_of_le h hX, zero_mul, Matrix.mulVecLin_zero, LinearMap.range_zero]
  · rw [pow_eq_zero_of_le (by omega : b ≤ p.2) hY, mul_zero, Matrix.mulVecLin_zero,
      LinearMap.range_zero]

/-- For commuting nilpotent `n × n` matrices over a field, every product `X^i Y^j` with
`i + j ≥ n` vanishes. -/
theorem pow_mul_pow_eq_zero_of_commute {K : Type*} [Field K] {X Y : Matrix (Fin n) (Fin n) K}
    (hc : Commute X Y) (hX : IsNilpotent X) (hY : IsNilpotent Y) {i j : ℕ} (hij : n ≤ i + j) :
    X ^ i * Y ^ j = 0 := by
  have hXn := pow_eq_zero_of_isNilpotent hX
  have hYn := pow_eq_zero_of_isNilpotent hY
  have hanti : ∀ {j k : ℕ}, j ≤ k → imageFrom X Y k ≤ imageFrom X Y j := fun hjk =>
    iSup₂_le fun p hp => range_le_imageFrom X Y p (le_trans hjk hp)
  have hstable : ∀ k, imageFrom X Y (k + 1) = imageFrom X Y k → imageFrom X Y k = ⊥ := by
    intro k hk
    have hstep : ∀ t, imageFrom X Y (k + t) = imageFrom X Y k := by
      intro t
      induction t with
      | zero => rfl
      | succ t ih =>
        refine le_antisymm (ih ▸ hanti (by omega)) ?_
        calc imageFrom X Y k = imageFrom X Y (k + 1) := hk.symm
          _ ≤ (imageFrom X Y k).map X.mulVecLin ⊔ (imageFrom X Y k).map Y.mulVecLin :=
            imageFrom_succ_le_map X Y k
          _ = (imageFrom X Y (k + t)).map X.mulVecLin ⊔
              (imageFrom X Y (k + t)).map Y.mulVecLin := by rw [ih]
          _ ≤ imageFrom X Y (k + t + 1) := map_imageFrom_le hc (k + t)
          _ = imageFrom X Y (k + (t + 1)) := by rw [add_assoc]
    rw [← hstep (n + n)]
    exact eq_bot_iff.mpr ((hanti (by omega)).trans (imageFrom_eq_bot hXn hYn).le)
  have hdim : ∀ k, imageFrom X Y k = ⊥ ∨ Module.finrank K (imageFrom X Y k) + k ≤ n := by
    intro k
    induction k with
    | zero =>
      right
      simpa using (Submodule.finrank_le (imageFrom X Y 0)).trans (Module.finrank_fin_fun K).le
    | succ k ih =>
      rcases ih with h | h
      · left
        exact eq_bot_iff.mpr ((hanti (by omega)).trans h.le)
      · by_cases he : imageFrom X Y (k + 1) = imageFrom X Y k
        · left
          rw [he]
          exact hstable k he
        · right
          have hlt := Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne (hanti (by omega)) he)
          omega
  have hn : imageFrom X Y n = ⊥ := by
    rcases hdim n with h | h
    · exact h
    · exact Submodule.finrank_eq_zero.mp (by omega)
  have hr := (range_le_imageFrom X Y (i, j) hij).trans hn.le
  ext a b
  have h1 := hr (LinearMap.mem_range_self (X ^ i * Y ^ j).mulVecLin (Pi.single b 1))
  rw [Submodule.mem_bot] at h1
  have h2 := congrFun h1 a
  rw [Matrix.mulVecLin_apply, Matrix.mulVec_single_one] at h2
  exact h2

/-- For commuting nilpotent `n × n` matrices over a field in which `(n - 1)!` is nonzero
(characteristic `0` or a prime `p ≥ n`), the exponential `exp_n` of the sum is the product of the
exponentials. -/
theorem expTrunc_add_of_isNilpotent {K : Type*} [Field K] {X Y : Matrix (Fin n) (Fin n) K}
    (hc : Commute X Y) (hX : IsNilpotent X) (hY : IsNilpotent Y)
    (hu : ((n - 1)! : K) ≠ 0) : expTrunc K n (X + Y) = expTrunc K n X * expTrunc K n Y :=
  expTrunc_add_of_commute_of_mul_eq_zero hc
    (fun _ _ hij => pow_mul_pow_eq_zero_of_commute hc hX hY hij) hu.isUnit

/-- The exponential of a conjugate matrix is the conjugate of the exponential. -/
theorem expTrunc_conj_matrix {S : Type*} [CommRing S] [Algebra R S] (N : ℕ)
    (g : GL (Fin n) S) (X : Matrix (Fin n) (Fin n) S) :
    expTrunc R N (g.val * X * g⁻¹.val) = g.val * expTrunc R N X * g⁻¹.val :=
  expTrunc_conj g N X

end Matrix

end OpenTanuki.AlgebraicGroups
