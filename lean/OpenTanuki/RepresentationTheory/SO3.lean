import OpenTanuki.RepresentationTheory.SU2
import OpenTanuki.RepresentationTheory.CompactLie
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! The representations of SO(3) on harmonic polynomials.

`SO3Rep K l` is the space of harmonic homogeneous polynomials of degree `l` in `x, y, z` over a
field `K`. The special orthogonal group acts by `(g·p)(x) = p(g⁻¹x)`, and the Lie algebra so(3)
acts by the vector fields of skew-symmetric matrices. The fixed rational basis consists of the
real solid harmonics `Y(l, m) = Π(l, |m|)(z, x² + y²) · Re (x + iy)^|m|` for `m ≥ 0` and with
`Im` for `m < 0`, in the order `m = -l, …, l`, normalized so that the coefficient of
`z^(l-|m|)` in `Π(l, |m|)` is one. Over a field of characteristic zero, a subspace of harmonic
polynomials invariant under the special orthogonal group is an so(3) submodule, through the
Cayley transforms of `tX` for skew-symmetric `X`. -/

namespace OpenTanuki.RepresentationTheory

open MvPolynomial Module LieAlgebra.Orthogonal LieAlgebra.SpecialLinear
open scoped Matrix TensorProduct DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

section ChainRule

variable {K σ τ : Type*} [CommRing K] [Fintype τ]

/-- The chain rule for substitution into a polynomial. -/
theorem pderiv_aeval (f : τ → MvPolynomial σ K) (i : σ) (p : MvPolynomial τ K) :
    pderiv i (aeval f p) = ∑ j, aeval f (pderiv j p) * pderiv i (f j) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, add_mul, Finset.sum_add_distrib]
  | mul_X p k hp =>
    have h2 : ∑ j, aeval f (pderiv j (X k : MvPolynomial τ K)) * pderiv i (f j) =
        pderiv i (f k) := by
      rw [Finset.sum_eq_single k]
      · rw [pderiv_X_self, map_one, one_mul]
      · intro j _ hj
        rw [pderiv_X_of_ne (Ne.symm hj), map_zero, zero_mul]
      · simp
    rw [map_mul, aeval_X, pderiv_mul, hp]
    simp only [pderiv_mul, map_add, map_mul, aeval_X, add_mul, Finset.sum_add_distrib]
    rw [← h2, Finset.sum_mul, Finset.mul_sum]
    refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun j _ => ?_)
      (Finset.sum_congr rfl fun j _ => ?_)
    · exact mul_right_comm _ _ _
    · exact (mul_assoc _ _ _).symm

end ChainRule

section Laplacian

variable {K : Type*} [CommRing K]

/-- The Laplacian `∂ₓ² + ∂ᵧ² + ∂_z²` on polynomials in three variables. -/
noncomputable def laplacian : MvPolynomial (Fin 3) K →ₗ[K] MvPolynomial (Fin 3) K :=
  ∑ i, (pderiv i).toLinearMap ∘ₗ (pderiv i).toLinearMap

theorem laplacian_apply (p : MvPolynomial (Fin 3) K) :
    laplacian p = ∑ i, pderiv i (pderiv i p) := by
  simp [laplacian]

/-- The Laplacian of a product. -/
theorem laplacian_mul (p q : MvPolynomial (Fin 3) K) :
    laplacian (p * q) = laplacian p * q + 2 * ∑ i, pderiv i p * pderiv i q + p * laplacian q := by
  simp only [laplacian_apply, pderiv_mul, map_add, Finset.mul_sum, Finset.sum_mul,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The Laplacian commutes with the vector field of a skew-symmetric matrix. -/
theorem laplacian_vectorField {K : Type*} [Field K] [CharZero K]
    {A : Matrix (Fin 3) (Fin 3) K} (hA : Aᵀ = -A) (p : MvPolynomial (Fin 3) K) :
    laplacian (vectorField A p) = vectorField A (laplacian p) := by
  have hc (k i : Fin 3) : A i k = -A k i := by
    have := congrFun (congrFun hA k) i
    simpa using this
  set S := ∑ k, ∑ i, A k i • pderiv i (pderiv k p) with hSdef
  have hS : S = 0 := by
    have hneg : S = -S := by
      rw [hSdef]
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hc, neg_smul, pderiv_comm]
    have h2 : (2 : K) • S = 0 := by
      rw [two_smul]
      nth_rewrite 2 [hneg]
      exact add_neg_cancel S
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hS' : ∑ k, ∑ i, A k i • pderiv k (pderiv i p) = S := by
    rw [hSdef]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [pderiv_comm]
  simp only [laplacian_apply, pderiv_vectorField, map_add, map_sum, Derivation.map_smul]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← hSdef, hS', hS, add_zero, add_zero]

/-- The Laplacian commutes with the substitution by an orthogonal matrix. -/
theorem laplacian_linearSubst {g : Matrix (Fin 3) (Fin 3) K} (hg : gᵀ * g = 1)
    (p : MvPolynomial (Fin 3) K) :
    laplacian (linearSubst g p) = linearSubst g (laplacian p) := by
  have hk (k : Fin 3) : pderiv k (pderiv k (linearSubst g p)) =
      ∑ i, ∑ j, (g k i * g k j) • linearSubst g (pderiv j (pderiv i p)) := by
    simp only [pderiv_linearSubst, ← smul_eq_C_mul, map_sum, Derivation.map_smul,
      Finset.smul_sum, smul_smul]
  have h (i j : Fin 3) : ∑ k, g k i * g k j = (1 : Matrix (Fin 3) (Fin 3) K) i j := by
    rw [← hg, Matrix.mul_apply]
    rfl
  rw [laplacian_apply, laplacian_apply, map_sum]
  simp only [hk]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

end Laplacian

section Harmonic

variable (K : Type*) [Field K] (l : ℕ)

/-- The harmonic homogeneous polynomials of degree `l` in three variables. -/
noncomputable def harmonicSubmodule : Submodule K (MvPolynomial (Fin 3) K) :=
  homogeneousSubmodule (Fin 3) K l ⊓ LinearMap.ker laplacian

/-- Harmonic homogeneous polynomials of degree `l` in `x = X 0`, `y = X 1`, `z = X 2`, the
space of the spin `l` representation of SO(3). -/
abbrev SO3Rep := ↥(harmonicSubmodule K l)

variable {K l}

theorem mem_harmonicSubmodule {p : MvPolynomial (Fin 3) K} :
    p ∈ harmonicSubmodule K l ↔ p.IsHomogeneous l ∧ laplacian p = 0 := Iff.rfl

theorem linearSubst_mem_harmonicSubmodule {g : Matrix (Fin 3) (Fin 3) K} (hg : gᵀ * g = 1)
    {p : MvPolynomial (Fin 3) K} (hp : p ∈ harmonicSubmodule K l) :
    linearSubst g p ∈ harmonicSubmodule K l :=
  ⟨isHomogeneous_linearSubst hp.1 g, by
    change laplacian (linearSubst g p) = 0
    rw [laplacian_linearSubst hg, (show laplacian p = 0 from hp.2), map_zero]⟩

variable (K l)

theorem transpose_mul_self_of_mem {g : Matrix (Fin 3) (Fin 3) K}
    (hg : g ∈ Matrix.specialOrthogonalGroup (Fin 3) K) : gᵀ * g = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) K).mp (Matrix.mem_specialOrthogonalGroup_iff.mp hg).1

/-- The special orthogonal group acts on harmonic polynomials by `(g·p)(x) = p(gᵀx) = p(g⁻¹x)`. -/
noncomputable def representation :
    Representation K (Matrix.specialOrthogonalGroup (Fin 3) K) (SO3Rep K l) where
  toFun g := (linearSubst g.val).toLinearMap.restrict fun _ hp =>
    linearSubst_mem_harmonicSubmodule (transpose_mul_self_of_mem K g.property) hp
  map_one' := LinearMap.ext fun p => Subtype.ext <| by
    change linearSubst 1 (p : MvPolynomial (Fin 3) K) = p
    rw [linearSubst_one, AlgHom.id_apply]
  map_mul' g h := LinearMap.ext fun p => Subtype.ext <| by
    change linearSubst (g.val * h.val) (p : MvPolynomial (Fin 3) K) =
      linearSubst g.val (linearSubst h.val p)
    rw [linearSubst_mul, AlgHom.comp_apply]

variable {K l} in
@[simp] theorem representation_apply_coe (g : Matrix.specialOrthogonalGroup (Fin 3) K)
    (p : SO3Rep K l) :
    (representation K l g p : MvPolynomial (Fin 3) K) = linearSubst g.val p := rfl

variable [CharZero K]

variable {K l} in
theorem vectorField_mem_harmonicSubmodule {A : Matrix (Fin 3) (Fin 3) K} (hA : Aᵀ = -A)
    {p : MvPolynomial (Fin 3) K} (hp : p ∈ harmonicSubmodule K l) :
    vectorField A p ∈ harmonicSubmodule K l :=
  ⟨isHomogeneous_vectorField hp.1 A, by
    change laplacian (vectorField A p) = 0
    rw [laplacian_vectorField hA, (show laplacian p = 0 from hp.2), map_zero]⟩

/-- The Lie algebra so(3) of skew-symmetric matrices acting on harmonic polynomials by vector
fields. -/
noncomputable def harmonicLieHom : so (Fin 3) K →ₗ⁅K⁆ Module.End K (SO3Rep K l) where
  toFun A := (vectorField A.val).toLinearMap.restrict fun _ hp =>
    vectorField_mem_harmonicSubmodule ((mem_so _ _ A.val).mp A.property) hp
  map_add' A B := LinearMap.ext fun p => Subtype.ext <| by
    change vectorField (A.val + B.val) (p : MvPolynomial (Fin 3) K) =
      vectorField A.val p + vectorField B.val p
    rw [vectorField_add, Derivation.add_apply]
  map_smul' c A := LinearMap.ext fun p => Subtype.ext <| by
    change vectorField (c • A.val) (p : MvPolynomial (Fin 3) K) = c • vectorField A.val p
    rw [vectorField_smul, Derivation.smul_apply]
  map_lie' {A B} := LinearMap.ext fun p => Subtype.ext <| by
    change vectorField ⁅A.val, B.val⁆ (p : MvPolynomial (Fin 3) K) =
      vectorField A.val (vectorField B.val p) - vectorField B.val (vectorField A.val p)
    rw [← vectorField_lie, Derivation.commutator_apply]

noncomputable instance : LieRingModule (so (Fin 3) K) (SO3Rep K l) :=
  LieRingModule.compLieHom _ (harmonicLieHom K l)

noncomputable instance : LieModule K (so (Fin 3) K) (SO3Rep K l) :=
  LieModule.compLieHom _ (harmonicLieHom K l)

variable {K l} in
theorem coe_lie (A : so (Fin 3) K) (p : SO3Rep K l) :
    ((⁅A, p⁆ : SO3Rep K l) : MvPolynomial (Fin 3) K) = vectorField A.val p := rfl

end Harmonic

section Sectoral

variable {K : Type*} [CommRing K]

/-- The real and imaginary parts of `(x + iy)^m`, computed together. -/
noncomputable def sectoral : ℕ → MvPolynomial (Fin 3) K × MvPolynomial (Fin 3) K
  | 0 => (1, 0)
  | m + 1 => (X 0 * (sectoral m).1 - X 1 * (sectoral m).2, X 0 * (sectoral m).2 + X 1 * (sectoral m).1)

/-- The real part `Re (x + iy)^m`. -/
noncomputable def cosPoly (m : ℕ) : MvPolynomial (Fin 3) K := (sectoral m).1

/-- The imaginary part `Im (x + iy)^m`. -/
noncomputable def sinPoly (m : ℕ) : MvPolynomial (Fin 3) K := (sectoral m).2

@[simp] theorem cosPoly_zero : cosPoly 0 = (1 : MvPolynomial (Fin 3) K) := rfl

@[simp] theorem sinPoly_zero : sinPoly 0 = (0 : MvPolynomial (Fin 3) K) := rfl

theorem cosPoly_succ (m : ℕ) :
    cosPoly (m + 1) = X 0 * cosPoly m - X 1 * (sinPoly m : MvPolynomial (Fin 3) K) := rfl

theorem sinPoly_succ (m : ℕ) :
    sinPoly (m + 1) = X 0 * sinPoly m + X 1 * (cosPoly m : MvPolynomial (Fin 3) K) := rfl

theorem pderiv_two_sectoral (m : ℕ) :
    pderiv 2 (cosPoly m : MvPolynomial (Fin 3) K) = 0 ∧ pderiv 2 (sinPoly m : MvPolynomial (Fin 3) K) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [cosPoly_succ, sinPoly_succ]
    simp [ih.1, ih.2]

/-- The derivatives of the real and imaginary parts of `(x + iy)^(m+1)`. -/
theorem pderiv_sectoral (m : ℕ) :
    pderiv 0 (cosPoly (m + 1) : MvPolynomial (Fin 3) K) = (m + 1) • cosPoly m ∧
    pderiv 1 (cosPoly (m + 1) : MvPolynomial (Fin 3) K) = -((m + 1) • sinPoly m) ∧
    pderiv 0 (sinPoly (m + 1) : MvPolynomial (Fin 3) K) = (m + 1) • sinPoly m ∧
    pderiv 1 (sinPoly (m + 1) : MvPolynomial (Fin 3) K) = (m + 1) • cosPoly m := by
  induction m with
  | zero => simp [cosPoly_succ, sinPoly_succ]
  | succ m ih =>
    obtain ⟨h1, h2, h3, h4⟩ := ih
    rw [cosPoly_succ (m + 1), sinPoly_succ (m + 1)]
    simp only [pderiv_mul, map_sub, map_add, h1, h2, h3, h4, pderiv_X_self,
      pderiv_X_of_ne (show (1 : Fin 3) ≠ 0 by decide), pderiv_X_of_ne (show (0 : Fin 3) ≠ 1 by decide),
      nsmul_eq_mul, one_mul, zero_mul, zero_add]
    push_cast
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (-(↑m : MvPolynomial (Fin 3) K) - 1) * cosPoly_succ (K := K) m
    · linear_combination ((↑m : MvPolynomial (Fin 3) K) + 1) * sinPoly_succ (K := K) m
    · linear_combination (-(↑m : MvPolynomial (Fin 3) K) - 1) * sinPoly_succ (K := K) m
    · linear_combination (-(↑m : MvPolynomial (Fin 3) K) - 1) * cosPoly_succ (K := K) m

/-- The real and imaginary parts of `(x + iy)^m` satisfy the Cauchy–Riemann equations. -/
theorem cauchyRiemann (m : ℕ) :
    pderiv 0 (cosPoly m : MvPolynomial (Fin 3) K) = pderiv 1 (sinPoly m) ∧
    pderiv 1 (cosPoly m : MvPolynomial (Fin 3) K) = -pderiv 0 (sinPoly m) := by
  rcases m with _ | m
  · simp
  · obtain ⟨h1, h2, h3, h4⟩ := pderiv_sectoral (K := K) m
    rw [h1, h2, h3, h4]
    exact ⟨rfl, rfl⟩

theorem laplacian_cosPoly (m : ℕ) : laplacian (cosPoly m : MvPolynomial (Fin 3) K) = 0 := by
  rw [laplacian_apply, Fin.sum_univ_three, (pderiv_two_sectoral m).1, map_zero, add_zero]
  rcases m with _ | m
  · simp
  · obtain ⟨h1, h2, -, -⟩ := pderiv_sectoral (K := K) m
    rw [h1, h2, map_neg, map_nsmul, map_nsmul, (cauchyRiemann m).1, add_neg_cancel]

theorem laplacian_sinPoly (m : ℕ) : laplacian (sinPoly m : MvPolynomial (Fin 3) K) = 0 := by
  rw [laplacian_apply, Fin.sum_univ_three, (pderiv_two_sectoral m).2, map_zero, add_zero]
  rcases m with _ | m
  · simp
  · obtain ⟨-, -, h3, h4⟩ := pderiv_sectoral (K := K) m
    rw [h3, h4, map_nsmul, map_nsmul, (cauchyRiemann m).2, smul_neg, add_neg_cancel]

/-- Euler's identity for the real and imaginary parts of `(x + iy)^m`. -/
theorem euler_sectoral (m : ℕ) :
    X 0 * pderiv 0 (cosPoly m : MvPolynomial (Fin 3) K) + X 1 * pderiv 1 (cosPoly m) =
      m • cosPoly m ∧
    X 0 * pderiv 0 (sinPoly m : MvPolynomial (Fin 3) K) + X 1 * pderiv 1 (sinPoly m) =
      m • sinPoly m := by
  rcases m with _ | m
  · simp
  · obtain ⟨h1, h2, h3, h4⟩ := pderiv_sectoral (K := K) m
    rw [h1, h2, h3, h4, cosPoly_succ, sinPoly_succ]
    simp only [nsmul_eq_mul]
    constructor <;> push_cast <;> ring

theorem isHomogeneous_sectoral (m : ℕ) :
    (cosPoly m : MvPolynomial (Fin 3) K).IsHomogeneous m ∧
      (sinPoly m : MvPolynomial (Fin 3) K).IsHomogeneous m := by
  induction m with
  | zero => exact ⟨isHomogeneous_one _ _, isHomogeneous_zero _ _ _⟩
  | succ m ih =>
    rw [cosPoly_succ, sinPoly_succ]
    have hx (i : Fin 3) : (X i : MvPolynomial (Fin 3) K).IsHomogeneous 1 := isHomogeneous_X K i
    refine ⟨?_, ?_⟩
    · have := ((hx 0).mul ih.1).sub ((hx 1).mul ih.2)
      rwa [add_comm 1 m] at this
    · have := ((hx 0).mul ih.2).add ((hx 1).mul ih.1)
      rwa [add_comm 1 m] at this

/-- Two times `y` times the real part of `(x + iy)^(m+1)`. -/
theorem two_mul_X_one_mul_cosPoly (m : ℕ) :
    2 * X 1 * (cosPoly (m + 1) : MvPolynomial (Fin 3) K) =
      sinPoly (m + 2) - (X 0 ^ 2 + X 1 ^ 2) * sinPoly m := by
  rw [sinPoly_succ (m + 1), sinPoly_succ m, cosPoly_succ m]
  ring

/-- Two times `y` times the imaginary part of `(x + iy)^(m+1)`. -/
theorem two_mul_X_one_mul_sinPoly (m : ℕ) :
    2 * X 1 * (sinPoly (m + 1) : MvPolynomial (Fin 3) K) =
      (X 0 ^ 2 + X 1 ^ 2) * cosPoly m - cosPoly (m + 2) := by
  rw [cosPoly_succ (m + 1), sinPoly_succ m, cosPoly_succ m]
  ring

end Sectoral

section ZonalCoeff

variable {K : Type*} [Field K] [CharZero K]

/-- The coefficient of `S^k Z^(n-2k)` in the zonal factor of order `m`, namely
`(-1)^k n!/(n-2k)! m! / (4^k k! (k+m)!)`. -/
noncomputable def zonalCoeff (n m k : ℕ) : K :=
  (-1) ^ k * (n.descFactorial (2 * k) : K) * (m.factorial : K) /
    (4 ^ k * (k.factorial : K) * ((k + m).factorial : K))

theorem zonalCoeff_zero (n m : ℕ) : zonalCoeff (K := K) n m 0 = 1 := by
  have h : ((m.factorial : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  simp [zonalCoeff, h]

theorem zonalCoeff_eq_zero {n m k : ℕ} (h : n < 2 * k) : zonalCoeff (K := K) n m k = 0 := by
  simp [zonalCoeff, Nat.descFactorial_eq_zero_iff_lt.mpr h]

private theorem descFactorial_two_succ (n k : ℕ) :
    n.descFactorial (2 * (k + 1)) = (n - 2 * k) * (n - (2 * k + 1)) * n.descFactorial (2 * k) := by
  rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.descFactorial_succ, Nat.descFactorial_succ]
  ring

private theorem factorial_ne (k : ℕ) : ((k.factorial : ℕ) : K) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)

/-- The recursion making the solid harmonics harmonic. -/
theorem zonalCoeff_harmonic (a b m : ℕ) :
    4 * ((a : K) + 1) * ((a : K) + m + 1) * zonalCoeff (b + 2 * a + 2) m (a + 1) +
      ((b : K) + 2) * ((b : K) + 1) * zonalCoeff (b + 2 * a + 2) m a = 0 := by
  unfold zonalCoeff
  rw [descFactorial_two_succ, show b + 2 * a + 2 - 2 * a = b + 2 by omega,
    show b + 2 * a + 2 - (2 * a + 1) = b + 1 by omega, show a + 1 + m = a + m + 1 by ring,
    Nat.factorial_succ (a + m), Nat.factorial_succ a]
  have h1 := factorial_ne (K := K) a
  have h2 := factorial_ne (K := K) (a + m)
  have n1 : (a : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  have n2 : (a : K) + m + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a + m)
  have n3 : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have n4 : (a : K) + m + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a + m + 1)
  have n5 : (m : K) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
  push_cast
  field_simp
  ring

/-- The ladder identity relating the zonal factors of orders `m` and `m + 1`. -/
theorem zonalCoeff_ladder (a b m : ℕ) :
    ((a : K) + 1) * zonalCoeff (b + 2 * a + 1) m (a + 1) -
      ((b : K) + 1) / 2 * zonalCoeff (b + 2 * a + 1) m a =
      -(((b + 2 * a + 1 : ℕ) : K) * ((b + 2 * a + 1 : ℕ) + 2 * m + 1) / (4 * ((m : K) + 1))) *
        zonalCoeff (b + 2 * a) (m + 1) a := by
  have hd : ((b + 2 * a + 1 : ℕ) : K) * ((b + 2 * a).descFactorial (2 * a) : K) =
      ((b : K) + 1) * ((b + 2 * a + 1).descFactorial (2 * a) : K) := by
    have h := Nat.succ_descFactorial_succ (b + 2 * a) (2 * a)
    rw [Nat.descFactorial_succ, show b + 2 * a + 1 - 2 * a = b + 1 by omega] at h
    exact_mod_cast h.symm.trans (by ring)
  have hR : -(((b + 2 * a + 1 : ℕ) : K) * ((b + 2 * a + 1 : ℕ) + 2 * m + 1) /
      (4 * ((m : K) + 1))) * zonalCoeff (b + 2 * a) (m + 1) a =
      -((((b + 2 * a + 1 : ℕ) : K) + 2 * m + 1) / (4 * ((m : K) + 1))) *
        ((-1) ^ a * (((b : K) + 1) * ((b + 2 * a + 1).descFactorial (2 * a) : K)) *
          ((m + 1).factorial : K) / (4 ^ a * (a.factorial : K) * ((a + (m + 1)).factorial : K))) := by
    unfold zonalCoeff
    rw [← hd]
    ring
  rw [hR]
  unfold zonalCoeff
  rw [descFactorial_two_succ, show b + 2 * a + 1 - 2 * a = b + 1 by omega,
    show b + 2 * a + 1 - (2 * a + 1) = b by omega, show a + 1 + m = a + m + 1 by ring,
    show a + (m + 1) = a + m + 1 by ring, Nat.factorial_succ (a + m), Nat.factorial_succ a,
    Nat.factorial_succ m]
  have h1 := factorial_ne (K := K) a
  have h2 := factorial_ne (K := K) (a + m)
  have h3 := factorial_ne (K := K) m
  have n1 : (a : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  have n2 : (a : K) + m + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a + m)
  have n3 : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  push_cast
  field_simp
  ring

/-- The second ladder identity, relating the zonal factors of orders `m`, `m + 1`, `m + 2`. -/
theorem zonalCoeff_ladder_two (a b m : ℕ) :
    -(((b + 2 * a + 1 : ℕ) : K) * ((b + 2 * a + 1 : ℕ) + 2 * (m + 1) + 1) /
        (4 * ((m : K) + 1 + 1))) * zonalCoeff (b + 2 * a) (m + 2) a +
      ((m : K) + 1) * zonalCoeff (b + 2 * a + 1) (m + 1) (a + 1) =
      ((m : K) + 1) * zonalCoeff (b + 2 * a + 2) m (a + 1) := by
  unfold zonalCoeff
  have hd1 : ((b + 2 * a + 1).descFactorial (2 * (a + 1)) : K) =
      ((b + 2 * a + 1 : ℕ) : K) * (b : K) * ((b + 2 * a).descFactorial (2 * a) : K) := by
    rw [descFactorial_two_succ, show b + 2 * a + 1 - 2 * a = b + 1 by omega,
      show b + 2 * a + 1 - (2 * a + 1) = b by omega]
    have h := Nat.succ_descFactorial_succ (b + 2 * a) (2 * a)
    rw [Nat.descFactorial_succ, show b + 2 * a + 1 - 2 * a = b + 1 by omega] at h
    have h' : ((b + 1) * (b + 2 * a + 1).descFactorial (2 * a) : ℕ) =
        (b + 2 * a + 1) * (b + 2 * a).descFactorial (2 * a) := by rw [h]
    rw [mul_comm (b + 1) b, mul_assoc, h']
    push_cast
    ring
  have hd2 : ((b + 2 * a + 2).descFactorial (2 * (a + 1)) : K) =
      ((b + 2 * a + 2 : ℕ) : K) * ((b + 2 * a + 1 : ℕ) : K) *
        ((b + 2 * a).descFactorial (2 * a) : K) := by
    rw [show 2 * (a + 1) = 2 * a + 1 + 1 by ring, Nat.succ_descFactorial_succ,
      Nat.succ_descFactorial_succ]
    push_cast
    ring
  rw [hd1, hd2, show a + 1 + m = a + m + 1 by ring, show a + (m + 2) = a + m + 1 + 1 by ring,
    show a + 1 + (m + 1) = a + m + 1 + 1 by ring, Nat.factorial_succ (a + m + 1),
    Nat.factorial_succ (a + m), Nat.factorial_succ a, show m + 2 = m + 1 + 1 by ring,
    Nat.factorial_succ (m + 1), Nat.factorial_succ m]
  have h1 := factorial_ne (K := K) a
  have h2 := factorial_ne (K := K) (a + m)
  have h3 := factorial_ne (K := K) m
  have n1 : (a : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  have n2 : (a : K) + m + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a + m)
  have n3 : (m : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero m
  have n4 : (a : K) + m + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (a + m + 1)
  have n5 : (m : K) + 1 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m + 1)
  push_cast
  field_simp
  ring

end ZonalCoeff

section ZonalPoly

variable {K : Type*} [Field K]

/-- The exponent of `S^a Z^b` in polynomials in `S = X 0` and `Z = X 1`. -/
noncomputable def ex2 (a b : ℕ) : Fin 2 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b

@[simp] theorem ex2_zero (a b : ℕ) : ex2 a b 0 = a := by simp [ex2]

@[simp] theorem ex2_one (a b : ℕ) : ex2 a b 1 = b := by simp [ex2]

theorem eq_ex2 (e : Fin 2 →₀ ℕ) : e = ex2 (e 0) (e 1) := by
  ext i
  fin_cases i <;> simp

theorem ex2_injective {a b c d : ℕ} : ex2 a b = ex2 c d ↔ a = c ∧ b = d := by
  constructor
  · intro h
    exact ⟨by simpa using congrArg (fun e : Fin 2 →₀ ℕ => e 0) h,
      by simpa using congrArg (fun e : Fin 2 →₀ ℕ => e 1) h⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem coeff_pderiv_zero_ex2 (P : MvPolynomial (Fin 2) K) (a b : ℕ) :
    (pderiv 0 P).coeff (ex2 a b) = P.coeff (ex2 (a + 1) b) * ((a : K) + 1) := by
  rw [coeff_pderiv, ex2_zero]
  congr 2
  ext i
  fin_cases i <;> simp [ex2]

theorem coeff_pderiv_one_ex2 (P : MvPolynomial (Fin 2) K) (a b : ℕ) :
    (pderiv 1 P).coeff (ex2 a b) = P.coeff (ex2 a (b + 1)) * ((b : K) + 1) := by
  rw [coeff_pderiv, ex2_one]
  congr 2
  ext i
  fin_cases i <;> simp [ex2]

theorem coeff_X_zero_mul_ex2 (Q : MvPolynomial (Fin 2) K) (a b : ℕ) :
    (X 0 * Q).coeff (ex2 a b) = if a = 0 then 0 else Q.coeff (ex2 (a - 1) b) := by
  rcases a with _ | a
  · rw [coeff_X_mul']
    simp
  · rw [show ex2 (a + 1) b = Finsupp.single 0 1 + ex2 a b by ext i; fin_cases i <;> simp [ex2]; ring,
      coeff_X_mul]
    simp

theorem coeff_X_one_mul_ex2 (Q : MvPolynomial (Fin 2) K) (a b : ℕ) :
    (X 1 * Q).coeff (ex2 a b) = if b = 0 then 0 else Q.coeff (ex2 a (b - 1)) := by
  rcases b with _ | b
  · rw [coeff_X_mul']
    simp
  · rw [show ex2 a (b + 1) = Finsupp.single 1 1 + ex2 a b by ext i; fin_cases i <;> simp [ex2]; ring,
      coeff_X_mul]
    simp

variable [CharZero K]

/-- The zonal factor `∑ₖ zonalCoeff n m k S^k Z^(n-2k)` of order `m` and degree `n`. -/
noncomputable def zonalPoly (n m : ℕ) : MvPolynomial (Fin 2) K :=
  ∑ k ∈ Finset.range (n / 2 + 1), monomial (ex2 k (n - 2 * k)) (zonalCoeff n m k)

omit [CharZero K] in
theorem coeff_zonalPoly (n m a b : ℕ) :
    (zonalPoly (K := K) n m).coeff (ex2 a b) = if b + 2 * a = n then zonalCoeff n m a else 0 := by
  rw [zonalPoly, coeff_sum]
  simp only [coeff_monomial, ex2_injective]
  by_cases h : b + 2 * a = n
  · rw [Finset.sum_eq_single a]
    · simp [h, show n - 2 * a = b by omega]
    · intro k _ hk
      simp [hk]
    · intro ha
      simp at ha
      omega
  · rw [Finset.sum_eq_zero]
    · simp [h]
    · intro k hk
      simp only [Finset.mem_range] at hk
      simp only [ite_eq_right_iff, and_imp]
      intro hka hkb
      omega

theorem zonalPoly_zero (m : ℕ) : zonalPoly (K := K) 0 m = 1 := by
  simp [zonalPoly, zonalCoeff_zero, ex2]

theorem zonalPoly_one (m : ℕ) : zonalPoly (K := K) 1 m = X 1 := by
  simp [zonalPoly, zonalCoeff_zero, ex2, X]

/-- The zonal factor satisfies the equation making the solid harmonics harmonic. -/
theorem zonalPoly_harmonic (n m : ℕ) :
    (4 : K) • (X 0 * pderiv 0 (pderiv 0 (zonalPoly (K := K) n m))) +
      (4 * ((m : K) + 1)) • pderiv 0 (zonalPoly (K := K) n m) +
      pderiv 1 (pderiv 1 (zonalPoly (K := K) n m)) = 0 := by
  refine MvPolynomial.ext _ _ fun e => ?_
  rw [eq_ex2 e]
  generalize e 0 = a
  generalize e 1 = b
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_smul,
    coeff_X_zero_mul_ex2, coeff_pderiv_zero_ex2, coeff_pderiv_one_ex2, coeff_zonalPoly,
    AddMonoidAlgebra.coeff_zero, Finsupp.coe_zero, Pi.zero_apply, smul_eq_mul]
  rcases a with _ | a
  · simp only [ite_true, mul_zero, zero_add]
    split_ifs with h1 h2 <;> try (exfalso; omega)
    · obtain rfl : n = b + 2 * 0 + 2 := by omega
      have := zonalCoeff_harmonic (K := K) 0 b m
      push_cast at this ⊢
      linear_combination this
    · simp
  · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    split_ifs with h1 h2 h3 <;> try (exfalso; omega)
    · obtain rfl : n = b + 2 * (a + 1) + 2 := by omega
      have := zonalCoeff_harmonic (K := K) (a + 1) b m
      push_cast at this ⊢
      linear_combination this
    · simp

/-- The constant `(n + 1)(n + 2m + 2) / (4(m + 1))` of the ladder identity. -/
noncomputable def ladderConst (n m : ℕ) : K :=
  ((n + 1 : ℕ) : K) * (((n + 1 : ℕ) : K) + 2 * m + 1) / (4 * ((m : K) + 1))

/-- The first ladder identity for zonal factors. -/
theorem zonalPoly_ladder (n m : ℕ) :
    2 * (X 1 * pderiv 0 (zonalPoly (K := K) (n + 1) m)) - pderiv 1 (zonalPoly (K := K) (n + 1) m) =
      C (-2 * ladderConst (K := K) n m) * zonalPoly (K := K) n (m + 1) := by
  refine MvPolynomial.ext _ _ fun e => ?_
  rw [eq_ex2 e]
  generalize e 0 = a
  generalize e 1 = b
  rw [← map_ofNat C 2]
  simp only [coeff_sub, coeff_C_mul, coeff_X_one_mul_ex2, coeff_pderiv_zero_ex2,
    coeff_pderiv_one_ex2, coeff_zonalPoly]
  rcases b with _ | b
  · simp only [ite_true, mul_zero, zero_sub]
    split_ifs with h1 h2 <;> try (exfalso; omega)
    · obtain rfl : n = 0 + 2 * a := by omega
      have h := zonalCoeff_ladder (K := K) a 0 m
      rw [zonalCoeff_eq_zero (show 0 + 2 * a + 1 < 2 * (a + 1) by omega)] at h
      simp only [ladderConst]
      push_cast at h ⊢
      linear_combination 2 * h
    · simp
  · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    split_ifs with h1 h2 h3 <;> try (exfalso; omega)
    · obtain rfl : n = b + 1 + 2 * a := by omega
      have h := zonalCoeff_ladder (K := K) a (b + 1) m
      simp only [ladderConst]
      push_cast at h ⊢
      linear_combination 2 * h
    · simp

/-- The second ladder identity for zonal factors. -/
theorem zonalPoly_ladder_two (n m : ℕ) :
    X 0 * (2 * (X 1 * pderiv 0 (zonalPoly (K := K) n (m + 1))) -
        pderiv 1 (zonalPoly (K := K) n (m + 1))) +
      C (2 * ((m : K) + 1)) * (X 1 * zonalPoly (K := K) n (m + 1)) =
      C (2 * ((m : K) + 1)) * zonalPoly (K := K) (n + 1) m := by
  rcases n with _ | n
  · simp [zonalPoly_zero, zonalPoly_one]
  rw [zonalPoly_ladder]
  refine MvPolynomial.ext _ _ fun e => ?_
  rw [eq_ex2 e]
  generalize e 0 = a
  generalize e 1 = b
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply, coeff_C_mul,
    coeff_X_zero_mul_ex2, coeff_X_one_mul_ex2, coeff_zonalPoly]
  rcases a with _ | a
  · simp only [ite_true, zero_add]
    split_ifs <;> first | (exfalso; omega) | rfl | rw [zonalCoeff_zero, zonalCoeff_zero]
  · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
    rcases b with _ | b
    · simp only [ite_true, mul_zero, add_zero]
      split_ifs with h1 h2 <;> try (exfalso; omega)
      · obtain rfl : n = 0 + 2 * a := by omega
        have h := zonalCoeff_ladder_two (K := K) a 0 m
        rw [zonalCoeff_eq_zero (show 0 + 2 * a + 1 < 2 * (a + 1) by omega)] at h
        simp only [ladderConst]
        push_cast at h ⊢
        linear_combination 2 * h
      · simp
    · simp only [Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel]
      split_ifs with h1 h2 h3 <;> try (exfalso; omega)
      · obtain rfl : n = b + 1 + 2 * a := by omega
        have h := zonalCoeff_ladder_two (K := K) a (b + 1) m
        simp only [ladderConst]
        push_cast at h ⊢
        linear_combination 2 * h
      · simp

end ZonalPoly

section Generators

variable (K : Type*) [CommRing K]

/-- The generator of rotations about the `x`-axis. -/
def rotX : Matrix (Fin 3) (Fin 3) K := !![0, 0, 0; 0, 0, -1; 0, 1, 0]

/-- The generator of rotations about the `y`-axis. -/
def rotY : Matrix (Fin 3) (Fin 3) K := !![0, 0, 1; 0, 0, 0; -1, 0, 0]

/-- The generator of rotations about the `z`-axis. -/
def rotZ : Matrix (Fin 3) (Fin 3) K := !![0, -1, 0; 1, 0, 0; 0, 0, 0]

variable {K}

theorem vectorField_rotX (p : MvPolynomial (Fin 3) K) :
    vectorField (rotX K) p = X 2 * pderiv 1 p - X 1 * pderiv 2 p := by
  rw [vectorField_apply]
  simp [Fin.sum_univ_three, rotX, sub_eq_add_neg]

theorem vectorField_rotY (p : MvPolynomial (Fin 3) K) :
    vectorField (rotY K) p = X 0 * pderiv 2 p - X 2 * pderiv 0 p := by
  rw [vectorField_apply]
  simp [Fin.sum_univ_three, rotY, sub_eq_add_neg, add_comm]

theorem vectorField_rotZ (p : MvPolynomial (Fin 3) K) :
    vectorField (rotZ K) p = X 1 * pderiv 0 p - X 0 * pderiv 1 p := by
  rw [vectorField_apply]
  simp [Fin.sum_univ_three, rotZ, sub_eq_add_neg]

theorem vectorField_rotZ_cosPoly (m : ℕ) :
    vectorField (rotZ K) (cosPoly m) = m • (sinPoly m : MvPolynomial (Fin 3) K) := by
  rw [vectorField_rotZ]
  rcases m with _ | m
  · simp
  · obtain ⟨h1, h2, -, -⟩ := pderiv_sectoral (K := K) m
    rw [h1, h2, sinPoly_succ]
    simp only [nsmul_eq_mul]
    push_cast
    ring

theorem vectorField_rotZ_sinPoly (m : ℕ) :
    vectorField (rotZ K) (sinPoly m) = -(m • (cosPoly m : MvPolynomial (Fin 3) K)) := by
  rw [vectorField_rotZ]
  rcases m with _ | m
  · simp
  · obtain ⟨-, -, h3, h4⟩ := pderiv_sectoral (K := K) m
    rw [h3, h4, cosPoly_succ]
    simp only [nsmul_eq_mul]
    push_cast
    ring

end Generators

section SolidHarmonics

variable {K : Type*} [Field K]

/-- The substitution `S ↦ x² + y²`, `Z ↦ z`. -/
noncomputable def zsSubst : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 3) K :=
  aeval ![X 0 ^ 2 + X 1 ^ 2, X 2]

@[simp] theorem zsSubst_X_zero : zsSubst (X 0 : MvPolynomial (Fin 2) K) = X 0 ^ 2 + X 1 ^ 2 := by
  simp [zsSubst]

@[simp] theorem zsSubst_X_one : zsSubst (X 1 : MvPolynomial (Fin 2) K) = X 2 := by
  simp [zsSubst]

theorem pderiv_zsSubst_zero (P : MvPolynomial (Fin 2) K) :
    pderiv 0 (zsSubst P) = 2 * X 0 * zsSubst (pderiv 0 P) := by
  rw [zsSubst, pderiv_aeval, Fin.sum_univ_two]
  simp
  ring

theorem pderiv_zsSubst_one (P : MvPolynomial (Fin 2) K) :
    pderiv 1 (zsSubst P) = 2 * X 1 * zsSubst (pderiv 0 P) := by
  rw [zsSubst, pderiv_aeval, Fin.sum_univ_two]
  simp
  ring

theorem pderiv_zsSubst_two (P : MvPolynomial (Fin 2) K) :
    pderiv 2 (zsSubst P) = zsSubst (pderiv 1 P) := by
  rw [zsSubst, pderiv_aeval, Fin.sum_univ_two]
  simp

private theorem pderiv_two_eq {σ : Type*} (i : σ) : pderiv i (2 : MvPolynomial σ K) = 0 := by
  rw [← map_ofNat C 2]
  exact pderiv_C

/-- The Laplacian of a function of `x² + y²` and `z` times a harmonic polynomial in `x, y`. -/
theorem laplacian_zsSubst_mul (P : MvPolynomial (Fin 2) K) {A : MvPolynomial (Fin 3) K} {m : ℕ}
    (h2 : pderiv 2 A = 0) (hΔ : laplacian A = 0)
    (hE : X 0 * pderiv 0 A + X 1 * pderiv 1 A = m • A) :
    laplacian (zsSubst P * A) =
      zsSubst ((4 : K) • (X 0 * pderiv 0 (pderiv 0 P)) + (4 * ((m : K) + 1)) • pderiv 0 P +
        pderiv 1 (pderiv 1 P)) * A := by
  rw [laplacian_mul, hΔ, mul_zero, add_zero, laplacian_apply, Fin.sum_univ_three,
    Fin.sum_univ_three, h2]
  simp only [pderiv_zsSubst_zero, pderiv_zsSubst_one, pderiv_zsSubst_two, pderiv_mul, map_add,
    map_smul, map_mul, zsSubst_X_zero, pderiv_X_self, pderiv_two_eq]
  simp only [nsmul_eq_mul, smul_eq_C_mul] at hE ⊢
  simp only [map_mul, map_add, map_one, map_ofNat, map_natCast]
  linear_combination (4 * zsSubst (pderiv 0 P)) * hE

/-- The vector field of rotations about the `x`-axis on a function of `x² + y²` and `z` times a
polynomial in `x, y`. -/
theorem vectorField_rotX_zsSubst_mul (P : MvPolynomial (Fin 2) K) {A : MvPolynomial (Fin 3) K}
    (h2 : pderiv 2 A = 0) :
    vectorField (rotX K) (zsSubst P * A) =
      zsSubst (2 * X 1 * pderiv 0 P - pderiv 1 P) * (X 1 * A) + zsSubst (X 1 * P) * pderiv 1 A := by
  rw [vectorField_rotX, pderiv_mul, pderiv_mul, h2, pderiv_zsSubst_one, pderiv_zsSubst_two]
  simp only [map_sub, map_mul, map_ofNat, zsSubst_X_one]
  ring

/-- The vector field of rotations about the `z`-axis annihilates functions of `x² + y²` and
`z`. -/
theorem vectorField_rotZ_zsSubst_mul (P : MvPolynomial (Fin 2) K) (A : MvPolynomial (Fin 3) K) :
    vectorField (rotZ K) (zsSubst P * A) = zsSubst P * vectorField (rotZ K) A := by
  rw [vectorField_rotZ, vectorField_rotZ, pderiv_mul, pderiv_mul, pderiv_zsSubst_zero,
    pderiv_zsSubst_one]
  ring

end SolidHarmonics

section SolidHarmonicBasis

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem zsSubst_C (c : K) : zsSubst (C c : MvPolynomial (Fin 2) K) = C c := by
  rw [zsSubst, aeval_C, MvPolynomial.algebraMap_eq]

private theorem two_ne_zero_poly : (2 : MvPolynomial (Fin 3) K) ≠ 0 := by
  rw [← map_ofNat C 2, Ne, C_eq_zero]
  exact two_ne_zero

theorem vectorField_rotX_zsSubst_cosPoly_succ (P P₀ P₂ : MvPolynomial (Fin 2) K) (α : K) (m : ℕ)
    (h1 : 2 * (X 1 * pderiv 0 P) - pderiv 1 P = C (-2 * α) * P₂)
    (h2 : X 0 * (2 * (X 1 * pderiv 0 P) - pderiv 1 P) + C (2 * ((m : K) + 1)) * (X 1 * P) =
      C (2 * ((m : K) + 1)) * P₀) :
    vectorField (rotX K) (zsSubst P * cosPoly (m + 1)) =
      -(α • (zsSubst P₂ * sinPoly (m + 2))) - ((m : K) + 1) • (zsSubst P₀ * sinPoly m) := by
  have e1 := congrArg zsSubst h1
  have e2 := congrArg zsSubst h2
  have e4 := two_mul_X_one_mul_cosPoly (K := K) m
  rw [vectorField_rotX_zsSubst_mul _ (pderiv_two_sectoral _).1, (pderiv_sectoral m).2.1]
  apply mul_left_cancel₀ (two_ne_zero_poly (K := K))
  simp only [map_sub, map_mul, map_add, map_ofNat, zsSubst_X_zero, zsSubst_X_one, zsSubst_C,
    smul_eq_C_mul, map_neg, map_one, map_natCast, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at e1 e2 ⊢
  linear_combination (2 * X 2 * zsSubst (pderiv 0 P) - zsSubst (pderiv 1 P)) * e4 +
    sinPoly (m + 2) * e1 - sinPoly m * e2

theorem vectorField_rotX_zsSubst_sinPoly_succ (P P₀ P₂ : MvPolynomial (Fin 2) K) (α : K) (m : ℕ)
    (h1 : 2 * (X 1 * pderiv 0 P) - pderiv 1 P = C (-2 * α) * P₂)
    (h2 : X 0 * (2 * (X 1 * pderiv 0 P) - pderiv 1 P) + C (2 * ((m : K) + 1)) * (X 1 * P) =
      C (2 * ((m : K) + 1)) * P₀) :
    vectorField (rotX K) (zsSubst P * sinPoly (m + 1)) =
      α • (zsSubst P₂ * cosPoly (m + 2)) + ((m : K) + 1) • (zsSubst P₀ * cosPoly m) := by
  have e1 := congrArg zsSubst h1
  have e2 := congrArg zsSubst h2
  have e4 := two_mul_X_one_mul_sinPoly (K := K) m
  rw [vectorField_rotX_zsSubst_mul _ (pderiv_two_sectoral _).2, (pderiv_sectoral m).2.2.2]
  apply mul_left_cancel₀ (two_ne_zero_poly (K := K))
  simp only [map_sub, map_mul, map_add, map_ofNat, zsSubst_X_zero, zsSubst_X_one, zsSubst_C,
    smul_eq_C_mul, map_neg, map_one, map_natCast, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at e1 e2 ⊢
  linear_combination (2 * X 2 * zsSubst (pderiv 0 P) - zsSubst (pderiv 1 P)) * e4 -
    cosPoly (m + 2) * e1 + cosPoly m * e2

omit [CharZero K] in
theorem vectorField_rotX_zsSubst (P P₂ : MvPolynomial (Fin 2) K) (α : K)
    (h1 : 2 * (X 1 * pderiv 0 P) - pderiv 1 P = C (-2 * α) * P₂) :
    vectorField (rotX K) (zsSubst P * cosPoly 0) = -((2 * α) • (zsSubst P₂ * sinPoly 1)) := by
  have e1 := congrArg zsSubst h1
  rw [vectorField_rotX_zsSubst_mul _ (pderiv_two_sectoral _).1, cosPoly_zero, sinPoly_succ,
    sinPoly_zero, cosPoly_zero]
  simp only [map_sub, map_mul, map_ofNat, zsSubst_X_one, zsSubst_C, smul_eq_C_mul, map_neg,
    pderiv_one, mul_zero, add_zero, mul_one, zero_add] at e1 ⊢
  linear_combination X 1 * e1

/-- The cosine-type solid harmonic `Π(l, m)(z, x² + y²) Re (x + iy)^m`. -/
noncomputable def cosHarmonic (l m : ℕ) : MvPolynomial (Fin 3) K :=
  zsSubst (zonalPoly (l - m) m) * cosPoly m

/-- The sine-type solid harmonic `Π(l, m)(z, x² + y²) Im (x + iy)^m`. -/
noncomputable def sinHarmonic (l m : ℕ) : MvPolynomial (Fin 3) K :=
  zsSubst (zonalPoly (l - m) m) * sinPoly m

/-- The coefficient `(l - j)(l + j + 1) / (4(j + 1))` of the action of rotations about the
`x`-axis on the solid harmonics. -/
noncomputable def ladderCoeff (l j : ℕ) : K :=
  ((l - j : ℕ) : K) * ((l : K) + j + 1) / (4 * ((j : K) + 1))

omit [CharZero K] in
theorem ladderConst_eq (n j : ℕ) :
    ladderConst (K := K) n j = ladderCoeff (n + j + 1) j := by
  rw [ladderConst, ladderCoeff, show n + j + 1 - j = n + 1 by omega]
  push_cast
  ring

omit [CharZero K] in
theorem ladderCoeff_self (l : ℕ) : ladderCoeff (K := K) l l = 0 := by
  simp [ladderCoeff]

private theorem ladder_hyp (l m : ℕ) (h : m + 1 ≤ l) :
    2 * (X 1 * pderiv 0 (zonalPoly (K := K) (l - (m + 1)) (m + 1))) -
        pderiv 1 (zonalPoly (K := K) (l - (m + 1)) (m + 1)) =
      C (-2 * ladderCoeff (K := K) l (m + 1)) * zonalPoly (K := K) (l - (m + 2)) (m + 2) := by
  rcases Nat.lt_or_ge (m + 1) l with hl | hl
  · obtain ⟨n, hn⟩ : ∃ n, l - (m + 1) = n + 1 := ⟨l - (m + 2), by omega⟩
    rw [hn, zonalPoly_ladder, ladderConst_eq, show n + (m + 1) + 1 = l by omega,
      show l - (m + 2) = n by omega]
  · obtain rfl : l = m + 1 := by omega
    simp [zonalPoly_zero, ladderCoeff_self]

theorem vectorField_rotX_cosHarmonic_succ (l m : ℕ) (h : m + 1 ≤ l) :
    vectorField (rotX K) (cosHarmonic l (m + 1)) =
      -(ladderCoeff (K := K) l (m + 1) • sinHarmonic l (m + 2)) -
        ((m : K) + 1) • sinHarmonic l m := by
  have h2 := zonalPoly_ladder_two (K := K) (l - (m + 1)) m
  rw [show l - (m + 1) + 1 = l - m by omega] at h2
  exact vectorField_rotX_zsSubst_cosPoly_succ _ _ _ _ m (ladder_hyp l m h) h2

theorem vectorField_rotX_sinHarmonic_succ (l m : ℕ) (h : m + 1 ≤ l) :
    vectorField (rotX K) (sinHarmonic l (m + 1)) =
      ladderCoeff (K := K) l (m + 1) • cosHarmonic l (m + 2) +
        ((m : K) + 1) • cosHarmonic l m := by
  have h2 := zonalPoly_ladder_two (K := K) (l - (m + 1)) m
  rw [show l - (m + 1) + 1 = l - m by omega] at h2
  exact vectorField_rotX_zsSubst_sinPoly_succ _ _ _ _ m (ladder_hyp l m h) h2

theorem vectorField_rotX_cosHarmonic_zero (l : ℕ) :
    vectorField (rotX K) (cosHarmonic l 0) =
      -((2 * ladderCoeff (K := K) l 0) • sinHarmonic l 1) := by
  have h1 : 2 * (X 1 * pderiv 0 (zonalPoly (K := K) (l - 0) 0)) -
      pderiv 1 (zonalPoly (K := K) (l - 0) 0) =
      C (-2 * ladderCoeff (K := K) l 0) * zonalPoly (K := K) (l - 1) 1 := by
    rcases l with _ | l
    · simp [zonalPoly_zero, ladderCoeff]
    · rw [show l + 1 - 0 = l + 1 by omega, zonalPoly_ladder, ladderConst_eq,
        show l + 1 - 1 = l by omega]
  exact vectorField_rotX_zsSubst _ _ _ h1

omit [CharZero K] in
theorem vectorField_rotZ_cosHarmonic (l m : ℕ) :
    vectorField (rotZ K) (cosHarmonic l m) = (m : K) • sinHarmonic l m := by
  rw [cosHarmonic, sinHarmonic, vectorField_rotZ_zsSubst_mul, vectorField_rotZ_cosPoly,
    ← Nat.cast_smul_eq_nsmul K, mul_smul_comm]

omit [CharZero K] in
theorem vectorField_rotZ_sinHarmonic (l m : ℕ) :
    vectorField (rotZ K) (sinHarmonic l m) = -((m : K) • cosHarmonic l m) := by
  rw [cosHarmonic, sinHarmonic, vectorField_rotZ_zsSubst_mul, vectorField_rotZ_sinPoly,
    ← Nat.cast_smul_eq_nsmul K, mul_neg, mul_smul_comm]

end SolidHarmonicBasis

section Membership

variable {K : Type*} [Field K] [CharZero K]

omit [CharZero K] in
theorem zsSubst_monomial (k j : ℕ) (c : K) :
    zsSubst (monomial (ex2 k j) c) = C c * ((X 0 ^ 2 + X 1 ^ 2) ^ k * X 2 ^ j) := by
  rw [zsSubst, aeval_monomial, ex2, Finsupp.prod_add_index' (fun _ => pow_zero _)
    (fun _ _ _ => pow_add _ _ _), MvPolynomial.algebraMap_eq]
  simp [Finsupp.prod_single_index]

omit [CharZero K] in
theorem isHomogeneous_zsSubst_zonalPoly (n m : ℕ) :
    (zsSubst (zonalPoly (K := K) n m)).IsHomogeneous n := by
  rw [zonalPoly, map_sum]
  refine IsHomogeneous.sum _ _ _ fun k hk => ?_
  have hk' : 2 * k ≤ n := by
    simp only [Finset.mem_range] at hk
    omega
  rw [zsSubst_monomial]
  have hs : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 3) K).IsHomogeneous 2 :=
    (isHomogeneous_X_pow 0 2).add (isHomogeneous_X_pow 1 2)
  have h := (isHomogeneous_C (Fin 3) (zonalCoeff (K := K) n m k)).mul
    ((hs.pow k).mul (isHomogeneous_X_pow (R := K) 2 (n - 2 * k)))
  rwa [show 0 + (2 * k + (n - 2 * k)) = n by omega] at h

theorem cosHarmonic_mem {l m : ℕ} (h : m ≤ l) : cosHarmonic (K := K) l m ∈ harmonicSubmodule K l := by
  refine ⟨?_, ?_⟩
  · have h1 := (isHomogeneous_zsSubst_zonalPoly (K := K) (l - m) m).mul
      (isHomogeneous_sectoral (K := K) m).1
    rwa [Nat.sub_add_cancel h] at h1
  · change laplacian (cosHarmonic (K := K) l m) = 0
    rw [cosHarmonic, laplacian_zsSubst_mul _ (pderiv_two_sectoral m).1 (laplacian_cosPoly m)
      (euler_sectoral m).1, zonalPoly_harmonic, map_zero, zero_mul]

theorem sinHarmonic_mem {l m : ℕ} (h : m ≤ l) : sinHarmonic (K := K) l m ∈ harmonicSubmodule K l := by
  refine ⟨?_, ?_⟩
  · have h1 := (isHomogeneous_zsSubst_zonalPoly (K := K) (l - m) m).mul
      (isHomogeneous_sectoral (K := K) m).2
    rwa [Nat.sub_add_cancel h] at h1
  · change laplacian (sinHarmonic (K := K) l m) = 0
    rw [sinHarmonic, laplacian_zsSubst_mul _ (pderiv_two_sectoral m).2 (laplacian_sinPoly m)
      (euler_sectoral m).2, zonalPoly_harmonic, map_zero, zero_mul]

theorem aeval_zsSubst_zonalPoly (n m : ℕ) :
    aeval ![(0 : K), 0, 1] (zsSubst (zonalPoly (K := K) n m)) = 1 := by
  rw [zsSubst, MvPolynomial.comp_aeval_apply, zonalPoly, map_sum, Finset.sum_eq_single 0]
  · simp [aeval_monomial, ex2, zonalCoeff_zero]
  · intro k _ hk
    rw [aeval_monomial, ex2, Finsupp.prod_add_index' (fun _ => pow_zero _)
      (fun _ _ _ => pow_add _ _ _)]
    simp [Finsupp.prod_single_index, hk]
  · simp

omit [CharZero K] in
theorem eval_sectoral (m : ℕ) : eval ![(1 : K), 0, 0] (cosPoly (K := K) m) = 1 ∧
    eval ![(1 : K), 0, 0] (sinPoly (K := K) m) = 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [cosPoly_succ, sinPoly_succ]
    simp [ih.1, ih.2]

theorem cosHarmonic_ne_zero (l m : ℕ) : cosHarmonic (K := K) l m ≠ 0 := by
  rw [cosHarmonic]
  refine mul_ne_zero (fun h => ?_) (fun h => ?_)
  · have := aeval_zsSubst_zonalPoly (K := K) (l - m) m
    rw [h, map_zero] at this
    exact zero_ne_one this
  · have := (eval_sectoral (K := K) m).1
    rw [h, map_zero] at this
    exact zero_ne_one this

theorem sinHarmonic_ne_zero {l m : ℕ} (hm : 0 < m) : sinHarmonic (K := K) l m ≠ 0 := by
  intro h
  have h1 := vectorField_rotZ_sinHarmonic (K := K) l m
  rw [h, map_zero, eq_comm, neg_eq_zero, smul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact (Nat.cast_ne_zero.mpr hm.ne') h1
  · exact cosHarmonic_ne_zero l m h1

end Membership

section Independence

variable {K : Type*} [Field K] [CharZero K]

/-- The reflection `y ↦ -y`. -/
noncomputable def reflectY : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
  aeval ![X 0, -X 1, X 2]

omit [CharZero K] in
theorem reflectY_sectoral (m : ℕ) :
    reflectY (cosPoly (K := K) m) = cosPoly m ∧ reflectY (sinPoly (K := K) m) = -sinPoly m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [cosPoly_succ, sinPoly_succ]
    simp only [map_sub, map_add, map_mul, ih.1, ih.2]
    simp only [reflectY, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> ring

omit [CharZero K] in
theorem reflectY_zsSubst (P : MvPolynomial (Fin 2) K) : reflectY (zsSubst P) = zsSubst P := by
  have h : reflectY.comp (zsSubst (K := K)) = zsSubst := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [reflectY, zsSubst]
  exact congrArg (fun φ : MvPolynomial (Fin 2) K →ₐ[K] MvPolynomial (Fin 3) K => φ P) h

omit [CharZero K] in
theorem reflectY_cosHarmonic (l m : ℕ) :
    reflectY (cosHarmonic (K := K) l m) = cosHarmonic l m := by
  rw [cosHarmonic, map_mul, reflectY_zsSubst, (reflectY_sectoral m).1]

omit [CharZero K] in
theorem reflectY_sinHarmonic (l m : ℕ) :
    reflectY (sinHarmonic (K := K) l m) = -sinHarmonic l m := by
  rw [sinHarmonic, map_mul, reflectY_zsSubst, (reflectY_sectoral m).2, mul_neg]

/-- The operator `D_z² + R/2`, with `R` the reflection `y ↦ -y`, whose eigenvalues separate the
solid harmonics of a fixed degree. -/
noncomputable def separatingOp : Module.End K (MvPolynomial (Fin 3) K) :=
  vectorFieldHom (rotZ K) * vectorFieldHom (rotZ K) + (1 / 2 : K) • reflectY.toLinearMap

omit [CharZero K] in
theorem separatingOp_cosHarmonic (l m : ℕ) :
    separatingOp (cosHarmonic (K := K) l m) = (1 / 2 - (m : K) ^ 2) • cosHarmonic l m := by
  simp only [separatingOp, LinearMap.add_apply, Module.End.mul_apply, vectorFieldHom_apply,
    vectorField_rotZ_cosHarmonic, map_smul, vectorField_rotZ_sinHarmonic, LinearMap.smul_apply,
    AlgHom.toLinearMap_apply, reflectY_cosHarmonic, smul_neg, smul_smul]
  module

omit [CharZero K] in
theorem separatingOp_sinHarmonic (l m : ℕ) :
    separatingOp (sinHarmonic (K := K) l m) = (-1 / 2 - (m : K) ^ 2) • sinHarmonic l m := by
  simp only [separatingOp, LinearMap.add_apply, Module.End.mul_apply, vectorFieldHom_apply,
    vectorField_rotZ_sinHarmonic, map_neg, map_smul, vectorField_rotZ_cosHarmonic,
    LinearMap.smul_apply, AlgHom.toLinearMap_apply, reflectY_sinHarmonic, smul_neg, smul_smul]
  module

/-- The fixed rational basis of solid harmonics, in the order `m = -l, …, l`: index `i` has
`m = i - l`, cosine type for `m ≥ 0` and sine type for `m < 0`. -/
noncomputable def solidHarmonic (l : ℕ) (i : Fin (2 * l + 1)) : MvPolynomial (Fin 3) K :=
  if l ≤ i.val then cosHarmonic l (i.val - l) else sinHarmonic l (l - i.val)

theorem solidHarmonic_mem (l : ℕ) (i : Fin (2 * l + 1)) :
    solidHarmonic (K := K) l i ∈ harmonicSubmodule K l := by
  have hi := i.isLt
  unfold solidHarmonic
  split_ifs with h
  · exact cosHarmonic_mem (by omega)
  · exact sinHarmonic_mem (by omega)

theorem solidHarmonic_ne_zero (l : ℕ) (i : Fin (2 * l + 1)) : solidHarmonic (K := K) l i ≠ 0 := by
  unfold solidHarmonic
  split_ifs with h
  · exact cosHarmonic_ne_zero _ _
  · exact sinHarmonic_ne_zero (by omega)

/-- The eigenvalue of the separating operator on each basis vector. -/
noncomputable def separatingValue (l : ℕ) (i : Fin (2 * l + 1)) : K :=
  if l ≤ i.val then 1 / 2 - ((i.val - l : ℕ) : K) ^ 2 else -1 / 2 - ((l - i.val : ℕ) : K) ^ 2

theorem separatingValue_injective (l : ℕ) :
    Function.Injective (separatingValue (K := K) l) := by
  intro i j hij
  unfold separatingValue at hij
  have hi := i.isLt
  have hj := j.isLt
  have key (a b : ℕ) (h : ((a : K) ^ 2 = (b : K) ^ 2)) : a = b := by
    have : ((a ^ 2 : ℕ) : K) = ((b ^ 2 : ℕ) : K) := by push_cast; exact h
    exact Nat.pow_left_injective two_ne_zero (Nat.cast_injective this)
  have key2 (a b : ℕ) (h : ((a : K) ^ 2 + 1 = (b : K) ^ 2)) : b = 1 ∧ a = 0 := by
    have h' : a ^ 2 + 1 = b ^ 2 := by exact_mod_cast h
    have hb : a < b := by nlinarith
    have : b ^ 2 ≥ (a + 1) ^ 2 := Nat.pow_le_pow_left hb 2
    constructor <;> nlinarith
  apply Fin.ext
  split_ifs at hij with h1 h2 h2
  · have := key (i.val - l) (j.val - l) (by linear_combination -hij)
    omega
  · have := key2 (l - j.val) (i.val - l) (by linear_combination hij)
    omega
  · have := key2 (l - i.val) (j.val - l) (by linear_combination -hij)
    omega
  · have := key (l - i.val) (l - j.val) (by linear_combination -hij)
    omega

theorem linearIndependent_solidHarmonic (l : ℕ) :
    LinearIndependent K (solidHarmonic (K := K) l) := by
  apply Module.End.eigenvectors_linearIndependent' separatingOp (separatingValue l)
    (separatingValue_injective l)
  intro i
  refine ⟨?_, solidHarmonic_ne_zero l i⟩
  rw [Module.End.mem_eigenspace_iff]
  unfold solidHarmonic separatingValue
  split_ifs with h
  · rw [separatingOp_cosHarmonic]
  · rw [separatingOp_sinHarmonic]

end Independence

section Dimension

variable {K : Type*} [Field K] [CharZero K]

/-- The exponent of `x^a y^b z^c`. -/
noncomputable def ex3 (a b c : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c

@[simp] theorem ex3_zero (a b c : ℕ) : ex3 a b c 0 = a := by simp [ex3]

@[simp] theorem ex3_one (a b c : ℕ) : ex3 a b c 1 = b := by simp [ex3]

@[simp] theorem ex3_two (a b c : ℕ) : ex3 a b c 2 = c := by simp [ex3]

theorem eq_ex3 (e : Fin 3 →₀ ℕ) : e = ex3 (e 0) (e 1) (e 2) := by
  ext i
  fin_cases i <;> simp

omit [CharZero K] in
theorem coeff_laplacian (p : MvPolynomial (Fin 3) K) (e : Fin 3 →₀ ℕ) :
    (laplacian p).coeff e = ∑ i, p.coeff (e + Finsupp.single i 1 + Finsupp.single i 1) *
      ((e i : K) + 1 + 1) * ((e i : K) + 1) := by
  rw [laplacian_apply, coeff_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_pderiv, coeff_pderiv]
  simp

/-- The coefficients of `x^a y^(l-a)` and `x^a y^(l-1-a) z`, which determine a harmonic
polynomial of degree `l`. -/
noncomputable def lowCoeffs (l : ℕ) : MvPolynomial (Fin 3) K →ₗ[K] (Fin (l + 1) ⊕ Fin l → K) where
  toFun p := Sum.elim (fun a => p.coeff (ex3 a (l - a) 0)) (fun a => p.coeff (ex3 a (l - 1 - a) 1))
  map_add' p q := by
    funext x
    cases x <;> simp
  map_smul' c p := by
    funext x
    cases x <;> simp

theorem eq_zero_of_lowCoeffs {l : ℕ} {p : MvPolynomial (Fin 3) K}
    (hp : p ∈ harmonicSubmodule K l) (h : lowCoeffs l p = 0) : p = 0 := by
  have hdeg (e : Fin 3 →₀ ℕ) (he : p.coeff e ≠ 0) : e 0 + e 1 + e 2 = l := by
    have h' : e.degree = l := by
      rw [Finsupp.degree_eq_weight_one]
      exact hp.1 he
    rw [Finsupp.degree_eq_sum, Fin.sum_univ_three] at h'
    exact h'
  have h0 (e : Fin 3 →₀ ℕ) (he : e 2 ≤ 1) : p.coeff e = 0 := by
    by_contra hne
    have hd := hdeg e hne
    rw [eq_ex3 e] at hne
    interval_cases h2 : e 2
    · have := congrFun h (Sum.inl ⟨e 0, by omega⟩)
      simp only [lowCoeffs, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inl, Pi.zero_apply,
        show l - e 0 = e 1 by omega] at this
      exact hne this
    · have := congrFun h (Sum.inr ⟨e 0, by omega⟩)
      simp only [lowCoeffs, LinearMap.coe_mk, AddHom.coe_mk, Sum.elim_inr, Pi.zero_apply,
        show l - 1 - e 0 = e 1 by omega] at this
      exact hne this
  have hΔ : laplacian p = 0 := hp.2
  have hall (c : ℕ) : ∀ e : Fin 3 →₀ ℕ, e 2 = c → p.coeff e = 0 := by
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro e hc
      rcases Nat.lt_or_ge c 2 with hc2 | hc2
      · exact h0 e (by omega)
      obtain ⟨c', rfl⟩ : ∃ c', c = c' + 2 := ⟨c - 2, by omega⟩
      have hl := congrArg (fun q => q.coeff (ex3 (e 0) (e 1) c')) hΔ
      simp only [coeff_laplacian, Fin.sum_univ_three, AddMonoidAlgebra.coeff_zero,
        Finsupp.coe_zero, Pi.zero_apply] at hl
      have e0 : p.coeff (ex3 (e 0) (e 1) c' + Finsupp.single 0 1 + Finsupp.single 0 1) = 0 :=
        ih c' (by omega) _ (by simp)
      have e1 : p.coeff (ex3 (e 0) (e 1) c' + Finsupp.single 1 1 + Finsupp.single 1 1) = 0 :=
        ih c' (by omega) _ (by simp)
      have he : ex3 (e 0) (e 1) c' + Finsupp.single 2 1 + Finsupp.single 2 1 = e := by
        rw [eq_ex3 e]
        ext i
        fin_cases i <;> simp [ex3, hc]
      rw [e0, e1, he, ex3_two] at hl
      have hne : ((c' : K) + 1 + 1) * ((c' : K) + 1) ≠ 0 :=
        mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero (c' + 1))
          (by exact_mod_cast Nat.succ_ne_zero c')
      have : p.coeff e * (((c' : K) + 1 + 1) * ((c' : K) + 1)) = 0 := by
        linear_combination hl
      exact (mul_eq_zero.mp this).resolve_right hne
  exact MvPolynomial.ext _ _ fun e => by
    rw [hall (e 2) e rfl]
    simp

variable (K) in
theorem injective_lowCoeffs (l : ℕ) :
    Function.Injective ((lowCoeffs (K := K) l).comp (harmonicSubmodule K l).subtype) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro p hp
  exact Subtype.ext (eq_zero_of_lowCoeffs p.2 hp)

instance (l : ℕ) : FiniteDimensional K (SO3Rep K l) :=
  Module.Finite.of_injective _ (injective_lowCoeffs K l)

theorem finrank_le (l : ℕ) : finrank K (SO3Rep K l) ≤ 2 * l + 1 := by
  have h := LinearMap.finrank_le_finrank_of_injective (injective_lowCoeffs K l)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at h
  exact h.trans (by omega)

end Dimension

namespace SO3Rep

variable (K : Type*) [Field K] [CharZero K] (l : ℕ)

/-- The basis vectors as elements of the space of harmonic polynomials. -/
noncomputable def basisVector (i : Fin (2 * l + 1)) : SO3Rep K l :=
  ⟨solidHarmonic l i, solidHarmonic_mem l i⟩

theorem linearIndependent_basisVector : LinearIndependent K (basisVector K l) :=
  LinearIndependent.of_comp (harmonicSubmodule K l).subtype (linearIndependent_solidHarmonic l)

/-- The space of harmonic polynomials of degree `l` has dimension `2l + 1`. -/
theorem finrank_eq : finrank K (SO3Rep K l) = 2 * l + 1 := by
  have h := (linearIndependent_basisVector K l).fintype_card_le_finrank
  rw [Fintype.card_fin] at h
  exact le_antisymm (finrank_le l) h

/-- The fixed rational basis of real solid harmonics, in the order `m = -l, …, l`. -/
noncomputable def basis : Basis (Fin (2 * l + 1)) K (SO3Rep K l) :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_basisVector K l)
    (by rw [Fintype.card_fin, finrank_eq])

@[simp] theorem basis_apply (i : Fin (2 * l + 1)) :
    (basis K l i : MvPolynomial (Fin 3) K) = solidHarmonic l i := by
  rw [basis, coe_basisOfLinearIndependentOfCardEqFinrank]
  rfl

end SO3Rep

namespace SO3Rep

section Generators

variable (K : Type*) [Field K]

/-- Rotations about the `x`-axis as an element of so(3). -/
def soX : so (Fin 3) K :=
  ⟨rotX K, (mem_so _ _ _).mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp [rotX])⟩

/-- Rotations about the `y`-axis as an element of so(3). -/
def soY : so (Fin 3) K :=
  ⟨rotY K, (mem_so _ _ _).mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp [rotY])⟩

/-- Rotations about the `z`-axis as an element of so(3). -/
def soZ : so (Fin 3) K :=
  ⟨rotZ K, (mem_so _ _ _).mpr (by ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ])⟩

theorem lie_soX_soY : ⁅soX K, soY K⁆ = soZ K := by
  apply Subtype.ext
  change rotX K * rotY K - rotY K * rotX K = rotZ K
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotX, rotY, rotZ]

theorem lie_soY_soZ : ⁅soY K, soZ K⁆ = soX K := by
  apply Subtype.ext
  change rotY K * rotZ K - rotZ K * rotY K = rotX K
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotX, rotY, rotZ]

theorem lie_soZ_soX : ⁅soZ K, soX K⁆ = soY K := by
  apply Subtype.ext
  change rotZ K * rotX K - rotX K * rotZ K = rotY K
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotX, rotY, rotZ]

end Generators

section Matrices

variable (l : ℕ)

/-- The rational coefficient `(l - j)(l + j + 1) / (4(j + 1))`. -/
def ladderRat (j : ℕ) : ℚ := ((l - j : ℕ) : ℚ) * ((l : ℚ) + j + 1) / (4 * ((j : ℚ) + 1))

/-- The rational matrix of rotations about the `z`-axis in the basis of solid harmonics. -/
def rotZMatrix : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℚ :=
  Matrix.of fun i j => if i.val + j.val = 2 * l then (j.val : ℚ) - l else 0

/-- The rational matrix of rotations about the `x`-axis in the basis of solid harmonics. -/
def rotXMatrix : Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) ℚ :=
  Matrix.of fun i j =>
    if l < j.val then
      (if i.val + j.val + 1 = 2 * l then -ladderRat l (j.val - l) else 0) +
        (if i.val + j.val = 2 * l + 1 ∧ l + 2 ≤ j.val then -((j.val : ℚ) - l) else 0)
    else if j.val = l then
      (if i.val + 1 = l then -2 * ladderRat l 0 else 0)
    else
      (if i.val = 2 * l + 1 - j.val then ladderRat l (l - j.val) else 0) +
        (if i.val + 1 = 2 * l - j.val then (l : ℚ) - j.val else 0)

end Matrices

end SO3Rep

namespace SO3Rep

section Action

variable {K : Type*} [Field K] [CharZero K] {l : ℕ}

theorem basis_cos {m : ℕ} (hm : m ≤ l) :
    basis K l ⟨l + m, by omega⟩ = ⟨cosHarmonic l m, cosHarmonic_mem hm⟩ := by
  apply Subtype.ext
  rw [basis_apply]
  simp [solidHarmonic]

theorem basis_sin {m : ℕ} (h0 : 0 < m) (hm : m ≤ l) :
    basis K l ⟨l - m, by omega⟩ = ⟨sinHarmonic l m, sinHarmonic_mem hm⟩ := by
  apply Subtype.ext
  rw [basis_apply]
  simp [solidHarmonic, show ¬ l ≤ l - m by omega, show l - (l - m) = m by omega]

theorem coe_basis_eq_cos {j : Fin (2 * l + 1)} (h : l ≤ j.val) :
    (basis K l j : MvPolynomial (Fin 3) K) = cosHarmonic l (j.val - l) := by
  rw [basis_apply]
  simp [solidHarmonic, h]

theorem coe_basis_eq_sin {j : Fin (2 * l + 1)} (h : j.val < l) :
    (basis K l j : MvPolynomial (Fin 3) K) = sinHarmonic l (l - j.val) := by
  rw [basis_apply]
  simp [solidHarmonic, show ¬ l ≤ j.val by omega]

/-- Rotations about the `z`-axis exchange the cosine and sine solid harmonics of the same order. -/
theorem lie_soZ_basis (j : Fin (2 * l + 1)) :
    ⁅soZ K, basis K l j⁆ = ((j.val : K) - l) • basis K l ⟨2 * l - j.val, by omega⟩ := by
  apply Subtype.ext
  rw [coe_lie, Submodule.coe_smul]
  change vectorField (rotZ K) (basis K l j : MvPolynomial (Fin 3) K) = _
  rcases Nat.lt_or_ge j.val l with h | h
  · rw [coe_basis_eq_sin h, vectorField_rotZ_sinHarmonic,
      coe_basis_eq_cos (j := ⟨2 * l - j.val, by omega⟩) (by simp; omega)]
    simp only [show 2 * l - j.val - l = l - j.val by omega]
    rw [Nat.cast_sub h.le, ← neg_smul]
    congr 1
    ring
  · rcases Nat.lt_or_ge l j.val with h' | h'
    · rw [coe_basis_eq_cos h, vectorField_rotZ_cosHarmonic,
        coe_basis_eq_sin (j := ⟨2 * l - j.val, by omega⟩) (by simp; omega)]
      simp only [show l - (2 * l - j.val) = j.val - l by omega]
      rw [Nat.cast_sub h]
    · have hj : j.val = l := le_antisymm h' h
      have h0 : ((j.val - l : ℕ) : K) = 0 := by rw [hj, Nat.sub_self, Nat.cast_zero]
      have h1 : (j.val : K) - l = 0 := by rw [hj, sub_self]
      rw [coe_basis_eq_cos h, vectorField_rotZ_cosHarmonic, h0, h1, zero_smul, zero_smul]

theorem repr_lie_soZ (i j : Fin (2 * l + 1)) :
    (basis K l).repr ⁅soZ K, basis K l j⁆ i = ((rotZMatrix l i j : ℚ) : K) := by
  rw [lie_soZ_basis, map_smul, Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply,
    rotZMatrix, Matrix.of_apply]
  by_cases h : i.val + j.val = 2 * l
  · have hi : (⟨2 * l - j.val, by omega⟩ : Fin (2 * l + 1)) = i := Fin.ext (by simp; omega)
    simp [hi, h]
  · have hi : (⟨2 * l - j.val, by omega⟩ : Fin (2 * l + 1)) ≠ i := fun h' => h (by
      have := congrArg Fin.val h'
      simp at this
      omega)
    simp [hi, h]

/-- The matrix of rotations about the `z`-axis in the basis of solid harmonics. -/
theorem ofLieModule_soZ :
    LieMatrixRep.ofLieModule (L := so (Fin 3) K) (basis K l) (soZ K) =
      (rotZMatrix l).map (Rat.cast : ℚ → K) := by
  ext i j
  rw [LieMatrixRep.ofLieModule_apply, repr_lie_soZ, Matrix.map_apply]

theorem cast_ladderRat (l j : ℕ) : ((ladderRat l j : ℚ) : K) = ladderCoeff l j := by
  rw [ladderRat, ladderCoeff]
  push_cast
  ring

private theorem ite_pos' {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : c) :
    ite c a b = a := by simp [h]

private theorem ite_neg' {c : Prop} [Decidable c] {α : Type*} {a b : α} (h : ¬c) :
    ite c a b = b := by simp [h]

omit [CharZero K] in
theorem sinHarmonic_zero (l : ℕ) : sinHarmonic (K := K) l 0 = 0 := by
  simp [sinHarmonic]

private theorem repr_aux (i : Fin (2 * l + 1)) (x : SO3Rep K l) (t₁ t₂ : ℕ) (h₁ : t₁ < 2 * l + 1)
    (h₂ : t₂ < 2 * l + 1) (a b : K)
    (hx : x = a • basis K l ⟨t₁, h₁⟩ + b • basis K l ⟨t₂, h₂⟩) :
    (basis K l).repr x i = (if i.val = t₁ then a else 0) + (if i.val = t₂ then b else 0) := by
  rw [hx, map_add, map_smul, map_smul, Basis.repr_self, Basis.repr_self, Finsupp.add_apply,
    Finsupp.smul_apply, Finsupp.smul_apply, Finsupp.single_apply, Finsupp.single_apply]
  simp only [Fin.ext_iff, smul_eq_mul, mul_ite, mul_one, mul_zero, eq_comm]

theorem repr_lie_soX (i j : Fin (2 * l + 1)) :
    (basis K l).repr ⁅soX K, basis K l j⁆ i = ((rotXMatrix l i j : ℚ) : K) := by
  have hi := i.isLt
  have hj := j.isLt
  have hcoe : ((⁅soX K, basis K l j⁆ : SO3Rep K l) : MvPolynomial (Fin 3) K) =
      vectorField (rotX K) (basis K l j : MvPolynomial (Fin 3) K) := coe_lie _ _
  rcases lt_trichotomy l j.val with h | h | h
  · obtain ⟨m, hm⟩ : ∃ m, j.val = l + (m + 1) := ⟨j.val - l - 1, by omega⟩
    rw [coe_basis_eq_cos h.le, show j.val - l = m + 1 by omega,
      vectorField_rotX_cosHarmonic_succ l m (by omega)] at hcoe
    have key : (basis K l).repr ⁅soX K, basis K l j⁆ i =
        (if i.val = l - (m + 2) ∧ m + 2 ≤ l then -ladderCoeff l (m + 1) else 0) +
          (if i.val = l - m ∧ 1 ≤ m then -((m : K) + 1) else 0) := by
      rcases Nat.lt_or_ge (m + 1) l with hml | hml
      · rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [repr_aux i _ (l - 2) 0 (by omega) (by omega) (-ladderCoeff l 1) 0]
          · have h2 : 2 ≤ l := by omega
            simp [h2]
          · apply Subtype.ext
            rw [hcoe, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
              coe_basis_eq_sin (j := ⟨l - 2, _⟩) (by simp; omega), sinHarmonic_zero]
            simp [show l - (l - 2) = 2 by omega]
        · rw [repr_aux i _ (l - (m + 2)) (l - m) (by omega) (by omega) (-ladderCoeff l (m + 1))
            (-((m : K) + 1))]
          · simp only [show m + 2 ≤ l from hml, show 1 ≤ m from hm0, and_true]
          · apply Subtype.ext
            rw [hcoe, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
              coe_basis_eq_sin (j := ⟨l - (m + 2), _⟩) (by simp; omega),
              coe_basis_eq_sin (j := ⟨l - m, _⟩) (by simp; omega)]
            simp only [show l - (l - (m + 2)) = m + 2 by omega, show l - (l - m) = m by omega]
            rw [neg_smul, neg_smul, sub_eq_add_neg]
      · obtain rfl : l = m + 1 := by omega
        rw [ladderCoeff_self, zero_smul, neg_zero, zero_sub] at hcoe
        rcases Nat.eq_zero_or_pos m with rfl | hm0
        · rw [repr_aux i _ 0 0 (by omega) (by omega) 0 0]
          · simp
          · apply Subtype.ext
            rw [hcoe, sinHarmonic_zero]
            simp
        · rw [repr_aux i _ 1 (m + 1 - m) (by omega) (by omega) 0 (-((m : K) + 1))]
          · simp only [show ¬ m + 2 ≤ m + 1 by omega, and_false, ite_false, show 1 ≤ m from hm0,
              and_true, ite_self]
          · apply Subtype.ext
            rw [hcoe, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
              coe_basis_eq_sin (j := ⟨m + 1 - m, _⟩) (by simp; omega)]
            simp only [show m + 1 - (m + 1 - m) = m by omega, zero_smul, zero_add, neg_smul]
    rw [key, rotXMatrix, Matrix.of_apply, ite_pos' h]
    push_cast [cast_ladderRat]
    rw [show j.val - l = m + 1 by omega]
    congr 1
    · by_cases hc : i.val = l - (m + 2) ∧ m + 2 ≤ l
      · rw [ite_pos' hc, ite_pos' (by omega)]
        push_cast [cast_ladderRat]
        rfl
      · rw [ite_neg' hc, ite_neg' (by omega), Rat.cast_zero]
    · by_cases hc : i.val = l - m ∧ 1 ≤ m
      · rw [ite_pos' hc, ite_pos' (by omega), hm]
        push_cast
        ring
      · rw [ite_neg' hc, ite_neg' (by omega), Rat.cast_zero]
  · rw [coe_basis_eq_cos h.le, show j.val - l = 0 by omega,
      vectorField_rotX_cosHarmonic_zero] at hcoe
    have key : (basis K l).repr ⁅soX K, basis K l j⁆ i =
        (if i.val + 1 = l then -(2 * ladderCoeff l 0) else 0) := by
      rcases Nat.eq_zero_or_pos l with hl | hl
      · subst hl
        rw [repr_aux i _ 0 0 (by omega) (by omega) 0 0]
        · simp
        · apply Subtype.ext
          rw [hcoe, ladderCoeff_self]
          simp
      · rw [repr_aux i _ (l - 1) 0 (by omega) (by omega) (-(2 * ladderCoeff l 0)) 0]
        · by_cases hc : i.val + 1 = l
          · rw [ite_pos' (show i.val = l - 1 by omega), ite_self, add_zero, ite_pos' hc]
          · rw [ite_neg' (show ¬ i.val = l - 1 by omega), ite_self, add_zero, ite_neg' hc]
        · apply Subtype.ext
          rw [hcoe, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
            coe_basis_eq_sin (j := ⟨l - 1, _⟩) (by simp; omega)]
          simp [show l - (l - 1) = 1 by omega]
    rw [key, rotXMatrix, Matrix.of_apply, ite_neg' (show ¬ l < j.val by omega), ite_pos' h.symm]
    by_cases hc : i.val + 1 = l
    · rw [ite_pos' hc, ite_pos' hc]
      push_cast [cast_ladderRat]
      ring
    · rw [ite_neg' hc, ite_neg' hc, Rat.cast_zero]
  · obtain ⟨m, hm⟩ : ∃ m, l = j.val + (m + 1) := ⟨l - j.val - 1, by omega⟩
    rw [coe_basis_eq_sin h, show l - j.val = m + 1 by omega,
      vectorField_rotX_sinHarmonic_succ l m (by omega)] at hcoe
    have key : (basis K l).repr ⁅soX K, basis K l j⁆ i =
        (if i.val = l + (m + 2) ∧ m + 2 ≤ l then ladderCoeff l (m + 1) else 0) +
          (if i.val = l + m then (m : K) + 1 else 0) := by
      rcases Nat.lt_or_ge (m + 1) l with hml | hml
      · rw [repr_aux i _ (l + (m + 2)) (l + m) (by omega) (by omega) (ladderCoeff l (m + 1))
          ((m : K) + 1)]
        · simp only [show m + 2 ≤ l from hml, and_true]
        · apply Subtype.ext
          rw [hcoe, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
            coe_basis_eq_cos (j := ⟨l + (m + 2), _⟩) (by simp),
            coe_basis_eq_cos (j := ⟨l + m, _⟩) (by simp)]
          simp
      · obtain rfl : l = m + 1 := by omega
        rw [ladderCoeff_self, zero_smul, zero_add] at hcoe
        rw [repr_aux i _ 0 (m + 1 + m) (by omega) (by omega) 0 ((m : K) + 1)]
        · simp only [show ¬ m + 2 ≤ m + 1 by omega, and_false, ite_false]
          simp
        · apply Subtype.ext
          rw [hcoe, Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul,
            coe_basis_eq_cos (j := ⟨m + 1 + m, _⟩) (by simp)]
          simp
    rw [key, rotXMatrix, Matrix.of_apply, ite_neg' (show ¬ l < j.val by omega),
      ite_neg' (show ¬ j.val = l by omega)]
    push_cast [cast_ladderRat]
    rw [show l - j.val = m + 1 by omega]
    congr 1
    · by_cases hc : i.val = l + (m + 2) ∧ m + 2 ≤ l
      · rw [ite_pos' hc, ite_pos' (by omega)]
        push_cast [cast_ladderRat]
        rfl
      · by_cases hc' : i.val = 2 * l + 1 - j.val
        · have hml : l = m + 1 := by omega
          subst hml
          rw [ite_neg' hc, ite_pos' hc', cast_ladderRat, ladderCoeff_self]
        · rw [ite_neg' hc, ite_neg' hc', Rat.cast_zero]
    · by_cases hc : i.val = l + m
      · rw [ite_pos' hc, ite_pos' (by omega)]
        have hmK : (l : K) = (j.val : K) + m + 1 := by
          have h' : ((l : ℕ) : K) = ((j.val + (m + 1) : ℕ) : K) := congrArg _ hm
          rw [h']
          push_cast
          ring
        push_cast
        linear_combination -hmK
      · rw [ite_neg' hc, ite_neg' (by omega), Rat.cast_zero]

/-- The matrix of rotations about the `x`-axis in the basis of solid harmonics. -/
theorem ofLieModule_soX :
    LieMatrixRep.ofLieModule (L := so (Fin 3) K) (basis K l) (soX K) =
      (rotXMatrix l).map (Rat.cast : ℚ → K) := by
  ext i j
  rw [LieMatrixRep.ofLieModule_apply, repr_lie_soX, Matrix.map_apply]

end Action


end SO3Rep

namespace SO3Rep

section Sl2

variable {K : Type*} [Field K] [CharZero K]

/-- The coordinates of a skew-symmetric matrix in the ordered basis of rotations about the `x`, `y`,
and `z` axes. -/
noncomputable def soCoordinates : so (Fin 3) K ≃ₗ[K] (Fin 3 → K) where
  toFun A := ![A.val 2 1, A.val 0 2, A.val 1 0]
  invFun x := x 0 • soX K + x 1 • soY K + x 2 • soZ K
  left_inv A := by
    have hA := (mem_so _ _ A.val).mp A.property
    have hc (a b : Fin 3) : A.val b a = -A.val a b := by
      simpa using congrFun (congrFun hA a) b
    have hd (a : Fin 3) : A.val a a = 0 := by
      have := hc a a
      have h2 : (2 : K) * A.val a a = 0 := by linear_combination this
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    apply Subtype.ext
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [soX, soY, soZ, rotX, rotY, rotZ, hd, hc 0 1, hc 1 2, hc 0 2]
  right_inv x := by
    ext a
    fin_cases a <;> simp [soX, soY, soZ, rotX, rotY, rotZ]
  map_add' A B := by
    ext a
    fin_cases a <;> rfl
  map_smul' c A := by
    ext a
    fin_cases a <;> rfl

/-- The basis of so(3) consisting of the rotations about the `x`, `y`, and `z` axes. -/
noncomputable def soBasis : Basis (Fin 3) K (so (Fin 3) K) := Basis.ofEquivFun soCoordinates

theorem soBasis_apply (a : Fin 3) :
    soBasis a = ![soX K, soY K, soZ K] a := by
  rw [soBasis, Basis.coe_ofEquivFun]
  fin_cases a <;> simp [soCoordinates]

theorem soBasis_zero : soBasis (K := K) 0 = soX K := soBasis_apply 0
theorem soBasis_one : soBasis (K := K) 1 = soY K := soBasis_apply 1
theorem soBasis_two : soBasis (K := K) 2 = soZ K := soBasis_apply 2

variable (i : K) (hi : i * i = -1)

/-- The identification of so(3) with split sl₂ over a field containing a square root of minus
one, from the cyclic bracket basis. -/
noncomputable def soEquivSl2 : so (Fin 3) K ≃ₗ⁅K⁆ sl (Fin 2) K :=
  crossBasisEquivSl2 soBasis (by rw [soBasis_zero, soBasis_one, soBasis_two, lie_soX_soY])
    (by rw [soBasis_one, soBasis_two, soBasis_zero, lie_soY_soZ])
    (by rw [soBasis_two, soBasis_zero, soBasis_one, lie_soZ_soX]) i hi

theorem soEquivSl2_symm_apply (A : sl (Fin 2) K) :
    (soEquivSl2 i hi).symm A =
      (i * (A.val 0 1 + A.val 1 0)) • soX K + (A.val 1 0 - A.val 0 1) • soY K +
        (2 * i * A.val 0 0) • soZ K := by
  have h : (soEquivSl2 i hi).symm A =
      soBasis.equivFun.symm ((crossCoordinatesEquivSl2 i hi).symm A) := rfl
  rw [h, Basis.equivFun_symm_apply, Fin.sum_univ_three, crossCoordinatesEquivSl2_symm_apply,
    soBasis_zero, soBasis_one, soBasis_two]
  simp

theorem soEquivSl2_symm_e :
    ((soEquivSl2 i hi).symm (Sl2.e K)).val = i • rotX K - rotY K := by
  rw [soEquivSl2_symm_apply]
  simp [Sl2.e, soX, soY, soZ, sub_eq_add_neg]

theorem soEquivSl2_symm_h :
    ((soEquivSl2 i hi).symm (Sl2.h K)).val = (2 * i) • rotZ K := by
  rw [soEquivSl2_symm_apply]
  simp [Sl2.h, soX, soY, soZ]

omit [CharZero K] in
private theorem C_sq_eq (hi : i * i = -1) : (C i * C i : MvPolynomial (Fin 3) K) = -1 := by
  rw [← map_mul, hi, map_neg, map_one]

/-- The polynomial `x + iy`. -/
noncomputable def nullLinear : MvPolynomial (Fin 3) K := X 0 + C i * X 1

omit [CharZero K] in
theorem isHomogeneous_nullLinear : (nullLinear i).IsHomogeneous 1 :=
  (isHomogeneous_X K 0).add ((isHomogeneous_X K 1).C_mul i)

omit [CharZero K] in
theorem pderiv_nullLinear :
    pderiv 0 (nullLinear i) = 1 ∧ pderiv 1 (nullLinear i) = C i ∧ pderiv 2 (nullLinear i) = 0 := by
  simp [nullLinear]

omit [CharZero K] in
include hi in
theorem laplacian_nullLinear_pow (l : ℕ) : laplacian (nullLinear i ^ l) = 0 := by
  obtain ⟨h0, h1, h2⟩ := pderiv_nullLinear i
  induction l with
  | zero =>
    rw [pow_zero, laplacian_apply]
    simp
  | succ l ih =>
    rw [pow_succ, laplacian_mul, ih, zero_mul, zero_add, laplacian_apply, Fin.sum_univ_three,
      Fin.sum_univ_three, h0, h1, h2]
    simp only [pderiv_pow, h0, h1, h2, pderiv_C, map_zero, mul_zero, add_zero]
    rw [show pderiv 0 (1 : MvPolynomial (Fin 3) K) = 0 from pderiv_C]
    linear_combination (2 * (l : MvPolynomial (Fin 3) K) * nullLinear i ^ (l - 1)) * C_sq_eq i hi

omit [CharZero K] in
include hi in
theorem nullLinear_pow_mem (l : ℕ) : nullLinear i ^ l ∈ harmonicSubmodule K l := by
  refine ⟨?_, laplacian_nullLinear_pow i hi l⟩
  simpa using (isHomogeneous_nullLinear i).pow l

omit [CharZero K] in
include hi in
theorem vectorField_e_nullLinear :
    vectorField (i • rotX K - rotY K) (nullLinear i) = 0 := by
  obtain ⟨h0, h1, h2⟩ := pderiv_nullLinear i
  rw [sub_eq_add_neg, ← neg_one_smul K (rotY K), vectorField_add, vectorField_smul,
    vectorField_smul, Derivation.add_apply, Derivation.smul_apply, Derivation.smul_apply,
    vectorField_rotX, vectorField_rotY, h0, h1, h2]
  simp only [smul_eq_C_mul, map_neg, map_one]
  linear_combination X 2 * C_sq_eq i hi

omit [CharZero K] in
include hi in
theorem vectorField_h_nullLinear :
    vectorField ((2 * i) • rotZ K) (nullLinear i) = 2 * nullLinear i := by
  obtain ⟨h0, h1, -⟩ := pderiv_nullLinear i
  rw [vectorField_smul, Derivation.smul_apply, vectorField_rotZ, h0, h1]
  simp only [smul_eq_C_mul, map_mul, map_ofNat, nullLinear]
  linear_combination (-2 * X 0) * C_sq_eq i hi

variable (l : ℕ)

/-- The highest weight vector `(x + iy)^l`. -/
noncomputable def highestHarmonic : SO3Rep K l := ⟨nullLinear i ^ l, nullLinear_pow_mem i hi l⟩

theorem highestHarmonic_ne_zero : highestHarmonic i hi l ≠ 0 := by
  intro h
  have h' := congrArg Subtype.val h
  change nullLinear i ^ l = 0 at h'
  have hne : nullLinear i ≠ 0 := by
    intro hz
    have := congrArg (eval ![(1 : K), 0, 0]) hz
    simp [nullLinear] at this
  exact pow_ne_zero l hne h'

/-- The action of split sl₂ on harmonic polynomials through the identification with so(3). -/
noncomputable def sl2Hom : sl (Fin 2) K →ₗ⁅K⁆ Module.End K (SO3Rep K l) :=
  (harmonicLieHom K l).comp (soEquivSl2 i hi).symm.toLieHom

/-- Harmonic polynomials of degree `l` with split sl₂ acting through the identification with
so(3). -/
@[nolint unusedArguments]
def AsSl2 (i : K) (_hi : i * i = -1) (l : ℕ) := SO3Rep K l

noncomputable instance : AddCommGroup (AsSl2 i hi l) := inferInstanceAs (AddCommGroup (SO3Rep K l))

noncomputable instance : Module K (AsSl2 i hi l) := inferInstanceAs (Module K (SO3Rep K l))

instance : FiniteDimensional K (AsSl2 i hi l) := inferInstanceAs (FiniteDimensional K (SO3Rep K l))

/-- The action of split sl₂ on the sl₂ model of harmonic polynomials. -/
noncomputable def sl2Hom' : sl (Fin 2) K →ₗ⁅K⁆ Module.End K (AsSl2 i hi l) := sl2Hom i hi l

noncomputable instance : LieRingModule (sl (Fin 2) K) (AsSl2 i hi l) :=
  LieRingModule.compLieHom (AsSl2 i hi l) (sl2Hom' i hi l)

noncomputable instance : LieModule K (sl (Fin 2) K) (AsSl2 i hi l) :=
  LieModule.compLieHom (AsSl2 i hi l) (sl2Hom' i hi l)

/-- The identity map from harmonic polynomials to their sl₂ model. -/
noncomputable def toAsSl2 : SO3Rep K l ≃ₗ[K] AsSl2 i hi l := LinearEquiv.refl K _

theorem lie_toAsSl2 (x : so (Fin 3) K) (p : SO3Rep K l) :
    ⁅soEquivSl2 i hi x, toAsSl2 i hi l p⁆ = toAsSl2 i hi l ⁅x, p⁆ := by
  change sl2Hom i hi l (soEquivSl2 i hi x) p = ⁅x, p⁆
  rw [sl2Hom, LieHom.comp_apply, LieEquiv.coe_toLieHom, LieEquiv.symm_apply_apply]
  rfl

theorem hasPrimitiveVectorWith_highestHarmonic :
    (Sl2.isSl2Triple K).HasPrimitiveVectorWith (toAsSl2 i hi l (highestHarmonic i hi l))
      ((2 * l : ℕ) : K) := by
  refine ⟨highestHarmonic_ne_zero i hi l, ?_, ?_⟩
  · apply Subtype.ext
    change vectorField ((soEquivSl2 i hi).symm (Sl2.h K)).val (nullLinear i ^ l) =
      ((2 * l : ℕ) : K) • nullLinear i ^ l
    rw [soEquivSl2_symm_h, Derivation.leibniz_pow, vectorField_h_nullLinear i hi]
    simp only [nsmul_eq_mul, smul_eq_mul, smul_eq_C_mul, map_natCast]
    rcases l with _ | l
    · simp
    · simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring
  · apply Subtype.ext
    change vectorField ((soEquivSl2 i hi).symm (Sl2.e K)).val (nullLinear i ^ l) = 0
    rw [soEquivSl2_symm_e, Derivation.leibniz_pow, vectorField_e_nullLinear i hi, smul_zero,
      smul_zero]

/-- Harmonic polynomials of degree `l` are the highest-weight sl₂ module of highest weight
`2l`, through the identification of so(3) with sl₂. -/
noncomputable def equivV : Sl2.V K (2 * l) ≃ₗ⁅K, sl (Fin 2) K⁆ AsSl2 i hi l := by
  let φ := Sl2.primitiveLift (hasPrimitiveVectorWith_highestHarmonic i hi l)
  have _ : FiniteDimensional K (Sl2.V K (2 * l)) :=
    (Sl2.dividedPowerBasis K (2 * l)).finiteDimensional_of_finite
  have hinj : Function.Injective φ := Sl2.injective_primitiveLift _
  have hdim : finrank K (Sl2.V K (2 * l)) = finrank K (AsSl2 i hi l) := by
    rw [finrank_eq_card_basis (Sl2.dividedPowerBasis K (2 * l)), Fintype.card_fin]
    exact (finrank_eq K l).symm
  exact { LinearEquiv.ofBijective φ.toLinearMap ⟨hinj,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := φ.toLinearMap)).mp hinj⟩
      with map_lie' := φ.map_lie' }

include hi in
/-- The so(3) module of harmonic polynomials of degree `l` is irreducible over a field of
characteristic zero containing a square root of minus one. -/
theorem isIrreducible : LieModule.IsIrreducible K (so (Fin 3) K) (SO3Rep K l) := by
  have hV := Sl2.isIrreducible_highestWeight K (2 * l)
  have hA : LieModule.IsIrreducible K (sl (Fin 2) K) (AsSl2 i hi l) :=
    isIrreducible_of_lieModuleEquiv (equivV i hi l)
  have _ : Nontrivial (SO3Rep K l) := (LieModule.nontrivial_of_isIrreducible K (sl (Fin 2) K)
    (AsSl2 i hi l) : Nontrivial (AsSl2 i hi l))
  refine LieModule.IsIrreducible.mk fun N hN => ?_
  let N' : LieSubmodule K (sl (Fin 2) K) (AsSl2 i hi l) :=
    { N.toSubmodule with
      lie_mem := fun {y p} hp => by
        have h := N.lie_mem (x := (soEquivSl2 i hi).symm y) hp
        have h' := lie_toAsSl2 i hi l ((soEquivSl2 i hi).symm y) p
        rw [LieEquiv.apply_symm_apply] at h'
        change ⁅y, toAsSl2 i hi l p⁆ ∈ N.toSubmodule
        rw [h']
        exact h }
  have hN' : N' ≠ ⊥ := by
    intro hb
    apply hN
    rw [LieSubmodule.eq_bot_iff] at hb ⊢
    exact hb
  have htop := (IsSimpleOrder.eq_bot_or_eq_top N').resolve_left hN'
  rw [eq_top_iff]
  intro p _
  have hp : toAsSl2 i hi l p ∈ N' := htop ▸ LieSubmodule.mem_top _
  exact hp

end Sl2


end SO3Rep

namespace SO3Rep

section GroupLie

variable {K : Type*} [Field K] [CharZero K]

/-- The numerator `(1 + t²δ) 1 - 2t X + 2t² X²` of the Cayley transform `(1 - tX)(1 + tX)⁻¹` of a
skew-symmetric `3 × 3` matrix `X`, with `δ = X₁₀² + X₀₂² + X₂₁²`. -/
def cayleyNum (X : Matrix (Fin 3) (Fin 3) K) (t : K) : Matrix (Fin 3) (Fin 3) K :=
  (1 + t ^ 2 * (X 1 0 ^ 2 + X 0 2 ^ 2 + X 2 1 ^ 2)) • 1 - (2 * t) • X + (2 * t ^ 2) • (X * X)

theorem eq_of_transpose_eq_neg {X : Matrix (Fin 3) (Fin 3) K} (hX : Xᵀ = -X) :
    X = !![0, -X 1 0, X 0 2; X 1 0, 0, -X 2 1; -X 0 2, X 2 1, 0] := by
  have h (a b : Fin 3) : X b a = -X a b := by simpa using congrFun (congrFun hX a) b
  have hd (a : Fin 3) : X a a = 0 := by
    have := h a a
    have h2 : (2 : K) * X a a = 0 := by linear_combination this
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  ext a b
  fin_cases a <;> fin_cases b <;> simp [hd, h 0 1, h 1 2, h 0 2]

theorem cayleyNum_transpose_mul {X : Matrix (Fin 3) (Fin 3) K} (hX : Xᵀ = -X) (t : K) :
    (cayleyNum X t)ᵀ * cayleyNum X t =
      ((1 + t ^ 2 * (X 1 0 ^ 2 + X 0 2 ^ 2 + X 2 1 ^ 2)) ^ 2) • 1 := by
  have hXe := eq_of_transpose_eq_neg hX
  set a := X 2 1
  set b := X 0 2
  set c := X 1 0
  unfold cayleyNum
  rw [hXe]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply] <;> ring

theorem det_cayleyNum {X : Matrix (Fin 3) (Fin 3) K} (hX : Xᵀ = -X) (t : K) :
    (cayleyNum X t).det = (1 + t ^ 2 * (X 1 0 ^ 2 + X 0 2 ^ 2 + X 2 1 ^ 2)) ^ 3 := by
  have hXe := eq_of_transpose_eq_neg hX
  set a := X 2 1
  set b := X 0 2
  set c := X 1 0
  unfold cayleyNum
  rw [hXe, Matrix.det_fin_three]
  simp
  ring

/-- A subspace of harmonic polynomials that is invariant under the special orthogonal group over a
field of characteristic zero is invariant under its Lie algebra so(3): for a skew-symmetric `X`,
the Cayley transforms of `tX`, scaled by `(1 + t²δ)`, form a polynomial curve through the identity
with tangent `-2X` whose values lie in the subspace for all but at most two `t`. -/
theorem lie_mem_of_forall_representation_mem {l : ℕ} (W : Submodule K (SO3Rep K l))
    (hW : ∀ g : Matrix.specialOrthogonalGroup (Fin 3) K, ∀ v ∈ W, representation K l g v ∈ W)
    (A : so (Fin 3) K) {v : SO3Rep K l} (hv : v ∈ W) : ⁅A, v⁆ ∈ W := by
  have _ : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  set X := A.val with hXdef
  have hX : Xᵀ = -X := (mem_so _ _ X).mp A.property
  set δ := X 1 0 ^ 2 + X 0 2 ^ 2 + X 2 1 ^ 2 with hδ
  let W' := W.map (harmonicSubmodule K l).subtype
  have hvW' : (v : MvPolynomial (Fin 3) K) ∈ W' := Submodule.mem_map_of_mem hv
  have hfin : {t : K | 1 + t ^ 2 * δ = 0}.Finite := by
    have hq : (1 + Polynomial.C δ * Polynomial.X ^ 2 : Polynomial K) ≠ 0 := by
      intro h0
      have := congrArg (fun q => q.coeff 0) h0
      simp at this
    refine (Polynomial.finite_setOfPred_isRoot hq).subset fun t ht => ?_
    simp only [Set.mem_ofPred_eq] at ht ⊢
    simp [Polynomial.IsRoot, ht, mul_comm δ]
  have hcurve : vectorField ((-2 : K) • X) (v : MvPolynomial (Fin 3) K) ∈ W' := by
    refine vectorField_mem_of_curve W' ((-2 : K) • X)
      ((δ • (1 : Matrix (Fin 3) (Fin 3) K) + (2 : K) • (X * X)).map Polynomial.C) v
      (hfin.infinite_compl.mono fun t ht => ?_)
    simp only [Set.mem_compl_iff, Set.mem_ofPred_eq] at ht ⊢
    have hN : (1 : Matrix (Fin 3) (Fin 3) K) + t • (-2 : K) • X + t ^ 2 •
        ((δ • (1 : Matrix (Fin 3) (Fin 3) K) + (2 : K) • (X * X)).map Polynomial.C).map
          (Polynomial.eval t) = cayleyNum X t := by
      rw [Matrix.map_map]
      have : (Polynomial.eval t ∘ Polynomial.C : K → K) = id := by funext x; simp
      rw [this, Matrix.map_id, cayleyNum, ← hδ]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rw [hN]
    set u := 1 + t ^ 2 * δ with hu
    have hg : u⁻¹ • cayleyNum X t ∈ Matrix.specialOrthogonalGroup (Fin 3) K := by
      refine Matrix.mem_specialOrthogonalGroup_iff.mpr
        ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mpr ?_, ?_⟩
      · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, cayleyNum_transpose_mul hX,
          ← hδ, smul_smul, smul_smul, ← hu]
        field_simp
        simp
      · rw [Matrix.det_smul, det_cayleyNum hX, ← hδ, ← hu, Fintype.card_fin]
        field_simp
    have hmem := hW ⟨_, hg⟩ v hv
    have hc : cayleyNum X t = (u • (1 : Matrix (Fin 3) (Fin 3) K)) * (u⁻¹ • cayleyNum X t) := by
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ht, one_smul]
    rw [hc, linearSubst_mul, AlgHom.comp_apply,
      linearSubst_smul_one_of_isHomogeneous (isHomogeneous_linearSubst (v.property.1) _)]
    exact W'.smul_mem _ (Submodule.mem_map_of_mem hmem)
  have hA : ((⁅A, v⁆ : SO3Rep K l) : MvPolynomial (Fin 3) K) =
      (-(1 / 2 : K)) • vectorField ((-2 : K) • X) (v : MvPolynomial (Fin 3) K) := by
    rw [coe_lie, vectorField_smul, Derivation.smul_apply, smul_smul]
    norm_num
    rfl
  obtain ⟨w, hw, hw'⟩ := (W'.smul_mem (-(1 / 2 : K)) hcurve)
  rw [← hA] at hw'
  rwa [← Subtype.ext hw']
end GroupLie

end SO3Rep

end OpenTanuki.RepresentationTheory
