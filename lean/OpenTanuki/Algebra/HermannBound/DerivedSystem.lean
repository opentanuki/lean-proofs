import OpenTanuki.Algebra.HermannBound.LinearChange
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Division in one variable and the derived system of Hermann's method

Throughout, polynomials in `X₀, ..., X_n` over a field `F` are viewed, through Mathlib's
`MvPolynomial.finSuccEquiv`, as polynomials in `X₀` with coefficients in `F[X₁, ..., X_n]`. The
degree in `X₀` of a polynomial is at most its total degree, and the coefficient of each power of
`X₀` has total degree at most that of the polynomial.

The first part provides the two facts about degrees that Hermann's method uses. Division with
remainder by a polynomial `δ` is available when the leading coefficient of `δ` in `X₀` is a unit,
and the remainder then has degree in `X₀` less than that of `δ`. A determinant of size `r` whose
entries have total degree at most `d` has total degree at most `rd`.

The second part reduces the number of variables. Let `A` be a matrix with `m` rows and `b` a
vector, with entries in `F[X₀, ..., X_n]` of total degree at most `d`, and let `t ≥ 1`. Write the
unknowns as `y_j = ∑_{l < t} y_{j,l} X₀^l` with new unknowns `y_{j,l}` in `F[X₁, ..., X_n]`, and
compare the coefficients of `X₀^k` for `k < t + d` on both sides of `A y = b`. This gives the
derived system, with `m (t + d)` equations, whose entries are coefficients of the entries of `A`
and `b` and so have total degree at most `d`. A solution of `A y = b` of degree less than `t` in
`X₀` gives a solution of the derived system, and every solution of the derived system gives a
solution of `A y = b` of total degree at most `t` plus the largest total degree of the `y_{j,l}`.
This is the construction (3.3)-(3.5) of M. Aschenbrenner, *Ideal membership in polynomial rings
over the integers*, J. Amer. Math. Soc. 17 (2004), 407-441, §3.
-/

namespace OpenTanuki.Hermann

open MvPolynomial Matrix

variable {F : Type*} [Field F] {n : ℕ}

local notation "Φ" => MvPolynomial.finSuccEquiv F n

/-- A polynomial in `X₁, ..., X_n`, viewed as a polynomial in `X₀`, is constant. -/
theorem finSuccEquiv_rename_succ (c : MvPolynomial (Fin n) F) :
    Φ (rename Fin.succ c) = Polynomial.C c := by
  induction c using MvPolynomial.induction_on with
  | C a => rw [rename_C, finSuccEquiv_C_eq]
  | add p q hp hq => rw [map_add, map_add, hp, hq, Polynomial.C_add]
  | mul_X p j hp => rw [map_mul, map_mul, hp, rename_X, finSuccEquiv_X_succ, Polynomial.C_mul]

/-- The constant polynomial `c` in `X₀` is the polynomial `c` in `X₁, ..., X_n`. -/
theorem finSuccEquiv_symm_C (c : MvPolynomial (Fin n) F) :
    (Φ).symm (Polynomial.C c) = rename Fin.succ c := by
  rw [AlgEquiv.symm_apply_eq, finSuccEquiv_rename_succ]

/-- The variable of the polynomial ring in `X₀` is `X₀`. -/
theorem finSuccEquiv_symm_X :
    (Φ).symm Polynomial.X = (X 0 : MvPolynomial (Fin (n + 1)) F) := by
  rw [AlgEquiv.symm_apply_eq, finSuccEquiv_X_zero]

/-- The degree in `X₀` is at most the total degree. -/
theorem natDegree_finSuccEquiv_le (p : MvPolynomial (Fin (n + 1)) F) :
    (Φ p).natDegree ≤ p.totalDegree := by
  rw [natDegree_finSuccEquiv]; exact degreeOf_le_totalDegree _ 0

/-- The coefficient of each power of `X₀` has total degree at most that of the polynomial. -/
theorem totalDegree_coeff_finSuccEquiv_le (p : MvPolynomial (Fin (n + 1)) F) (k : ℕ) :
    ((Φ p).coeff k).totalDegree ≤ p.totalDegree := by
  by_cases h : (Φ p).coeff k = 0
  · rw [h, totalDegree_zero]; exact Nat.zero_le _
  · have := totalDegree_coeff_finSuccEquiv_add_le p k h
    omega

/-- Division with remainder by a polynomial `δ` whose leading coefficient in `X₀` is a unit: every
`y` equals `q δ + ρ` with `ρ` of smaller degree in `X₀` than `δ`. -/
theorem exists_eq_mul_add_degree_lt (δ y : MvPolynomial (Fin (n + 1)) F)
    (hδ : IsUnit (Φ δ).leadingCoeff) :
    ∃ q ρ, y = q * δ + ρ ∧ (Φ ρ).degree < (Φ δ).degree := by
  obtain ⟨u, hu⟩ := hδ
  set m := Polynomial.C (↑u⁻¹ : MvPolynomial (Fin n) F) * Φ δ with hm
  have hmonic : m.Monic :=
    Polynomial.monic_C_mul_of_mul_leadingCoeff_eq_one (by rw [← hu, Units.inv_mul])
  have hdeg : m.degree = (Φ δ).degree := by
    rw [hm, Polynomial.degree_C_mul (Units.ne_zero _)]
  refine ⟨(Φ).symm (Polynomial.C (↑u⁻¹ : MvPolynomial (Fin n) F) * (Φ y /ₘ m)),
    (Φ).symm (Φ y %ₘ m), ?_, ?_⟩
  · apply (Φ).injective
    rw [map_add, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
    conv_lhs => rw [← Polynomial.modByMonic_add_div (Φ y) m]
    rw [hm]; ring
  · rw [AlgEquiv.apply_symm_apply, ← hdeg]
    exact Polynomial.degree_modByMonic_lt _ hmonic

/-- A determinant of size `r` whose entries have total degree at most `d` has total degree at
most `rd`. -/
theorem totalDegree_det_le {r : ℕ} (M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) F))
    {d : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ d) : M.det.totalDegree ≤ r * d := by
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro σ _
  refine (totalDegree_mul _ _).trans ?_
  have h1 : ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin n) F).totalDegree = 0 := by
    rw [← map_intCast (C : F →+* MvPolynomial (Fin n) F), totalDegree_C]
  rw [h1, zero_add]
  refine (totalDegree_finsetProd _ _).trans ?_
  calc ∑ i, (M (σ i) i).totalDegree ≤ ∑ _i : Fin r, d := Finset.sum_le_sum fun i _ => hM _ _
    _ = r * d := by simp

section Derived

variable {ι κ : Type*}

/-- The coefficient matrix of the derived system. Its rows are pairs `(i, k)` with `k < t + d`,
its columns are pairs `(j, l)` with `l < t`, and its entry is the coefficient of `X₀^k` in
`A i j * X₀^l`. -/
noncomputable def derivedMatrix (A : Matrix ι κ (MvPolynomial (Fin (n + 1)) F)) (t d : ℕ) :
    Matrix (ι × Fin (t + d)) (κ × Fin t) (MvPolynomial (Fin n) F) :=
  Matrix.of fun ik jl => (Φ (A ik.1 jl.1) * Polynomial.X ^ (jl.2 : ℕ)).coeff ik.2

/-- The right-hand side of the derived system: the entry at `(i, k)` is the coefficient of `X₀^k`
in `b i`. -/
noncomputable def derivedVector (b : ι → MvPolynomial (Fin (n + 1)) F) (t d : ℕ) :
    ι × Fin (t + d) → MvPolynomial (Fin n) F :=
  fun ik => (Φ (b ik.1)).coeff ik.2

/-- The vector whose entry `j` is the polynomial `∑_{l < t} y (j, l) X₀^l`. -/
noncomputable def liftSolution {t : ℕ} (y : κ × Fin t → MvPolynomial (Fin n) F) :
    κ → MvPolynomial (Fin (n + 1)) F :=
  fun j => (Φ).symm (∑ l : Fin t, Polynomial.C (y (j, l)) * Polynomial.X ^ (l : ℕ))

/-- The coefficient of `X₀^k` in an entry of `A y`, for `y` given by its coefficients in `X₀`. -/
theorem coeff_mulVec_liftSolution [Fintype κ] (A : Matrix ι κ (MvPolynomial (Fin (n + 1)) F))
    {t : ℕ} (y : κ × Fin t → MvPolynomial (Fin n) F) (i : ι) (k : ℕ) :
    (Φ ((A *ᵥ liftSolution y) i)).coeff k =
      ∑ jl : κ × Fin t, (Φ (A i jl.1) * Polynomial.X ^ (jl.2 : ℕ)).coeff k * y jl := by
  simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, liftSolution,
    AlgEquiv.apply_symm_apply, Finset.mul_sum, Polynomial.finsetSum_coeff,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => ?_
  rw [mul_left_comm, Polynomial.coeff_C_mul, mul_comm]

/-- The coefficients of a solution of `A y = b` of degree less than `t` in `X₀` solve the derived
system. -/
theorem derivedMatrix_mulVec_eq [Fintype κ] (A : Matrix ι κ (MvPolynomial (Fin (n + 1)) F))
    (b : ι → MvPolynomial (Fin (n + 1)) F) {t d : ℕ} (Y : κ → MvPolynomial (Fin (n + 1)) F)
    (hY : A *ᵥ Y = b) (hdeg : ∀ j, (Φ (Y j)).natDegree < t) :
    derivedMatrix A t d *ᵥ (fun jl => (Φ (Y jl.1)).coeff jl.2) = derivedVector b t d := by
  have hlift : liftSolution (fun jl : κ × Fin t => (Φ (Y jl.1)).coeff jl.2) = Y := by
    funext j
    simp only [liftSolution]
    rw [AlgEquiv.symm_apply_eq]
    conv_rhs => rw [Polynomial.as_sum_range' (Φ (Y j)) t (hdeg j)]
    rw [← Fin.sum_univ_eq_sum_range (fun l => Polynomial.monomial l ((Φ (Y j)).coeff l)) t]
    simp [Polynomial.C_mul_X_pow_eq_monomial]
  funext ik
  have h := coeff_mulVec_liftSolution A (fun jl : κ × Fin t => (Φ (Y jl.1)).coeff jl.2) ik.1 ik.2
  rw [hlift, hY] at h
  simp only [Matrix.mulVec, dotProduct, derivedMatrix, Matrix.of_apply, derivedVector]
  rw [h]

/-- A solution of the derived system gives a solution of `A y = b`, provided `t ≥ 1` and the
entries of `A` and `b` have total degree at most `d`. -/
theorem mulVec_liftSolution_eq [Fintype κ] (A : Matrix ι κ (MvPolynomial (Fin (n + 1)) F))
    (b : ι → MvPolynomial (Fin (n + 1)) F) {t d : ℕ} (ht : 1 ≤ t)
    (hA : ∀ i j, (A i j).totalDegree ≤ d) (hb : ∀ i, (b i).totalDegree ≤ d)
    (y : κ × Fin t → MvPolynomial (Fin n) F)
    (hy : derivedMatrix A t d *ᵥ y = derivedVector b t d) :
    A *ᵥ liftSolution y = b := by
  funext i
  apply (Φ).injective
  refine Polynomial.ext fun k => ?_
  rw [coeff_mulVec_liftSolution]
  by_cases hk : k < t + d
  · have h := congrFun hy (i, ⟨k, hk⟩)
    simpa [Matrix.mulVec, dotProduct, derivedMatrix, derivedVector] using h
  · have hb' : (Φ (b i)).coeff k = 0 := by
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      have := natDegree_finSuccEquiv_le (b i)
      have := hb i
      omega
    rw [hb']
    apply Finset.sum_eq_zero
    intro jl _
    rw [Polynomial.coeff_mul_X_pow']
    split_ifs with hl
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt, zero_mul]
      have := natDegree_finSuccEquiv_le (A i jl.1)
      have := hA i jl.1
      have := jl.2.isLt
      omega
    · rw [zero_mul]

/-- The entries of the derived matrix have total degree at most `d`. -/
theorem totalDegree_derivedMatrix_le (A : Matrix ι κ (MvPolynomial (Fin (n + 1)) F))
    {t d : ℕ} (hA : ∀ i j, (A i j).totalDegree ≤ d) (ik : ι × Fin (t + d)) (jl : κ × Fin t) :
    (derivedMatrix A t d ik jl).totalDegree ≤ d := by
  simp only [derivedMatrix, Matrix.of_apply, Polynomial.coeff_mul_X_pow']
  split_ifs
  · exact (totalDegree_coeff_finSuccEquiv_le _ _).trans (hA _ _)
  · simp

/-- The entries of the derived right-hand side have total degree at most `d`. -/
theorem totalDegree_derivedVector_le (b : ι → MvPolynomial (Fin (n + 1)) F) {t d : ℕ}
    (hb : ∀ i, (b i).totalDegree ≤ d) (ik : ι × Fin (t + d)) :
    (derivedVector b t d ik).totalDegree ≤ d :=
  (totalDegree_coeff_finSuccEquiv_le _ _).trans (hb _)

/-- If the coefficients `y (j, l)` have total degree at most `a`, then the polynomials
`∑_{l < t} y (j, l) X₀^l` have total degree at most `a + t`. -/
theorem totalDegree_liftSolution_le {t : ℕ} (y : κ × Fin t → MvPolynomial (Fin n) F) {a : ℕ}
    (hy : ∀ jl, (y jl).totalDegree ≤ a) (j : κ) :
    (liftSolution y j).totalDegree ≤ a + t := by
  simp only [liftSolution, map_sum, map_mul, map_pow, finSuccEquiv_symm_C, finSuccEquiv_symm_X]
  apply totalDegree_finsetSum_le
  intro l _
  refine (totalDegree_mul _ _).trans ?_
  have h1 := (totalDegree_rename_le Fin.succ (y (j, l))).trans (hy (j, l))
  have h2 : ((X 0 : MvPolynomial (Fin (n + 1)) F) ^ (l : ℕ)).totalDegree ≤ l := by
    rw [totalDegree_X_pow]
  have := l.isLt
  omega

end Derived

end OpenTanuki.Hermann
