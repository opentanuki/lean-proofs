import OpenTanuki.Algebra.HermannBound.Minors
import OpenTanuki.Algebra.HermannBound.DerivedSystem
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Nullstellensatz

/-!
# Hermann's degree bound for linear systems over polynomial rings

Let `F` be a field, and let `A` be a matrix with `m` rows and `b` a vector of length `m`, with
entries in `F[X₁, ..., X_N]` of total degree at most `d`. Hermann's theorem says that if `A y = b`
has a solution with entries in `F[X₁, ..., X_N]`, then it has one whose entries have total degree
at most `(2md)^{2^N}`. The bound depends neither on the number of unknowns nor on the field. This
module proves the theorem in the form of M. Aschenbrenner, *Ideal membership in polynomial rings
over the integers*, J. Amer. Math. Soc. 17 (2004), 407-441, §3, Theorem 3.4. The theorem goes
back to G. Hermann, *Die Frage der endlich vielen Schritte in der Theorie der Polynomideale*,
Math. Ann. 95 (1926), 736-788, and A. Seidenberg, *Constructions in algebra*, Trans. Amer. Math.
Soc. 197 (1974), 273-313. Total degrees are those of Mathlib, so the zero polynomial has total
degree `0`.

The proof is an induction on `N` with the recursive bound `hermannBound`, where
`hermannBound 0 d m = 0` and `hermannBound (N + 1) d m = hermannBound N d (m (m + 1) d) + md`.
Suppose first that `F` is infinite. In the inductive step, choose a maximal nonzero minor `δ` of
`A`, of size `r ≤ m`, and apply a shear of the variables after which `δ` has a unit leading
coefficient in `X₀`. If `δ` is then a nonzero constant, Cramer's rule gives a solution of total
degree at most `rd`. Otherwise, division by `δ` in `X₀` and the adjugate step give a solution of
degree less than `rd ≤ md` in `X₀`. Comparing the coefficients of the powers of `X₀` turns
`A y = b` into a solvable system over `F[X₁, ..., X_{N-1}]` with `m (m + 1) d` equations whose
entries have total degree at most `d`. The induction hypothesis solves it, and the solution lifts
back with total degree raised by at most `md`.

The recursion satisfies `hermannBound N d m + d ≤ ((m + 1) d)^{2^N}`, which gives the bound
`(2md)^{2^N}` for `m ≥ 1`. For one equation `f₁ y₁ + ... + f_s y_s = 1` it gives certificates
`1 = g₁ f₁ + ... + g_s f_s` with `deg gᵢ + deg fᵢ ≤ (2d)^{2^N}`.

An arbitrary field `F` reduces to its algebraic closure `K`, which is infinite. Choose an
`F`-linear map `π : K → F` with `π 1 = 1` and apply it to every coefficient of a solution over
`K`. Since `A` and `b` have coefficients in `F`, the result is a solution over `F`, and its total
degrees are no larger. Aschenbrenner uses the field `F(T)` for the same purpose.

## Main results

* `OpenTanuki.Hermann.exists_solution_totalDegree_le`: Hermann's theorem with the bound
  `(2md)^{2^N}`, over every field.
* `OpenTanuki.Hermann.exists_solution_totalDegree_le_hermannBound`: the same with the recursive
  bound.
* `OpenTanuki.Hermann.hermannBound_add_le` and `OpenTanuki.Hermann.hermannBound_le`: the closed
  forms of the recursion.
* `OpenTanuki.Hermann.exists_certificate_totalDegree_le`: certificates of the unit ideal with
  `deg gᵢ + deg fᵢ ≤ (2d)^{2^N}`.
* `OpenTanuki.Hermann.exists_certificate_of_forall_exists_ne_zero`: the same for polynomials
  without a common zero over an algebraically closed extension, by the Nullstellensatz.
-/

namespace OpenTanuki.Hermann

open MvPolynomial Matrix

universe u v w

section Reduction

variable {F : Type*} [Field F] {n : ℕ}

local notation "Φ" => MvPolynomial.finSuccEquiv F n

/-- Cramer's rule applied to a matrix and a vector whose entries have total degree at most `d`
gives entries of total degree at most `rd`, where `r` is the size of the matrix. -/
theorem totalDegree_cramer_le {r : ℕ} (M : Matrix (Fin r) (Fin r) (MvPolynomial (Fin n) F))
    (v : Fin r → MvPolynomial (Fin n) F) {d : ℕ} (hM : ∀ i j, (M i j).totalDegree ≤ d)
    (hv : ∀ i, (v i).totalDegree ≤ d) (t : Fin r) : (cramer M v t).totalDegree ≤ r * d := by
  rw [cramer_apply]
  apply totalDegree_det_le
  intro i j
  rw [updateCol_apply]
  split_ifs
  · exact hv i
  · exact hM i j

/-- The inductive step of Hermann's method, up to the reduction to fewer variables. Let `A y = b`
be solvable, with entries of total degree at most `d`, and let `δ = det A_{I,J}` be a maximal
nonzero minor of size `r` whose leading coefficient in `X₀` is a unit. Then `A y = b` has a
solution of total degree at most `rd`, or `rd ≥ 1` and `A y = b` has a solution of degree less
than `rd` in `X₀`. -/
theorem exists_solution_reduction {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    (A : Matrix ι κ (MvPolynomial (Fin (n + 1)) F)) (b : ι → MvPolynomial (Fin (n + 1)) F)
    {d : ℕ} (hA : ∀ i j, (A i j).totalDegree ≤ d) (hb : ∀ i, (b i).totalDegree ≤ d)
    (y₀ : κ → MvPolynomial (Fin (n + 1)) F) (hy₀ : A *ᵥ y₀ = b) {r : ℕ} (I : Fin r → ι)
    (J : Fin r → κ) (hδ : (A.submatrix I J).det ≠ 0)
    (hmax : ∀ (I' : Fin (r + 1) → ι) (J' : Fin (r + 1) → κ), (A.submatrix I' J').det = 0)
    (hlead : IsUnit (Φ (A.submatrix I J).det).leadingCoeff) :
    ∃ y, A *ᵥ y = b ∧ ((∀ j, (y j).totalDegree ≤ r * d) ∨
      (1 ≤ r * d ∧ ∀ j, (Φ (y j)).natDegree < r * d)) := by
  set δ := (A.submatrix I J).det with hδdef
  choose q ρ hqρ hρdeg using fun k => exists_eq_mul_add_degree_lt δ (y₀ k) hlead
  obtain ⟨y, hyb, hyρ, hyJ⟩ := exists_solution_reduced A b I J hδ hmax y₀ hy₀ q ρ hqρ
  refine ⟨y, hyb, ?_⟩
  have hcb : ∀ t, (cramer (A.submatrix I J) (fun s => b (I s)) t).totalDegree ≤ r * d :=
    totalDegree_cramer_le _ _ (fun _ _ => hA _ _) (fun _ => hb _)
  have hcA : ∀ k t, (cramer (A.submatrix I J) (fun s => A (I s) k) t).totalDegree ≤ r * d :=
    fun k => totalDegree_cramer_le _ _ (fun _ _ => hA _ _) (fun _ => hA _ _)
  have hδdeg : δ.totalDegree ≤ r * d := totalDegree_det_le _ (fun _ _ => hA _ _)
  have hΦδ : Φ δ ≠ 0 := by simpa using hδ
  by_cases he : (Φ δ).natDegree = 0
  · left
    have hρ0 : ∀ k, ρ k = 0 := by
      intro k
      by_contra h0
      have h0' : Φ (ρ k) ≠ 0 := by simpa using h0
      have := Polynomial.natDegree_lt_natDegree h0' (hρdeg k)
      omega
    intro j
    by_cases hj : j ∈ Set.range J
    · obtain ⟨t, rfl⟩ := hj
      have h := hyJ t
      simp only [hρ0, mul_zero, Finset.sum_const_zero, sub_zero] at h
      by_cases hy0 : y (J t) = 0
      · rw [hy0, totalDegree_zero]; exact Nat.zero_le _
      · have h1 := totalDegree_mul_of_isDomain hδ hy0
        rw [h] at h1
        have := hcb t
        omega
    · rw [hyρ j hj, hρ0, totalDegree_zero]; exact Nat.zero_le _
  · right
    have he1 : 1 ≤ (Φ δ).natDegree := Nat.one_le_iff_ne_zero.mpr he
    have herd : (Φ δ).natDegree ≤ r * d := (natDegree_finSuccEquiv_le δ).trans hδdeg
    have hρnat : ∀ k, (Φ (ρ k)).natDegree < (Φ δ).natDegree := by
      intro k
      by_cases h0 : Φ (ρ k) = 0
      · rw [h0, Polynomial.natDegree_zero]; omega
      · exact Polynomial.natDegree_lt_natDegree h0 (hρdeg k)
    refine ⟨le_trans he1 herd, fun j => ?_⟩
    by_cases hj : j ∈ Set.range J
    · obtain ⟨t, rfl⟩ := hj
      have h := congrArg Φ (hyJ t)
      rw [map_mul, map_sub, map_sum] at h
      by_cases hy0 : Φ (y (J t)) = 0
      · rw [hy0, Polynomial.natDegree_zero]; omega
      · have hL : (Φ δ * Φ (y (J t))).natDegree = (Φ δ).natDegree + (Φ (y (J t))).natDegree :=
          Polynomial.natDegree_mul hΦδ hy0
        have hR : (Φ (cramer (A.submatrix I J) (fun s => b (I s)) t) -
            ∑ k ∈ (Finset.univ.image J)ᶜ,
              Φ (cramer (A.submatrix I J) (fun s => A (I s) k) t * ρ k)).natDegree ≤
            r * d + ((Φ δ).natDegree - 1) := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
          · exact (natDegree_finSuccEquiv_le _).trans ((hcb t).trans (Nat.le_add_right _ _))
          · apply Polynomial.natDegree_sum_le_of_forall_le
            intro k _
            rw [map_mul]
            refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add ?_ ?_)
            · exact (natDegree_finSuccEquiv_le _).trans (hcA k t)
            · have := hρnat k
              omega
        rw [h] at hL
        omega
    · rw [hyρ j hj]
      have := hρnat j
      omega

end Reduction

/-- The degree bound produced by Hermann's method, as a recursion on the number `N` of variables.
A solvable system of `m` equations in `N` variables whose entries have total degree at most `d`
has a solution of total degree at most `hermannBound N d m`. The reduction to `N - 1` variables
produces `m (m + 1) d` equations and raises degrees by at most `md`. -/
def hermannBound : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | N + 1, d, m => hermannBound N d (m * (m + 1) * d) + m * d

/-- Without variables the bound is `0`. -/
theorem hermannBound_zero_left (d m : ℕ) : hermannBound 0 d m = 0 := rfl

/-- The recursion step of `hermannBound`. -/
theorem hermannBound_succ (N d m : ℕ) :
    hermannBound (N + 1) d m = hermannBound N d (m * (m + 1) * d) + m * d := rfl

/-- Without equations the bound is `0`. -/
theorem hermannBound_zero_right (N d : ℕ) : hermannBound N d 0 = 0 := by
  induction N with
  | zero => rfl
  | succ N ih => simp [hermannBound_succ, ih]

/-- The closed form of the recursion: `hermannBound N d m + d ≤ ((m + 1) d)^{2^N}`. -/
theorem hermannBound_add_le (N d m : ℕ) : hermannBound N d m + d ≤ ((m + 1) * d) ^ 2 ^ N := by
  induction N generalizing m with
  | zero =>
    rw [hermannBound_zero_left, pow_zero, pow_one, zero_add]
    exact Nat.le_mul_of_pos_left d (Nat.succ_pos m)
  | succ N ih =>
    have h := ih (m * (m + 1) * d)
    rw [hermannBound_succ]
    have key : (m * (m + 1) * d + 1) * d + m * d ≤ ((m + 1) * d) ^ 2 := by
      have h1 : (m + 1) * d ≤ (m + 1) * (d * d) := Nat.mul_le_mul_left _ (Nat.le_mul_self d)
      calc (m * (m + 1) * d + 1) * d + m * d = m * (m + 1) * (d * d) + (m + 1) * d := by ring
        _ ≤ m * (m + 1) * (d * d) + (m + 1) * (d * d) := by omega
        _ = ((m + 1) * d) ^ 2 := by ring
    have hp : 2 ^ N ≠ 0 := pow_ne_zero _ two_ne_zero
    calc hermannBound N d (m * (m + 1) * d) + m * d + d
        = (hermannBound N d (m * (m + 1) * d) + d) + m * d := by ring
      _ ≤ ((m * (m + 1) * d + 1) * d) ^ 2 ^ N + m * d := Nat.add_le_add_right h _
      _ ≤ ((m * (m + 1) * d + 1) * d) ^ 2 ^ N + (m * d) ^ 2 ^ N :=
          Nat.add_le_add_left (Nat.le_self_pow hp _) _
      _ ≤ ((m * (m + 1) * d + 1) * d + m * d) ^ 2 ^ N :=
          pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) hp
      _ ≤ (((m + 1) * d) ^ 2) ^ 2 ^ N := Nat.pow_le_pow_left key _
      _ = ((m + 1) * d) ^ 2 ^ (N + 1) := by rw [← pow_mul, pow_succ']

/-- Aschenbrenner's closed form of the recursion: `hermannBound N d m ≤ (2md)^{2^N}`. -/
theorem hermannBound_le (N d m : ℕ) : hermannBound N d m ≤ (2 * m * d) ^ 2 ^ N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [hermannBound_zero_right]; exact Nat.zero_le _
  · calc hermannBound N d m ≤ hermannBound N d m + d := Nat.le_add_right _ _
      _ ≤ ((m + 1) * d) ^ 2 ^ N := hermannBound_add_le N d m
      _ ≤ (2 * m * d) ^ 2 ^ N := by
          apply Nat.pow_le_pow_left
          exact Nat.mul_le_mul_right d (show m + 1 ≤ 2 * m by omega)

section Infinite

variable {F : Type*} [Field F]

/-- Hermann's theorem with the recursive bound over an infinite field. -/
theorem exists_solution_totalDegree_le_of_infinite [Infinite F] {N : ℕ} {ι κ : Type u}
    [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ (MvPolynomial (Fin N) F)) (b : ι → MvPolynomial (Fin N) F) {d : ℕ}
    (hA : ∀ i j, (A i j).totalDegree ≤ d) (hb : ∀ i, (b i).totalDegree ≤ d)
    (hsol : ∃ y, A *ᵥ y = b) :
    ∃ y, A *ᵥ y = b ∧ ∀ j, (y j).totalDegree ≤ hermannBound N d (Fintype.card ι) := by
  induction N generalizing ι κ with
  | zero =>
    obtain ⟨y, hy⟩ := hsol
    refine ⟨y, hy, fun j => ?_⟩
    rw [eq_C_of_isEmpty (y j), totalDegree_C]
    exact Nat.zero_le _
  | succ n ih =>
    obtain ⟨y₀, hy₀⟩ := hsol
    obtain ⟨r, I, J, hδ, hmax⟩ := exists_maximal_minor A
    obtain ⟨x, hx0, hlead⟩ := exists_shear_isUnit_leadingCoeff hδ
    set σ := shearEquiv x hx0 with hσdef
    have hσ : ∀ p, σ p = shear x p := fun p => rfl
    have hσsymm : ∀ p, σ.symm p = shear (shearInv x) p := fun p => rfl
    set A₁ : Matrix ι κ (MvPolynomial (Fin (n + 1)) F) := A.map σ with hA₁def
    set b₁ : ι → MvPolynomial (Fin (n + 1)) F := fun i => σ (b i) with hb₁def
    have hA₁ : ∀ i j, (A₁ i j).totalDegree ≤ d :=
      fun i j => (totalDegree_shear_le x _).trans (hA i j)
    have hb₁ : ∀ i, (b₁ i).totalDegree ≤ d := fun i => (totalDegree_shear_le x _).trans (hb i)
    have hmap : ∀ v : κ → MvPolynomial (Fin (n + 1)) F,
        A₁ *ᵥ (fun j => σ (v j)) = fun i => σ ((A *ᵥ v) i) := by
      intro v
      funext i
      simp [hA₁def, Matrix.mulVec, dotProduct, map_sum, map_mul]
    have hy₀₁ : A₁ *ᵥ (fun j => σ (y₀ j)) = b₁ := by rw [hmap, hy₀]
    have hdet : ∀ {s : ℕ} (I' : Fin s → ι) (J' : Fin s → κ),
        (A₁.submatrix I' J').det = σ (A.submatrix I' J').det := by
      intro s I' J'
      rw [AlgEquiv.map_det]
      rfl
    have hδ₁ : (A₁.submatrix I J).det ≠ 0 := by rw [hdet]; simpa using hδ
    have hmax₁ : ∀ (I' : Fin (r + 1) → ι) (J' : Fin (r + 1) → κ),
        (A₁.submatrix I' J').det = 0 := by
      intro I' J'
      rw [hdet, hmax, map_zero]
    have hlead₁ : IsUnit (finSuccEquiv F n (A₁.submatrix I J).det).leadingCoeff := by
      rw [hdet, hσ]; exact hlead
    have hr : r ≤ Fintype.card ι := by
      have hI : Function.Injective I := by
        intro a c hac
        by_contra hne
        exact hδ (Matrix.det_zero_of_row_eq hne (by funext j; simp [hac]))
      simpa using Fintype.card_le_of_injective I hI
    obtain ⟨y₁, hy₁, hcase⟩ := exists_solution_reduction A₁ b₁ hA₁ hb₁ _ hy₀₁ I J hδ₁ hmax₁ hlead₁
    have hrd : r * d ≤ Fintype.card ι * d := Nat.mul_le_mul_right d hr
    obtain ⟨Y₁, hY₁, hY₁deg⟩ : ∃ Y : κ → MvPolynomial (Fin (n + 1)) F, A₁ *ᵥ Y = b₁ ∧
        ∀ j, (Y j).totalDegree ≤ hermannBound (n + 1) d (Fintype.card ι) := by
      rcases hcase with hsmall | ⟨hrd1, hnat⟩
      · refine ⟨y₁, hy₁, fun j => (hsmall j).trans ?_⟩
        rw [hermannBound_succ]
        omega
      · have ht : 1 ≤ Fintype.card ι * d := le_trans hrd1 hrd
        have hnat' : ∀ j, (finSuccEquiv F n (y₁ j)).natDegree < Fintype.card ι * d :=
          fun j => lt_of_lt_of_le (hnat j) hrd
        obtain ⟨y', hy', hy'deg⟩ := ih (derivedMatrix A₁ (Fintype.card ι * d) d)
          (derivedVector b₁ (Fintype.card ι * d) d) (totalDegree_derivedMatrix_le A₁ hA₁)
          (totalDegree_derivedVector_le b₁ hb₁) ⟨_, derivedMatrix_mulVec_eq A₁ b₁ y₁ hy₁ hnat'⟩
        refine ⟨liftSolution y', mulVec_liftSolution_eq A₁ b₁ ht hA₁ hb₁ y' hy', fun j => ?_⟩
        refine (totalDegree_liftSolution_le y' hy'deg j).trans ?_
        have hcard : Fintype.card (ι × Fin (Fintype.card ι * d + d)) =
            Fintype.card ι * (Fintype.card ι + 1) * d := by
          rw [Fintype.card_prod, Fintype.card_fin]; ring
        rw [hcard, hermannBound_succ]
    refine ⟨fun j => σ.symm (Y₁ j), ?_, fun j => ?_⟩
    · funext i
      apply σ.injective
      have h := congrFun (hmap (fun j => σ.symm (Y₁ j))) i
      simp only [AlgEquiv.apply_symm_apply] at h
      rw [← h, hY₁]
    · show (σ.symm (Y₁ j)).totalDegree ≤ _
      rw [hσsymm]
      exact (totalDegree_shear_le _ _).trans (hY₁deg j)

end Infinite

section Descent

variable {F : Type*} [Field F] {K : Type*} [Field K] [Algebra F K] {σ : Type*}

/-- The polynomial obtained by applying an `F`-linear map `π : K → F` to every coefficient of a
polynomial over `K`. -/
noncomputable def coeffProj (π : K →ₗ[F] F) (p : MvPolynomial σ K) : MvPolynomial σ F :=
  ∑ s ∈ p.support, monomial s (π (p.coeff s))

/-- The coefficients of `coeffProj π p` are the images of the coefficients of `p`. -/
theorem coeff_coeffProj (π : K →ₗ[F] F) (p : MvPolynomial σ K) (s : σ →₀ ℕ) :
    (coeffProj π p).coeff s = π (p.coeff s) := by
  classical
  rw [coeffProj, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

/-- Applying `π` to the coefficients does not raise the total degree. -/
theorem totalDegree_coeffProj_le (π : K →ₗ[F] F) (p : MvPolynomial σ K) :
    (coeffProj π p).totalDegree ≤ p.totalDegree := by
  refine Finset.sup_mono fun s hs => ?_
  rw [mem_support_iff, coeff_coeffProj] at hs
  rw [mem_support_iff]
  intro h
  rw [h, map_zero] at hs
  exact hs rfl

/-- Applying `π` to the coefficients commutes with finite sums. -/
theorem coeffProj_sum {ι : Type*} (π : K →ₗ[F] F) (s : Finset ι) (f : ι → MvPolynomial σ K) :
    coeffProj π (∑ i ∈ s, f i) = ∑ i ∈ s, coeffProj π (f i) := by
  ext m
  simp [coeff_coeffProj, map_sum]

/-- Applying `π` to the coefficients is linear over `F[X]`: for a polynomial `a` over `F`, it maps
`a * z` to `a` times the image of `z`. -/
theorem coeffProj_map_mul (π : K →ₗ[F] F) (a : MvPolynomial σ F) (z : MvPolynomial σ K) :
    coeffProj π (map (algebraMap F K) a * z) = a * coeffProj π z := by
  classical
  ext m
  rw [coeff_coeffProj, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_coeffProj, ← Algebra.smul_def, map_smul, smul_eq_mul]

/-- If `π 1 = 1`, then applying `π` to the coefficients fixes every polynomial over `F`. -/
theorem coeffProj_map (π : K →ₗ[F] F) (hπ : π 1 = 1) (a : MvPolynomial σ F) :
    coeffProj π (map (algebraMap F K) a) = a := by
  ext m
  rw [coeff_coeffProj, coeff_map, Algebra.algebraMap_eq_smul_one, map_smul, hπ, smul_eq_mul,
    mul_one]

/-- A solution over `K` of a linear system with coefficients in `F[X]` gives a solution over `F`,
by applying `π` with `π 1 = 1` to every coefficient. -/
theorem mulVec_coeffProj {ι κ : Type*} [Fintype κ] (π : K →ₗ[F] F) (hπ : π 1 = 1)
    (A : Matrix ι κ (MvPolynomial σ F)) (b : ι → MvPolynomial σ F) (y : κ → MvPolynomial σ K)
    (hy : A.map (map (algebraMap F K)) *ᵥ y = fun i => map (algebraMap F K) (b i)) :
    A *ᵥ (fun j => coeffProj π (y j)) = b := by
  funext i
  have h := congrArg (coeffProj π) (congrFun hy i)
  rw [coeffProj_map π hπ] at h
  rw [← h]
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, coeffProj_sum, coeffProj_map_mul]

end Descent

section General

variable {F : Type u} [Field F]

/-- Mapping the coefficients by a ring homomorphism does not raise the total degree. -/
theorem totalDegree_map_le' {σ : Type*} {K : Type*} [Field K] (f : F →+* K)
    (p : MvPolynomial σ F) : (map f p).totalDegree ≤ p.totalDegree :=
  Finset.sup_mono (support_map_subset f p)

/-- **Hermann's theorem** with the recursive bound. Let `F` be a field, let `A` be a matrix whose
rows are indexed by a finite type `ι` with `m` elements, and let `b` be a vector, with entries in
`F[X₁, ..., X_N]` of total degree at most `d`. If `A y = b` is solvable, then it has a solution
whose entries have total degree at most `hermannBound N d m`. -/
theorem exists_solution_totalDegree_le_hermannBound {N : ℕ} {ι κ : Type v} [Fintype ι]
    [Fintype κ] [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ (MvPolynomial (Fin N) F))
    (b : ι → MvPolynomial (Fin N) F) {d : ℕ} (hA : ∀ i j, (A i j).totalDegree ≤ d)
    (hb : ∀ i, (b i).totalDegree ≤ d) (hsol : ∃ y, A *ᵥ y = b) :
    ∃ y, A *ᵥ y = b ∧ ∀ j, (y j).totalDegree ≤ hermannBound N d (Fintype.card ι) := by
  obtain ⟨π, hπ⟩ :=
    Module.Projective.exists_dual_eq_one F (one_ne_zero : (1 : AlgebraicClosure F) ≠ 0)
  set φ : MvPolynomial (Fin N) F →+* MvPolynomial (Fin N) (AlgebraicClosure F) :=
    (map (algebraMap F (AlgebraicClosure F)) : _ →+* _) with hφ
  obtain ⟨y₀, hy₀⟩ := hsol
  obtain ⟨y, hy, hdeg⟩ := exists_solution_totalDegree_le_of_infinite (A.map φ) (fun i => φ (b i))
    (fun i j => (totalDegree_map_le' _ _).trans (hA i j))
    (fun i => (totalDegree_map_le' _ _).trans (hb i))
    ⟨fun j => φ (y₀ j), by
      funext i
      rw [← hy₀, RingHom.map_mulVec]
      rfl⟩
  exact ⟨fun j => coeffProj π (y j), mulVec_coeffProj π hπ A b y hy,
    fun j => (totalDegree_coeffProj_le π _).trans (hdeg j)⟩

/-- **Hermann's theorem** in the form of Aschenbrenner (J. Amer. Math. Soc. 17 (2004), §3,
Theorem 3.4). Let `F` be a field, let `A` be an `m × n` matrix, and let `b` be a vector of length
`m`, with entries in `F[X₁, ..., X_N]` of total degree at most `d`. If `A y = b` has a solution
with entries in `F[X₁, ..., X_N]`, then it has one whose entries have total degree at most
`(2md)^{2^N}`. -/
theorem exists_solution_totalDegree_le {N : ℕ} {ι κ : Type v} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix ι κ (MvPolynomial (Fin N) F))
    (b : ι → MvPolynomial (Fin N) F) {d : ℕ} (hA : ∀ i j, (A i j).totalDegree ≤ d)
    (hb : ∀ i, (b i).totalDegree ≤ d) (hsol : ∃ y, A *ᵥ y = b) :
    ∃ y, A *ᵥ y = b ∧ ∀ j, (y j).totalDegree ≤ (2 * Fintype.card ι * d) ^ 2 ^ N := by
  obtain ⟨y, hy, hdeg⟩ := exists_solution_totalDegree_le_hermannBound A b hA hb hsol
  exact ⟨y, hy, fun j => (hdeg j).trans (hermannBound_le _ _ _)⟩

/-- The degree bound for certificates of the unit ideal. Let `f_ν` be polynomials in
`F[X₁, ..., X_N]` of total degree at most `d` that generate the unit ideal. Then
`1 = ∑ ν, g_ν f_ν` for some polynomials `g_ν` with `deg g_ν + deg f_ν ≤ (2d)^{2^N}`. This is the
case of one equation in `exists_solution_totalDegree_le_hermannBound`, together with
`hermannBound_add_le`. -/
theorem exists_certificate_totalDegree_le {N : ℕ} {ν : Type v} [Fintype ν] [DecidableEq ν]
    (f : ν → MvPolynomial (Fin N) F) {d : ℕ} (hf : ∀ i, (f i).totalDegree ≤ d)
    (h1 : (1 : MvPolynomial (Fin N) F) ∈ Ideal.span (Set.range f)) :
    ∃ g : ν → MvPolynomial (Fin N) F, ∑ i, g i * f i = 1 ∧
      ∀ i, (g i).totalDegree + (f i).totalDegree ≤ (2 * d) ^ 2 ^ N := by
  obtain ⟨c, hc⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1
  let A : Matrix PUnit.{v + 1} ν (MvPolynomial (Fin N) F) := Matrix.of fun _ j => f j
  have hA : ∀ y : ν → MvPolynomial (Fin N) F, A *ᵥ y = fun _ => ∑ i, y i * f i := by
    intro y
    funext k
    simp only [Matrix.mulVec, dotProduct, A, Matrix.of_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm (f i) (y i)
  obtain ⟨g, hg, hdeg⟩ := exists_solution_totalDegree_le_hermannBound A (fun _ => 1)
    (fun _ j => hf j) (fun _ => by simp) ⟨c, by rw [hA, hc]⟩
  refine ⟨g, ?_, fun i => ?_⟩
  · have h := congrFun hg PUnit.unit
    rw [hA] at h
    exact h
  · have h2 := hermannBound_add_le N d 1
    have h3 := hdeg i
    rw [Fintype.card_punit] at h3
    have h4 := hf i
    rw [one_add_one_eq_two] at h2
    omega

/-- The degree bound for certificates in the form of the Nullstellensatz. Let `K` be an
algebraically closed extension of a field `F`, and let `f_ν` be polynomials in
`F[X₁, ..., X_N]` of total degree at most `d` without a common zero in `K^N`. Then
`1 = ∑ ν, g_ν f_ν` for some polynomials `g_ν` over `F` with `deg (g_ν f_ν) ≤ (2d)^{2^N}`. -/
theorem exists_certificate_of_forall_exists_ne_zero {K : Type w} [Field K] [IsAlgClosed K]
    [Algebra F K] {N : ℕ} {ν : Type v} [Fintype ν] [DecidableEq ν]
    (f : ν → MvPolynomial (Fin N) F) {d : ℕ} (hf : ∀ i, (f i).totalDegree ≤ d)
    (hzero : ∀ x : Fin N → K, ∃ i, aeval x (f i) ≠ 0) :
    ∃ g : ν → MvPolynomial (Fin N) F, ∑ i, g i * f i = 1 ∧
      ∀ i, (g i * f i).totalDegree ≤ (2 * d) ^ 2 ^ N := by
  have h1 : (1 : MvPolynomial (Fin N) F) ∈ Ideal.span (Set.range f) := by
    have hloc : zeroLocus K (Ideal.span (Set.range f)) = ∅ := by
      ext x
      simp only [Set.mem_empty_iff_false, iff_false, mem_zeroLocus_iff, not_forall]
      obtain ⟨i, hi⟩ := hzero x
      exact ⟨f i, Ideal.subset_span ⟨i, rfl⟩, hi⟩
    have hrad : (Ideal.span (Set.range f)).radical = ⊤ := by
      rw [← vanishingIdeal_zeroLocus_eq_radical (K := K), hloc, vanishingIdeal_empty]
    rw [Ideal.radical_eq_top] at hrad
    rw [hrad]
    exact Submodule.mem_top
  obtain ⟨g, hg, hdeg⟩ := exists_certificate_totalDegree_le f hf h1
  exact ⟨g, hg, fun i => (totalDegree_mul _ _).trans (hdeg i)⟩

end General

end OpenTanuki.Hermann
