import Catalogue.CoxeterGroups
import Catalogue.Properties.Groups
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Module

/-! The properties of the Coxeter groups that the record O000880 asserts.

* The Coxeter group `W_M` of a Coxeter matrix `M` is not abelian when some off-diagonal entry
  `M_{st}` is not `2` (`not_isCommutative`).

The proof uses the geometric representation of `W_M` on the real vector space `V` with basis
`e_s`, `s ∈ S`: with `c_{st} ≔ cos(π / M_{st})`, and `c_{st} ≔ 1` for an infinite entry
`M_{st} = 0`, the generator `s` acts by the reflection `σ_s(v) ≔ v - 2 B(e_s, v) e_s` for the
bilinear form `B(e_s, e_t) ≔ -c_{st}`. The reflections satisfy the Coxeter relations
(`isLiftable_reflectionUnit`), and `σ_s σ_t ≠ σ_t σ_s` when `c_{st} ≠ 0`, that is, when
`M_{st} ≠ 2`.

The finiteness claim of the record, for the Coxeter matrices of the finite types, is Coxeter's
classification of the finite reflection groups and is not proved here. -/

namespace Catalogue.CoxeterGroups

open Catalogue.Properties Real Matrix

variable {B : Type*} (M : CoxeterMatrix B)

/-! ### The geometric representation -/

/-- The cosine `c_{ij} ≔ cos(π / M_{ij})` of a Coxeter matrix `M`, with `c_{ij} ≔ 1` for an
infinite entry `M_{ij} = 0`. -/
noncomputable def coxeterCos (i j : B) : ℝ :=
  if M i j = 0 then 1 else Real.cos (π / M i j)

theorem coxeterCos_symm (i j : B) : coxeterCos M i j = coxeterCos M j i := by
  simp only [coxeterCos, M.symmetric i j]

theorem coxeterCos_self (i : B) : coxeterCos M i i = -1 := by
  simp [coxeterCos]

/-- The linear form `v ↦ B(e_i, v)`, with `B(e_i, e_j) ≔ -c_{ij}`. -/
noncomputable def coxeterForm (i : B) : (B →₀ ℝ) →ₗ[ℝ] ℝ :=
  Finsupp.linearCombination ℝ fun j => -coxeterCos M i j

theorem coxeterForm_single (i j : B) (a : ℝ) :
    coxeterForm M i (Finsupp.single j a) = -(a * coxeterCos M i j) := by
  simp [coxeterForm]

/-- The reflection `σ_i(v) ≔ v - 2 B(e_i, v) e_i`. -/
noncomputable def coxeterReflection (i : B) : Module.End ℝ (B →₀ ℝ) :=
  LinearMap.id - (2 • coxeterForm M i).smulRight (Finsupp.single i 1)

theorem coxeterReflection_apply (i : B) (v : B →₀ ℝ) :
    coxeterReflection M i v = v - (2 * coxeterForm M i v) • Finsupp.single i 1 := by
  simp [coxeterReflection]

theorem coxeterForm_reflection (i j : B) (v : B →₀ ℝ) :
    coxeterForm M i (coxeterReflection M j v) =
      coxeterForm M i v + 2 * coxeterForm M j v * coxeterCos M i j := by
  rw [coxeterReflection_apply, map_sub, map_smul, coxeterForm_single, smul_eq_mul]
  ring

/-- Each reflection `σ_i` is an involution. -/
theorem coxeterReflection_mul_self (i : B) :
    coxeterReflection M i * coxeterReflection M i = 1 := by
  refine LinearMap.ext fun v => ?_
  rw [Module.End.mul_apply, coxeterReflection_apply M i (coxeterReflection M i v),
    coxeterForm_reflection, coxeterReflection_apply, coxeterCos_self, Module.End.one_apply]
  module

/-- The reflection `σ_i` as a unit of the ring of endomorphisms of `V`. -/
noncomputable def reflectionUnit (i : B) : (Module.End ℝ (B →₀ ℝ))ˣ :=
  ⟨coxeterReflection M i, coxeterReflection M i, coxeterReflection_mul_self M i,
    coxeterReflection_mul_self M i⟩

section Pair

variable {M} {i j : B}

/-- The vector `p_0 e_i + p_1 e_j`. -/
noncomputable def pairVec (i j : B) (p : Fin 2 → ℝ) : B →₀ ℝ :=
  p 0 • Finsupp.single i 1 + p 1 • Finsupp.single j 1

theorem pairVec_add (p q : Fin 2 → ℝ) : pairVec i j (p + q) = pairVec i j p + pairVec i j q := by
  simp only [pairVec, Pi.add_apply, add_smul]
  abel

theorem pairVec_zero : pairVec i j 0 = 0 := by simp [pairVec]

/-- The matrix `N ≔ [[4c² - 1, -2c], [2c, -1]]` of `σ_i σ_j` on the span of `e_i` and `e_j`. -/
noncomputable def pairMatrix (c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4 * c ^ 2 - 1, -2 * c; 2 * c, -1]

/-- The coordinates of `σ_i σ_j v - v` in `e_i` and `e_j`. -/
noncomputable def pairShift (M : CoxeterMatrix B) (i j : B) (v : B →₀ ℝ) : Fin 2 → ℝ :=
  ![-2 * (coxeterForm M i v + 2 * coxeterCos M i j * coxeterForm M j v), -2 * coxeterForm M j v]

theorem reflection_mul_apply (v : B →₀ ℝ) :
    (coxeterReflection M i * coxeterReflection M j) v = v + pairVec i j (pairShift M i j v) := by
  rw [Module.End.mul_apply, coxeterReflection_apply M i, coxeterForm_reflection,
    coxeterReflection_apply]
  simp only [pairVec, pairShift, Matrix.cons_val_zero, Matrix.cons_val_one]
  module

theorem reflection_mul_pairVec (p : Fin 2 → ℝ) :
    (coxeterReflection M i * coxeterReflection M j) (pairVec i j p) =
      pairVec i j (pairMatrix (coxeterCos M i j) *ᵥ p) := by
  rw [reflection_mul_apply, ← pairVec_add]
  congr 1
  have hji := coxeterCos_symm M j i
  have hii := coxeterCos_self M i
  have hjj := coxeterCos_self M j
  ext k
  fin_cases k <;>
  · simp [pairShift, pairVec, pairMatrix, coxeterForm_single, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, hji, hii, hjj]
    ring

theorem reflection_mul_pow_apply (k : ℕ) (v : B →₀ ℝ) :
    ((coxeterReflection M i * coxeterReflection M j) ^ k) v =
      v + pairVec i j ((∑ l ∈ Finset.range k, pairMatrix (coxeterCos M i j) ^ l) *ᵥ
        pairShift M i j v) := by
  induction k with
  | zero => simp [pairVec_zero]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_apply, ih, map_add, reflection_mul_apply,
      reflection_mul_pairVec, add_assoc, ← pairVec_add, Finset.sum_range_succ',
      Matrix.add_mulVec, pow_zero, Matrix.one_mulVec, Matrix.mulVec_mulVec, Finset.mul_sum]
    simp only [← pow_succ']
    rw [add_comm (pairShift M i j v)]

end Pair

/-! ### The trigonometric identities -/

theorem pairMatrix_sq (c : ℝ) :
    pairMatrix c * pairMatrix c = (4 * c ^ 2 - 2) • pairMatrix c - 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;>
  · simp [pairMatrix, Matrix.mul_apply, Fin.sum_univ_two]
    ring

theorem det_pairMatrix_sub_one (c : ℝ) : (pairMatrix c - 1).det = 4 - 4 * c ^ 2 := by
  simp [pairMatrix, Matrix.det_fin_two]
  ring

/-- Let `m ≥ 3` and `θ ≔ 2π/m`. Then `sin θ N^{k+1} = sin((k+1)θ) N - sin(kθ)` for the matrix
`N` of `cos(π/m)` and every `k ∈ ℕ`. -/
theorem sin_smul_pairMatrix_pow (m : ℕ) (k : ℕ) :
    Real.sin (2 * π / m) • pairMatrix (Real.cos (π / m)) ^ (k + 1) =
      Real.sin ((k + 1) * (2 * π / m)) • pairMatrix (Real.cos (π / m)) -
        Real.sin (k * (2 * π / m)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  set θ := 2 * π / m with hθ
  set N := pairMatrix (Real.cos (π / m))
  have ht : 4 * Real.cos (π / m) ^ 2 - 2 = 2 * Real.cos θ := by
    rw [hθ, mul_div_assoc, Real.cos_two_mul]
    ring
  induction k with
  | zero => simp
  | succ k ih =>
    have htrig : Real.sin ((↑(k + 1) + 1) * θ) =
        2 * Real.cos θ * Real.sin ((k + 1) * θ) - Real.sin (k * θ) := by
      have h1 := Real.sin_add ((k + 1) * θ) θ
      have h2 := Real.sin_sub ((k + 1) * θ) θ
      have e1 : ((↑(k + 1) : ℝ) + 1) * θ = (k + 1) * θ + θ := by push_cast; ring
      have e2 : (k : ℝ) * θ = (k + 1) * θ - θ := by ring
      rw [e1]
      rw [e2]
      linarith
    calc Real.sin θ • N ^ (k + 1 + 1) = N * (Real.sin θ • N ^ (k + 1)) := by
          rw [pow_succ' N (k + 1), Matrix.mul_smul]
      _ = N * (Real.sin ((k + 1) * θ) • N - Real.sin (k * θ) • 1) := by rw [ih]
      _ = Real.sin ((k + 1) * θ) • (N * N) - Real.sin (k * θ) • N := by
          rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one]
      _ = Real.sin ((k + 1) * θ) • ((2 * Real.cos θ) • N - 1) - Real.sin (k * θ) • N := by
          rw [pairMatrix_sq, ht]
      _ = (2 * Real.cos θ * Real.sin ((k + 1) * θ) - Real.sin (k * θ)) • N -
          Real.sin ((k + 1) * θ) • 1 := by module
      _ = Real.sin ((↑(k + 1) + 1) * θ) • N - Real.sin (↑(k + 1) * θ) • 1 := by
          rw [htrig]
          push_cast
          ring_nf

/-- Let `m ≥ 2`. Then the matrix `N` of `cos(π/m)` satisfies `N^m = 1`. -/
theorem pairMatrix_pow (m : ℕ) (hm : 2 ≤ m) : pairMatrix (Real.cos (π / m)) ^ m = 1 := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm3
  · have hc : Real.cos (π / ((2 : ℕ) : ℝ)) = 0 := by
      rw [Nat.cast_ofNat, Real.cos_pi_div_two]
    rw [hc, pow_two]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pairMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · have hm0 : (m : ℝ) ≠ 0 := by positivity
    have hsin : Real.sin (2 * π / m) ≠ 0 := by
      refine (Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_).ne'
      rw [div_lt_iff₀ (by positivity)]
      have : (3 : ℝ) ≤ m := by exact_mod_cast hm3
      nlinarith [Real.pi_pos]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    have h := sin_smul_pairMatrix_pow (k + 1) k
    have e1 : ((k : ℝ) + 1) * (2 * π / ↑(k + 1)) = 2 * π := by
      push_cast
      field_simp
    have e2 : (k : ℝ) * (2 * π / ↑(k + 1)) = 2 * π - 2 * π / ↑(k + 1) := by
      push_cast
      field_simp
      ring
    rw [e1, e2, Real.sin_two_pi, Real.sin_two_pi_sub, zero_smul, zero_sub, neg_smul, neg_neg] at h
    have h' : Real.sin (2 * π / ↑(k + 1)) • (pairMatrix (Real.cos (π / ↑(k + 1))) ^ (k + 1) - 1) =
        0 := by
      rw [smul_sub, h, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_left hsin)

/-- Let `i ≠ j` with `M_{ij} ≠ 0`. Then `(σ_i σ_j)^{M_{ij}} = 1`. -/
theorem reflection_mul_pow_eq_one {i j : B} (hij : i ≠ j) (hm : M i j ≠ 0) :
    (coxeterReflection M i * coxeterReflection M j) ^ M i j = 1 := by
  have hm2 : 2 ≤ M i j := by
    have := M.off_diagonal i j hij
    omega
  have hc : coxeterCos M i j = Real.cos (π / M i j) := by simp [coxeterCos, hm]
  have hsum : ∑ l ∈ Finset.range (M i j), pairMatrix (coxeterCos M i j) ^ l = 0 := by
    have hgeom := geom_sum_mul (pairMatrix (coxeterCos M i j)) (M i j)
    rw [hc, pairMatrix_pow _ hm2, sub_self] at hgeom
    have hunit : IsUnit (pairMatrix (Real.cos (π / M i j)) - 1) := by
      rw [Matrix.isUnit_iff_isUnit_det, det_pairMatrix_sub_one, isUnit_iff_ne_zero]
      have hs : 0 < Real.sin (π / M i j) := by
        refine Real.sin_pos_of_pos_of_lt_pi (by positivity) ?_
        rw [div_lt_iff₀ (by positivity)]
        have : (2 : ℝ) ≤ M i j := by exact_mod_cast hm2
        nlinarith [Real.pi_pos]
      have := Real.sin_sq_add_cos_sq (π / M i j)
      nlinarith
    rw [hc]
    exact (hunit.mul_left_eq_zero).mp hgeom
  refine LinearMap.ext fun v => ?_
  rw [reflection_mul_pow_apply, hsum, Matrix.zero_mulVec, pairVec_zero, add_zero,
    Module.End.one_apply]

/-- The reflections `σ_i` satisfy the Coxeter relations `(σ_i σ_j)^{M_{ij}} = 1`. -/
theorem isLiftable_reflectionUnit : M.IsLiftable (reflectionUnit M) := by
  intro i j
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal i, pow_one]
    exact Units.ext (coxeterReflection_mul_self M i)
  · by_cases hm : M i j = 0
    · rw [hm, pow_zero]
    · exact Units.ext (by
        rw [Units.val_pow_eq_pow_val, Units.val_mul, Units.val_one]
        exact reflection_mul_pow_eq_one M hij hm)

/-- Let `s ≠ t` with `c_{st} ≠ 0`. Then the reflections `σ_s` and `σ_t` do not commute, since the
coordinate at `e_t` of `σ_s σ_t e_s` is `2c_{st}` and that of `σ_t σ_s e_s` is `-2c_{st}`. -/
theorem reflection_mul_ne {s t : B} (hst : s ≠ t) (hc : coxeterCos M s t ≠ 0) :
    coxeterReflection M s * coxeterReflection M t ≠
      coxeterReflection M t * coxeterReflection M s := by
  intro h
  have := congrArg (fun f : Module.End ℝ (B →₀ ℝ) => f (Finsupp.single s 1) t) h
  simp only [Module.End.mul_apply, coxeterReflection_apply, map_sub, map_smul, smul_eq_mul,
    coxeterForm_single, coxeterCos_self, Finsupp.coe_sub, Finsupp.coe_smul, Pi.sub_apply,
    Pi.smul_apply] at this
  have h1 : (Finsupp.single s (1 : ℝ)) t = 0 := by simp [hst]
  have h2 : (Finsupp.single t (1 : ℝ)) t = 1 := by simp
  rw [h1, h2, coxeterCos_symm M t s] at this
  apply hc
  linarith

/-- Let `M` be a Coxeter matrix with an off-diagonal entry `M_{st} ≠ 2`. Then `c_{st} ≠ 0`. -/
theorem coxeterCos_ne_zero {s t : B} (hst : s ≠ t) (hm : M s t ≠ 2) : coxeterCos M s t ≠ 0 := by
  unfold coxeterCos
  split_ifs with h0
  · exact one_ne_zero
  · have h1 := M.off_diagonal s t hst
    have h3 : (3 : ℝ) ≤ M s t := by exact_mod_cast (by omega : 3 ≤ M s t)
    refine (Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩).ne'
    · have : 0 < π / M s t := by positivity
      linarith [Real.pi_pos]
    · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]

/-! ### The claim -/

/-- Let `M` be a Coxeter matrix on a set `S` with an off-diagonal entry `M_{st} ≠ 2`, `s ≠ t`.
Then the Coxeter group `W_M` is not abelian: the generators `s` and `t` act on the geometric
representation by reflections that do not commute. -/
theorem not_isCommutative {s t : B} (hst : s ≠ t) (hm : M s t ≠ 2) :
    ¬ IsCommutative (CoxeterGroups M) := by
  intro h
  let ρ := M.toCoxeterSystem.lift ⟨reflectionUnit M, isLiftable_reflectionUnit M⟩
  have hcomm := congrArg ρ (h.is_comm.comm (M.toCoxeterSystem.simple s)
    (M.toCoxeterSystem.simple t))
  simp only [ρ, map_mul, CoxeterSystem.lift_apply_simple] at hcomm
  exact reflection_mul_ne M hst (coxeterCos_ne_zero M hst hm) (congrArg Units.val hcomm)

end Catalogue.CoxeterGroups
