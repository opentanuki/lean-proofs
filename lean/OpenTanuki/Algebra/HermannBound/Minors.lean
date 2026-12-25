import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic.LinearCombination

/-!
# Maximal minors and the adjugate step of Hermann's method

Let `R` be a domain and let `A` be a matrix over `R` with rows indexed by `ι` and columns indexed
by `κ`. For maps `I : Fin r → ι` and `J : Fin r → κ`, the minor of `A` with rows `I` and columns
`J` is the determinant of the `r × r` submatrix `A_{I,J}`. A nonzero minor `δ = det A_{I,J}` is
maximal if every minor of size `r + 1` vanishes. Maximal nonzero minors exist, because the empty
minor equals `1` and a nonzero minor has at most as many rows as `A`.

A maximal nonzero minor controls the whole system `A y = b`. Expanding the vanishing bordered
minor with rows `I, i` and columns `J, k` along its last column shows that `δ` times row `i` is
an `R`-linear combination of the rows indexed by `I`. Hence every solution of the `r` equations
indexed by `I` solves the homogeneous system `A z = 0`. Once one solution `y₀` of `A y = b` is
known, every solution of the equations indexed by `I` therefore solves `A y = b`.

The adjugate step of Hermann's method follows (M. Aschenbrenner, *Ideal membership in polynomial
rings over the integers*, J. Amer. Math. Soc. 17 (2004), 407-441, §3). Write each entry of `y₀`
as `y₀ k = q k * δ + ρ k`. Subtracting suitable multiples of the homogeneous solutions built from
Cramer's rule gives a solution `y` with `y k = ρ k` for every column `k` outside the image of
`J`. The remaining entries then satisfy
`δ * y (J t) = cramer A_{I,J} b_I t - ∑_{k ∉ J} cramer A_{I,J} (A_{I,k}) t * ρ k`, where
`cramer M v t` is the determinant of `M` with column `t` replaced by `v`.
-/

namespace OpenTanuki.Hermann

open Matrix

variable {R : Type*} [CommRing R] {ι κ : Type*}

/-- Every matrix over a domain has a maximal nonzero minor: a nonzero minor of some size `r` such
that every minor of size `r + 1` vanishes. The empty minor of size `0` equals `1`. -/
theorem exists_maximal_minor [IsDomain R] [Fintype ι] (A : Matrix ι κ R) :
    ∃ (r : ℕ) (I : Fin r → ι) (J : Fin r → κ), (A.submatrix I J).det ≠ 0 ∧
      ∀ (I' : Fin (r + 1) → ι) (J' : Fin (r + 1) → κ), (A.submatrix I' J').det = 0 := by
  classical
  let P : ℕ → Prop := fun r => ∃ (I : Fin r → ι) (J : Fin r → κ), (A.submatrix I J).det ≠ 0
  have hP0 : P 0 := ⟨Fin.elim0, Fin.elim0, by simp⟩
  have hbound : ∀ r, P r → r ≤ Fintype.card ι := by
    rintro r ⟨I, J, h⟩
    have hI : Function.Injective I := by
      intro a b hab
      by_contra hne
      exact h (Matrix.det_zero_of_row_eq hne (by funext j; simp [hab]))
    simpa using Fintype.card_le_of_injective I hI
  obtain ⟨I, J, h⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le _) hP0
  refine ⟨Nat.findGreatest P (Fintype.card ι), I, J, h, fun I' J' => ?_⟩
  by_contra hne
  exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (hbound _ ⟨I', J', hne⟩) ⟨I', J', hne⟩

/-- If every minor of size `r + 1` of `A` vanishes, then for every row `i` the product of row `i`
with the minor `det A_{I,J}` of size `r` is a linear combination of the rows `I`. The proof
expands the bordered minor with rows `I, i` and columns `J, k` along its last column. -/
theorem exists_mul_det_eq_sum (A : Matrix ι κ R) {r : ℕ} (I : Fin r → ι) (J : Fin r → κ)
    (hmax : ∀ (I' : Fin (r + 1) → ι) (J' : Fin (r + 1) → κ), (A.submatrix I' J').det = 0)
    (i : ι) :
    ∃ c : Fin r → R, ∀ k, (A.submatrix I J).det * A i k = ∑ s, c s * A (I s) k := by
  refine ⟨fun s => -((-1) ^ ((s : ℕ) + r) *
      (A.submatrix (Fin.snoc I i ∘ (Fin.castSucc s).succAbove) J).det), fun k => ?_⟩
  have h := hmax (Fin.snoc I i) (Fin.snoc J k)
  rw [Matrix.det_succ_column _ (Fin.last r), Fin.sum_univ_castSucc] at h
  simp only [Matrix.submatrix_apply, Matrix.submatrix_submatrix, Fin.snoc_castSucc,
    Fin.snoc_last, Fin.succAbove_last, Fin.snoc_comp_castSucc, Fin.val_castSucc,
    Fin.val_last] at h
  have hsign : ((-1 : R) ^ (r + r)) = 1 := by
    rw [← two_mul, pow_mul]; simp
  rw [hsign, one_mul] at h
  have hsum : ∑ s : Fin r, -((-1) ^ ((s : ℕ) + r) *
      (A.submatrix (Fin.snoc I i ∘ (Fin.castSucc s).succAbove) J).det) * A (I s) k =
      -∑ s : Fin r, (-1) ^ ((s : ℕ) + r) * A (I s) k *
        (A.submatrix (Fin.snoc I i ∘ (Fin.castSucc s).succAbove) J).det := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  rw [hsum]
  linear_combination h

/-- Let `det A_{I,J}` be a maximal nonzero minor. A vector `z` that solves the equations of
`A z = 0` indexed by `I` solves all of them. -/
theorem mulVec_eq_zero_of_maximal [IsDomain R] [Fintype κ] (A : Matrix ι κ R) {r : ℕ}
    (I : Fin r → ι) (J : Fin r → κ) (hδ : (A.submatrix I J).det ≠ 0)
    (hmax : ∀ (I' : Fin (r + 1) → ι) (J' : Fin (r + 1) → κ), (A.submatrix I' J').det = 0)
    {z : κ → R} (hz : ∀ s, (A *ᵥ z) (I s) = 0) : A *ᵥ z = 0 := by
  funext i
  obtain ⟨c, hc⟩ := exists_mul_det_eq_sum A I J hmax i
  have key : (A.submatrix I J).det * (A *ᵥ z) i = 0 := by
    calc (A.submatrix I J).det * (A *ᵥ z) i
        = ∑ k, (A.submatrix I J).det * A i k * z k := by
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      _ = ∑ k, ∑ s, c s * A (I s) k * z k := by simp_rw [hc, Finset.sum_mul]
      _ = ∑ s, c s * (A *ᵥ z) (I s) := by
          rw [Finset.sum_comm]
          simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
      _ = 0 := by simp [hz]
  simpa [hδ] using key

/-- The columns of a nonzero minor are distinct. -/
theorem injective_of_det_ne_zero (A : Matrix ι κ R) {r : ℕ} {I : Fin r → ι} {J : Fin r → κ}
    (hδ : (A.submatrix I J).det ≠ 0) : Function.Injective J := by
  intro a b hab
  by_contra hne
  exact hδ (Matrix.det_zero_of_column_eq hne (fun s => by simp [hab]))

/-- Cramer's rule applied to a column of the submatrix `A_{I,J}` itself gives `det A_{I,J}` times
the corresponding unit vector. -/
theorem cramer_submatrix_col (A : Matrix ι κ R) {r : ℕ} (I : Fin r → ι) (J : Fin r → κ)
    (t : Fin r) :
    cramer (A.submatrix I J) (fun s => A (I s) (J t)) =
      (A.submatrix I J).det • Pi.single t 1 := by
  have h : (fun s => A (I s) (J t)) = A.submatrix I J *ᵥ Pi.single t 1 := by
    funext s; simp
  rw [h, cramer_eq_adjugate_mulVec, Matrix.mulVec_mulVec, adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec]

/-- The adjugate step of Hermann's method. Let `δ = det A_{I,J}` be a maximal nonzero minor, let
`y₀` solve `A y = b`, and write `y₀ k = q k * δ + ρ k` for every column `k`. Then `A y = b` has a
solution `y` with `y k = ρ k` for every `k` outside the image of `J`, whose other entries satisfy
`δ * y (J t) = cramer A_{I,J} b_I t - ∑_{k ∉ J} cramer A_{I,J} (A_{I,k}) t * ρ k`. -/
theorem exists_solution_reduced [IsDomain R] [Fintype κ] [DecidableEq κ] (A : Matrix ι κ R)
    (b : ι → R) {r : ℕ} (I : Fin r → ι) (J : Fin r → κ) (hδ : (A.submatrix I J).det ≠ 0)
    (hmax : ∀ (I' : Fin (r + 1) → ι) (J' : Fin (r + 1) → κ), (A.submatrix I' J').det = 0)
    (y₀ : κ → R) (hy₀ : A *ᵥ y₀ = b) (q ρ : κ → R)
    (hqρ : ∀ k, y₀ k = q k * (A.submatrix I J).det + ρ k) :
    ∃ y : κ → R, A *ᵥ y = b ∧ (∀ k ∉ Set.range J, y k = ρ k) ∧
      ∀ t, (A.submatrix I J).det * y (J t) =
        cramer (A.submatrix I J) (fun s => b (I s)) t -
          ∑ k ∈ (Finset.univ.image J)ᶜ,
            cramer (A.submatrix I J) (fun s => A (I s) k) t * ρ k := by
  set Δ := A.submatrix I J with hΔ
  set δ := Δ.det with hδdef
  set S : Finset κ := (Finset.univ.image J)ᶜ with hS
  have hJ : Function.Injective J := injective_of_det_ne_zero A hδ
  let w : κ → κ → R := fun k =>
    δ • Pi.single k 1 - ∑ t, cramer Δ (fun s => A (I s) k) t • Pi.single (J t) 1
  have hw : ∀ k s, (A *ᵥ w k) (I s) = 0 := by
    intro k s
    have h1 : (Δ *ᵥ cramer Δ (fun s => A (I s) k)) s = δ * A (I s) k := by
      rw [mulVec_cramer]; simp [hδdef]
    simp only [w, Matrix.mulVec_sub, Matrix.mulVec_sum, Matrix.mulVec_smul, Pi.sub_apply,
      Finset.sum_apply, Pi.smul_apply, Matrix.mulVec_single_one, smul_eq_mul, Matrix.col_apply]
    rw [sub_eq_zero, ← h1]
    simp [Matrix.mulVec, dotProduct, hΔ, mul_comm]
  let y : κ → R := y₀ - ∑ k ∈ S, q k • w k
  have hyb : A *ᵥ y = b := by
    have hz : A *ᵥ (y - y₀) = 0 := by
      apply mulVec_eq_zero_of_maximal A I J hδ hmax
      intro s
      simp [y, Matrix.mulVec_neg, Matrix.mulVec_sum, Matrix.mulVec_smul, hw]
    rw [Matrix.mulVec_sub, sub_eq_zero] at hz
    rw [hz, hy₀]
  have hyρ : ∀ k ∉ Set.range J, y k = ρ k := by
    intro k hk
    have hkS : k ∈ S := by simpa [hS] using fun t => fun h => hk ⟨t, h⟩
    have hwk : ∀ k', w k' k = if k = k' then δ else 0 := by
      intro k'
      have hne : ∀ t, J t ≠ k := fun t h => hk ⟨t, h⟩
      simp [w, Pi.single_apply, hne]
    simp only [y, Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hwk, mul_ite,
      mul_zero, Finset.sum_ite_eq, hkS, ite_true]
    rw [hqρ k]; ring
  refine ⟨y, hyb, hyρ, fun t => ?_⟩
  have hb : (fun s => b (I s)) = ∑ k, y k • (fun s => A (I s) k) := by
    funext s
    rw [← hyb]
    simp [Matrix.mulVec, dotProduct, mul_comm]
  rw [hb, map_sum]
  simp only [map_smul]
  rw [← Finset.sum_add_sum_compl (Finset.univ.image J),
    Finset.sum_image (fun a _ b _ h => hJ h)]
  have hcol : ∀ x, cramer Δ (fun s => A (I s) (J x)) = δ • Pi.single x 1 :=
    fun x => cramer_submatrix_col A I J x
  simp only [hcol, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hS]
  have hS' : ∀ k ∈ S, y k * cramer Δ (fun s => A (I s) k) t =
      cramer Δ (fun s => A (I s) k) t * ρ k := by
    intro k hk
    have : k ∉ Set.range J := by
      rintro ⟨t', rfl⟩
      simp [hS] at hk
    rw [hyρ k this, mul_comm]
  rw [Finset.sum_congr rfl hS', add_sub_cancel_right]
  simp [Pi.single_apply, mul_comm]

end OpenTanuki.Hermann
