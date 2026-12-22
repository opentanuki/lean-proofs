import OpenTanuki.Border.SkewFrame
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.RingTheory.Localization.FractionRing

/-! Two additional columns of a bipartite frame can be specialized to distinct
coordinate vectors when the weights of the available columns are distinct. The
specialization preserves upper bounds on both skew-symmetrization ranks. -/

namespace OpenTanuki

open Finset Matrix

variable {F : Type*} [Field F] {d : ℕ}

private theorem exists_weighted_two_pivot (D : Matrix (Fin d) (Fin 2) F)
    (hD : Function.Injective D.mulVec) :
    ∃ p : Fin 2 → Fin d, Function.Injective p ∧ (D.submatrix p id).det ≠ 0 ∧
      (D * (D.submatrix p id)⁻¹).submatrix p id = 1 ∧
      ∀ i j, (D * (D.submatrix p id)⁻¹) i j ≠ 0 → (p j).val ≤ i.val := by
  classical
  obtain ⟨p₀, hp₀⟩ := exists_det_rows_ne_zero D hD
  let S := (univ : Finset (Fin 2 → Fin d)).filter fun p => (D.submatrix p id).det ≠ 0
  let w (p : Fin 2 → Fin d) := (p 0).val + (p 1).val
  obtain ⟨p, hp, hw⟩ := S.exists_min_image w ⟨p₀, mem_filter.mpr ⟨mem_univ _, hp₀⟩⟩
  have hdet := (mem_filter.mp hp).2
  have hu := isUnit_iff_ne_zero.mpr hdet
  refine ⟨p, ?_, hdet, Matrix.mul_nonsing_inv _ hu, fun i j hij => ?_⟩
  · intro a b hab
    by_contra hne
    exact hdet (Matrix.det_zero_of_row_eq hne (funext fun x => congrArg (fun y => D y x) hab))
  · have hm : (D.submatrix (Function.update p j i) id).det ≠ 0 := by
      rw [det_submatrix_update_eq D p i j hu]
      exact mul_ne_zero hdet hij
    have h := hw (Function.update p j i) (mem_filter.mpr ⟨mem_univ _, hm⟩)
    fin_cases j <;> simp [w] at h ⊢ <;> omega

theorem matrix_map_fromCols {R S : Type*} [CommRing R] [CommRing S] {α c e : Type*}
    (f : R →+* S) (A : Matrix α c R) (B : Matrix α e R) :
    (Matrix.fromCols A B).map f = Matrix.fromCols (A.map f) (B.map f) := by
  ext i j
  cases j <;> rfl

variable {α β c : Type*} [LinearOrder α] [LinearOrder β] [Fintype α] [Fintype β] [Fintype c]

/-- If the columns of `W` have prescribed coordinate weights and each column `i` of
`U` has weight `i`, two independent columns in the coordinates of `U` can be replaced
by distinct columns of `U` without increasing either skew rank. -/
theorem exists_weighted_skew_restriction (W : Matrix (α × β) c F) (U : Matrix (α × β) (Fin d) F)
    (D : Matrix (Fin d) (Fin 2) F) (hD : Function.Injective D.mulVec)
    (a : α → ℕ) (b : β → ℕ) (w : c → ℕ)
    (hW : ∀ i j, W i j ≠ 0 → w j = a i.1 + b i.2)
    (hU : ∀ i j, U i j ≠ 0 → j.val = a i.1 + b i.2) :
    ∃ p : Fin 2 → Fin d, Function.Injective p ∧
      (skewFrame (Matrix.fromCols W (U.submatrix id p))).rank ≤
        (skewFrame (Matrix.fromCols W (U * D))).rank ∧
      (skewFrame (swapFrame (Matrix.fromCols W (U.submatrix id p)))).rank ≤
        (skewFrame (swapFrame (Matrix.fromCols W (U * D)))).rank := by
  classical
  obtain ⟨p, hpinj, -, hpivot, hsupp⟩ := exists_weighted_two_pivot D hD
  let J := (D.submatrix p id)⁻¹
  let B := D * J
  let H := Matrix.fromCols W (U * D)
  let H' := Matrix.fromCols W (U * B)
  have hbase : H' = H * Matrix.fromBlocks 1 0 0 J := by
    change Matrix.fromCols W (U * (D * J)) = _
    rw [Matrix.fromCols_mul_fromBlocks, Matrix.mul_one, Matrix.mul_zero, add_zero,
      Matrix.mul_zero, zero_add, Matrix.mul_assoc]
  have hbase₁ : (skewFrame H').rank ≤ (skewFrame H).rank := by
    rw [hbase]
    exact rank_skewFrame_mul_le _ _
  have hbase₂ : (skewFrame (swapFrame H')).rank ≤ (skewFrame (swapFrame H)).rank := by
    rw [hbase, swapFrame_mul]
    exact rank_skewFrame_mul_le _ _
  let P := Polynomial F
  let L := FractionRing P
  let g := algebraMap P L
  let f : F →+* L := g.comp Polynomial.C
  let t : L := g (Polynomial.X : P)
  have ht : t ≠ 0 := (map_ne_zero_iff g (IsFractionRing.injective _ _)).mpr Polynomial.X_ne_zero
  let e : P →+* F := Polynomial.evalRingHom 0
  let X : Matrix (Fin d) (Fin 2) P := fun i j => Polynomial.C (B i j) * Polynomial.X ^ (i.val - (p j).val)
  let Q : Matrix (α × β) (c ⊕ Fin 2) P := Matrix.fromCols (W.map Polynomial.C) ((U.map Polynomial.C) * X)
  let w' : c ⊕ Fin 2 → ℕ := Sum.elim w (fun j => (p j).val)
  have hgen : Q.map g = scaleFrame (fun i => t ^ a i) (fun j => t ^ b j) (H'.map f) *
      Matrix.diagonal (fun j => (t ^ w' j)⁻¹) := by
    apply Matrix.ext
    intro i j
    rw [Matrix.mul_diagonal]
    cases j with
    | inl j =>
      change f (W i j) = t ^ a i.1 * t ^ b i.2 * f (W i j) * (t ^ w j)⁻¹
      by_cases hz : W i j = 0
      · simp [hz]
      · rw [hW i j hz, ← pow_add, mul_comm (t ^ (a i.1 + b i.2)), mul_assoc,
          mul_inv_cancel₀ (pow_ne_zero _ ht), mul_one]
    | inr j =>
      change g (∑ k, Polynomial.C (U i k) * X k j) =
        t ^ a i.1 * t ^ b i.2 * f (∑ k, U i k * B k j) * (t ^ (p j).val)⁻¹
      simp only [map_sum, map_mul, X, map_pow, ← pow_add,
        Finset.mul_sum, Finset.sum_mul]
      refine sum_congr rfl fun k _ => ?_
      change f (U i k) * (f (B k j) * t ^ (k.val - (p j).val)) =
        t ^ (a i.1 + b i.2) * (f (U i k) * f (B k j)) * (t ^ (p j).val)⁻¹
      by_cases hU₀ : U i k = 0
      · simp [hU₀]
      · by_cases hB₀ : B k j = 0
        · simp [hB₀]
        have hs : t ^ k.val = t ^ (k.val - (p j).val) * t ^ (p j).val := by
          rw [← pow_add, Nat.sub_add_cancel (hsupp k j hB₀)]
        rw [← hU i k hU₀, hs]
        calc
          _ = (f (U i k) * (f (B k j) * t ^ (k.val - (p j).val))) *
              (t ^ (p j).val * (t ^ (p j).val)⁻¹) := by
                let z := f (U i k) * (f (B k j) * t ^ (k.val - (p j).val))
                exact (mul_one z).symm.trans (congrArg (fun x : L => z * x)
                  (mul_inv_cancel₀ (pow_ne_zero (p j).val ht))).symm
          _ = _ := by ring
  have heX : X.map e = (fun i j => if i = p j then 1 else 0 : Matrix (Fin d) (Fin 2) F) := by
    apply Matrix.ext
    intro i j
    change (Polynomial.C (B i j) * Polynomial.X ^ (i.val - (p j).val)).eval 0 = _
    simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X_pow]
    by_cases h : i = p j
    · subst i
      have hdiag : B (p j) j = 1 := by
        have hh := congrFun (congrFun hpivot j) j
        change B (p j) j = _ at hh
        simpa only [Matrix.one_apply_eq] using hh
      simp [hdiag]
    · by_cases hlt : (p j).val < i.val
      · have hpos : i.val - (p j).val ≠ 0 := by omega
        simp [h, zero_pow hpos]
      · have hB₀ : B i j = 0 := by
          by_contra hne
          have hle := hsupp i j hne
          have heq : (p j).val = i.val := by omega
          exact h (Fin.ext heq.symm)
        simp [h, hB₀]
  let H₀ := Matrix.fromCols W (U.submatrix id p)
  have hspecial : Q.map e = H₀ := by
    have hterm : (W.map Polynomial.C).map e = W := Matrix.ext fun _ _ => Polynomial.eval_C
    have hU' : (U.map Polynomial.C).map e = U := Matrix.ext fun _ _ => Polynomial.eval_C
    rw [matrix_map_fromCols, Matrix.map_mul, hterm, hU', heX]
    congr 1
    apply Matrix.ext
    intro i j
    change (∑ k, U i k * (if k = p j then 1 else 0)) = U i (p j)
    simp [mul_ite]
  have hspec₁ := matrix_rank_specialize_le g (IsFractionRing.injective P L) e (skewFrame Q)
  rw [← skewFrame_map, ← skewFrame_map, hspecial, hgen] at hspec₁
  have hspec₂ := matrix_rank_specialize_le g (IsFractionRing.injective P L) e (skewFrame (swapFrame Q))
  rw [← skewFrame_map, ← skewFrame_map, ← swapFrame_map, ← swapFrame_map, hspecial, hgen,
    swapFrame_mul, swapFrame_scaleFrame] at hspec₂
  have hscale₁ := rank_skewFrame_scale_le (fun i => t ^ a i) (fun j => t ^ b j) (H'.map f)
    (fun i => pow_ne_zero _ ht)
  have hscale₂ := rank_skewFrame_scale_le (fun j => t ^ b j) (fun i => t ^ a i) (swapFrame (H'.map f))
    (fun j => pow_ne_zero _ ht)
  rw [skewFrame_map, matrix_rank_map_field] at hscale₁
  rw [swapFrame_map, skewFrame_map, matrix_rank_map_field] at hscale₂
  exact ⟨p, hpinj, hspec₁.trans ((rank_skewFrame_mul_le _ _).trans (hscale₁.trans hbase₁)),
    hspec₂.trans ((rank_skewFrame_mul_le _ _).trans (hscale₂.trans hbase₂))⟩

end OpenTanuki
