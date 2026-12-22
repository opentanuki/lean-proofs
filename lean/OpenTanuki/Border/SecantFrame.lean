import OpenTanuki.Border.SkewFrame
import OpenTanuki.Border.Specialization
import OpenTanuki.Border.Flattening

/-! A point of the `r`-th secant variety has, over a residue extension, a frame of `r`
bipartite vectors containing its third-mode slices. Both skew-symmetrizations of that
frame have kernel dimension at least `r`. -/

namespace OpenTanuki

open Finset Matrix MvPolynomial IsLocalRing

universe u

variable {F : Type u} [Field F] {m n k r : ℕ}

private theorem generic_pair_frame_injective (hr : r ≤ m * n) :
    Function.Injective (Matrix.mulVec (fun i s =>
      (genericDecompositionOverFractions F m n k r).a s i.1 *
      (genericDecompositionOverFractions F m n k r).b s i.2 :
        Matrix (Fin m × Fin n) (Fin r) (FractionRing (SecantParameterRing F m n k r)))) := by
  let ρ : Fin r ↪ Fin m × Fin n := (Fin.castLEEmb hr).trans finProdFinEquiv.symm.toEmbedding
  let P : Matrix (Fin r) (Fin r) (SecantParameterRing F m n k r) := fun t s =>
    X (s, .inl (ρ t).1) * X (s, .inr (.inl (ρ t).2))
  let v : DecompositionVariable m n k r → F
    | (s, .inl i) => if i = (ρ s).1 then 1 else 0
    | (s, .inr (.inl j)) => if j = (ρ s).2 then 1 else 0
    | (_, .inr (.inr _)) => 0
  have hp : P.map (MvPolynomial.eval v) = 1 := by
    ext t s
    change MvPolynomial.eval v (P t s) = _
    simp only [P, map_mul, MvPolynomial.eval_X, v, Matrix.one_apply]
    by_cases h : t = s
    · subst t
      simp
    · have hn : ¬ ((ρ t).1 = (ρ s).1 ∧ (ρ t).2 = (ρ s).2) := fun hρ =>
        h (ρ.injective (Prod.ext hρ.1 hρ.2))
      by_cases h₁ : (ρ t).1 = (ρ s).1
      · have h₂ : (ρ t).2 ≠ (ρ s).2 := fun h₂ => hn ⟨h₁, h₂⟩
        simp [h₁, h₂, h]
      · simp [h₁, h]
  have hdet : P.det ≠ 0 := by
    intro hz
    have h := (MvPolynomial.eval v).map_det P
    rw [RingHom.mapMatrix_apply, hp, Matrix.det_one, hz, map_zero] at h
    exact zero_ne_one h
  let L := FractionRing (SecantParameterRing F m n k r)
  let ι := algebraMap (SecantParameterRing F m n k r) L
  have hL : (P.map ι).det ≠ 0 := by
    rw [← RingHom.mapMatrix_apply, ← ι.map_det]
    exact (map_ne_zero_iff ι (IsFractionRing.injective _ _)).mpr hdet
  intro x y he
  apply Matrix.mulVec_injective_of_det_ne_zero hL
  funext t
  have hh := congrFun he (ρ t)
  change (∑ s, ι (P t s) * x s) = ∑ s, ι (P t s) * y s
  simpa only [Matrix.mulVec, dotProduct, P, map_mul, genericDecompositionOverFractions] using hh

/-- The necessary bipartite skew-frame condition for border rank. The pivot rows certify
that the specialized frame still has exactly `r` independent columns. -/
theorem BorderRankLE.exists_skew_frame {T : Tensor m n k F} (h : BorderRankLE T r)
    (hr : r ≤ m * n) :
    ∃ (E : Type u) (hE : Field E), letI := hE;
      ∃ (φ : F →+* E) (B : Matrix (Fin m × Fin n) (Fin r) E) (p : Fin r → Fin m × Fin n)
        (D : Matrix (Fin r) (Fin k) E), B.submatrix p id = 1 ∧
          (fun i o => φ (T i.1 i.2 o) : Matrix (Fin m × Fin n) (Fin k) E) = B * D ∧
          (skewFrame B).rank + r ≤ r * m ∧ (skewFrame (swapFrame B)).rank + r ≤ r * n := by
  classical
  let P := SecantParameterRing F m n k r
  let L := FractionRing P
  obtain ⟨V, φ, q, hq, hres⟩ := borderRankLE_valuative h
  let ι := SubringClass.subtype V
  let s := residue V
  let d := genericDecompositionOverFractions F m n k r
  let A : Matrix (Fin m × Fin n) (Fin r) L := fun i t => d.a t i.1 * d.b t i.2
  let C : Matrix (Fin r) (Fin k) L := fun t o => d.c t o
  let Q : Matrix (Fin m × Fin n) (Fin k) V := fun i o => q (i.1, i.2, o)
  obtain ⟨p, B, hdet, hB, hp⟩ := exists_valuation_frame V A (generic_pair_frame_injective hr)
  change B.map ι = _ at hB
  have hQ : Q.map ι = A * C := by
    ext i o
    change (q (i.1, i.2, o) : L) = _
    rw [hq (i.1, i.2, o)]
    exact d.coefficients i.1 i.2 o
  have hQp : (Q.map ι).submatrix p id = A.submatrix p id * C := by
    rw [hQ]
    rfl
  have hfactor : Q = B * Q.submatrix p id := by
    apply Matrix.ext
    intro i o
    apply Subtype.ext
    have he : Q.map ι = (B * Q.submatrix p id).map ι := by
      rw [Matrix.map_mul, hB, ← Matrix.submatrix_map, hQp, ← Matrix.mul_assoc,
        Matrix.mul_assoc A, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet),
        Matrix.mul_one, hQ]
    exact congrFun (congrFun he i) o
  have ha (t : Fin r) : ∃ i, d.a t i ≠ 0 := by
    let i := (finProdFinEquiv.symm (Fin.castLE hr t)).1
    exact ⟨i, (map_ne_zero_iff _ (IsFractionRing.injective P L)).mpr (MvPolynomial.X_ne_zero _)⟩
  have hb (t : Fin r) : ∃ j, d.b t j ≠ 0 := by
    let j := (finProdFinEquiv.symm (Fin.castLE hr t)).2
    exact ⟨j, (map_ne_zero_iff _ (IsFractionRing.injective P L)).mpr (MvPolynomial.X_ne_zero _)⟩
  have hrankA : (skewFrame A).rank + r ≤ r * m := by
    simpa only [A, Fintype.card_prod, Fintype.card_fin] using rank_skewFrame_product_add_le d.a d.b ha
  have hswap : swapFrame A = (fun i t => d.b t i.1 * d.a t i.2 : Matrix _ _ L) := by
    apply Matrix.ext
    intro i j
    change d.a j i.2 * d.b j i.1 = d.b j i.1 * d.a j i.2
    exact mul_comm _ _
  have hrankAT : (skewFrame (swapFrame A)).rank + r ≤ r * n := by
    rw [hswap]
    simpa only [Fintype.card_prod, Fintype.card_fin] using rank_skewFrame_product_add_le d.b d.a hb
  have hrankB : (skewFrame (B.map s)).rank ≤ (skewFrame A).rank := by
    have hn := matrix_rank_specialize_le ι Subtype.val_injective s (skewFrame B)
    rw [← skewFrame_map s, ← skewFrame_map ι, hB] at hn
    exact hn.trans (rank_skewFrame_mul_le _ _)
  have hrankBT : (skewFrame (swapFrame (B.map s))).rank ≤ (skewFrame (swapFrame A)).rank := by
    have hn := matrix_rank_specialize_le ι Subtype.val_injective s (skewFrame (swapFrame B))
    rw [← skewFrame_map s, ← skewFrame_map ι, ← swapFrame_map s, ← swapFrame_map ι, hB, swapFrame_mul] at hn
    exact hn.trans (rank_skewFrame_mul_le _ _)
  refine ⟨ResidueField V, inferInstance, φ, B.map s, p, (Q.submatrix p id).map s, ?_, ?_, ?_, ?_⟩
  · rw [Matrix.submatrix_map, hp, Matrix.map_one s (map_zero s) (map_one s)]
  · have hq' : (fun i o => φ (T i.1 i.2 o) : Matrix (Fin m × Fin n) (Fin k) (ResidueField V)) =
        Q.map s := by
      ext i o
      exact (hres (i.1, i.2, o)).symm
    rw [hq', ← Matrix.map_mul]
    exact congrArg (fun M : Matrix _ _ V => M.map s) hfactor
  · exact (Nat.add_le_add_right hrankB r).trans hrankA
  · exact (Nat.add_le_add_right hrankBT r).trans hrankAT

end OpenTanuki
