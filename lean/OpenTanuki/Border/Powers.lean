import OpenTanuki.Border.Approximation
import OpenTanuki.Border.Flattening
import OpenTanuki.Tensor.Power
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Algebra.Polynomial.BigOperators

/-! Taking Kronecker powers converts a secant-ideal border rank bound to an exact
rank bound with a polynomial factor. Interpolation uses a finite grid of powers
of an indeterminate, so the bound holds over finite fields as well. -/

namespace OpenTanuki

open Finset MvPolynomial Module

variable {F : Type*} [Field F] {m n k r : ℕ}

private noncomputable def gridPoint {σ : Type*} {D : ℕ} (a : σ → Fin (D + 1)) (i : σ) : Polynomial F :=
  Polynomial.X ^ (a i).val

private theorem eq_zero_of_grid_evaluations {σ : Type*} [Finite σ] {D : ℕ}
    (p : MvPolynomial σ F) (hp : p.totalDegree ≤ D)
    (h : ∀ a : σ → Fin (D + 1), eval₂Hom Polynomial.C (gridPoint a) p = 0) : p = 0 := by
  classical
  let f : F →+* Polynomial F := Polynomial.C
  let e : Fin (D + 1) ↪ Polynomial F := ⟨fun i => Polynomial.X ^ i.val, fun i j hij => by
    apply Fin.ext
    simpa only [Polynomial.natDegree_X_pow] using congrArg Polynomial.natDegree hij⟩
  let S := univ.map e
  have hS : S.card = D + 1 := by rw [card_map, card_univ, Fintype.card_fin]
  apply MvPolynomial.map_injective f Polynomial.C_injective
  rw [map_zero]
  apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _ (fun _ => S)
  · intro i
    rw [hS]
    have hD : (MvPolynomial.map f p).totalDegree ≤ p.totalDegree :=
      Finset.sup_mono (MvPolynomial.support_map_subset f p)
    exact Nat.lt_succ_of_le ((MvPolynomial.degreeOf_le_totalDegree _ _).trans (hD.trans hp))
  · intro x hx
    have he : ∀ i, ∃ j : Fin (D + 1), e j = x i := fun i => by
      obtain ⟨j, -, hj⟩ := mem_map.mp (hx i)
      exact ⟨j, hj⟩
    choose a ha using he
    have heq : gridPoint (F := F) a = x := funext ha
    rw [MvPolynomial.eval_map, ← heq]
    exact h a

private theorem degree_kronPow_le {R : Type*} [CommRing R] (deg : R → ℕ)
    (hzero : deg 0 = 0) (hone : deg 1 = 0) (hmul : ∀ x y, deg (x * y) ≤ deg x + deg y)
    (T : Tensor m n k R) {D : ℕ} (hT : ∀ i j o, deg (T i j o) ≤ D) (N : ℕ) :
    ∀ i j o, deg (T.kronPow N i j o) ≤ D * N := by
  induction N with
  | zero =>
    intro i j o
    simp only [Tensor.kronPow_zero, Tensor.unit, Nat.mul_zero]
    split <;> simp [hzero, hone]
  | succ N ih =>
    intro i j o
    rw [Tensor.kronPow_succ, Nat.mul_succ]
    unfold Tensor.kron
    exact (hmul _ _).trans (Nat.add_le_add (ih _ _ _) (hT _ _ _))

private theorem generic_totalDegree_le (i : TensorCoordinate m n k) :
    (genericDecomposition F m n k r i).totalDegree ≤ 3 := by
  classical
  apply MvPolynomial.totalDegree_finsetSum_le
  intro t _
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_X]
  exact Nat.add_le_add_right ((MvPolynomial.totalDegree_mul _ _).trans (by simp)) 1

private noncomputable def gridTensor {D : ℕ} (a : DecompositionVariable m n k r → Fin (D + 1)) :
    Tensor m n k (Polynomial F) := fun i j o =>
  ∑ t, gridPoint a (t, .inl i) * gridPoint a (t, .inr (.inl j)) * gridPoint a (t, .inr (.inr o))

private noncomputable def gridDecomposition {D : ℕ} (a : DecompositionVariable m n k r → Fin (D + 1)) :
    Decomposition (gridTensor (F := F) a) r where
  a t i := gridPoint a (t, .inl i)
  b t j := gridPoint a (t, .inr (.inl j))
  c t o := gridPoint a (t, .inr (.inr o))
  coefficients _ _ _ := rfl

private theorem gridTensor_eq_eval {D : ℕ} (a : DecompositionVariable m n k r → Fin (D + 1)) :
    (fun i j o => eval₂Hom Polynomial.C (gridPoint a) (genericDecomposition F m n k r (i, j, o))) =
      gridTensor (F := F) a := by
  funext i j o
  simp [genericDecomposition, gridTensor]

private theorem gridTensor_degree_le {D : ℕ} (a : DecompositionVariable m n k r → Fin (D + 1)) :
    ∀ i j o, ((gridTensor (F := F) a) i j o).natDegree ≤ 3 * D := by
  intro i j o
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro t _
  refine Polynomial.natDegree_mul_le.trans (Nat.add_le_add Polynomial.natDegree_mul_le le_rfl) |>.trans ?_
  simp only [gridPoint, Polynomial.natDegree_X_pow]
  have h₁ := (a (t, .inl i)).isLt
  have h₂ := (a (t, .inr (.inl j))).isLt
  have h₃ := (a (t, .inr (.inr o))).isLt
  omega

private def pointTensor {p q s : ℕ} (c : TensorCoordinate p q s) : Tensor p q s F :=
  fun i j o => if c = (i, j, o) then 1 else 0

private theorem evaluate_linearForm_tensor {p q s : ℕ} (ℓ : Tensor p q s F →ₗ[F] F)
    (T : Tensor p q s F) : ℓ T = ∑ c, ℓ (pointTensor c) * tensorCoordinates T c := by
  classical
  have he : T = ∑ c : TensorCoordinate p q s, tensorCoordinates T c • pointTensor c := by
    funext i j o
    simp [pointTensor, tensorCoordinates, mul_ite, smul_eq_mul]
  conv_lhs => rw [he]
  simp only [map_sum, map_smul, smul_eq_mul, mul_comm]

private theorem tensorRank_finsetSum_le {ι : Type*} (s : Finset ι) (T : ι → Tensor m n k F) :
    tensorRank (∑ i ∈ s, T i) ≤ ∑ i ∈ s, tensorRank (T i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    exact (tensorRank_add_le _ _).trans (Nat.add_le_add_left ih _)

private theorem map_kronPow_sum {A B : Type*} [CommRing A] [CommRing B]
    (f : A →+* B) (P : Tensor m n k A) (Q : Tensor m n k B)
    (he : (fun i j o => f (P i j o)) = Q) (N : ℕ)
    (c : TensorCoordinate (m ^ N) (n ^ N) (k ^ N) → A) :
    f (∑ i, c i * tensorCoordinates (P.kronPow N) i) =
      ∑ i, f (c i) * tensorCoordinates (Q.kronPow N) i := by
  have hpow := Tensor.kronPow_map f P N
  rw [he] at hpow
  simp only [map_sum, map_mul, tensorCoordinates]
  exact sum_congr rfl fun i _ =>
    congrArg (f (c i) * ·) (congrFun (congrFun (congrFun hpow i.1) i.2.1) i.2.2)

set_option maxHeartbeats 1200000 in
/-- A tensor of border rank at most `r` has exact Kronecker power ranks bounded by
`r ^ N` times an explicit polynomial in `N`. -/
theorem BorderRankLE.tensorRank_kronPow_le {T : Tensor m n k F} (h : BorderRankLE T r) (N : ℕ) :
    tensorRank (T.kronPow N) ≤
      ((3 * N + 1) ^ (r * (m + (n + k))) * (9 * N ^ 2 + 1) * (9 * N ^ 2 + 2).choose 2) * r ^ N := by
  classical
  let D := 3 * N
  let K := 9 * N ^ 2
  let I := (DecompositionVariable m n k r → Fin (D + 1)) × Fin (K + 1)
  let B (a : I) := ((gridTensor (F := F) a.1).kronPow N).polynomialCoeff a.2.val
  let W := Submodule.span F (Set.range B)
  have hW : T.kronPow N ∈ W := by
    by_contra hnot
    obtain ⟨ℓ, hℓ, hzero⟩ := W.exists_dual_map_eq_bot_of_notMem hnot inferInstance
    have hz (a : I) : ℓ (B a) = 0 := by
      have hh : ℓ (B a) ∈ W.map ℓ := Submodule.mem_map.mpr
        ⟨B a, Submodule.subset_span (Set.mem_range_self _), rfl⟩
      rwa [hzero, Submodule.mem_bot] at hh
    let C := TensorCoordinate (m ^ N) (n ^ N) (k ^ N)
    let c (i : C) := ℓ (pointTensor i)
    let P : Tensor m n k (MvPolynomial (TensorCoordinate m n k) F) := genericTensor F m n k
    let Q : Tensor m n k (MvPolynomial (DecompositionVariable m n k r) F) := fun i j o =>
      genericDecomposition F m n k r (i, j, o)
    let p := ∑ i : C, MvPolynomial.C (c i) * tensorCoordinates (P.kronPow N) i
    let q := ∑ i : C, MvPolynomial.C (c i) * tensorCoordinates (Q.kronPow N) i
    have hpq : bind₁ (genericDecomposition F m n k r) p = q := by
      let f := MvPolynomial.eval₂Hom MvPolynomial.C (genericDecomposition F m n k r)
      have he : (fun i j o => f (P i j o)) = Q := by funext i j o; simp [f, P, Q, genericTensor]
      change f p = _
      simpa only [p, q, f, Function.comp_apply, MvPolynomial.eval₂Hom_C] using
        map_kronPow_sum f P Q he N (MvPolynomial.C ∘ c)
    have hval : MvPolynomial.eval (tensorCoordinates T) p = ℓ (T.kronPow N) := by
      let f := MvPolynomial.eval (tensorCoordinates T)
      have he : (fun i j o => f (P i j o)) = T := by funext i j o; simp [f, P, genericTensor, tensorCoordinates]
      rw [evaluate_linearForm_tensor]
      simpa only [p, f, c, Function.comp_apply, eval_C] using map_kronPow_sum f P T he N (MvPolynomial.C ∘ c)
    have hqD : q.totalDegree ≤ D := by
      apply MvPolynomial.totalDegree_finsetSum_le
      intro i _
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      rw [MvPolynomial.totalDegree_C, zero_add]
      exact degree_kronPow_le MvPolynomial.totalDegree MvPolynomial.totalDegree_zero
        MvPolynomial.totalDegree_one (fun _ _ => MvPolynomial.totalDegree_mul _ _) Q
        (fun i j o => generic_totalDegree_le (F := F) (r := r) (i, j, o)) N _ _ _
    have hq0 : q = 0 := by
      apply eq_zero_of_grid_evaluations q hqD
      intro a
      let f : MvPolynomial (DecompositionVariable m n k r) F →+* Polynomial F :=
        eval₂Hom Polynomial.C (gridPoint a)
      let Tₐ := (gridTensor (F := F) a).kronPow N
      have he : f q = ∑ i : C, Polynomial.C (c i) * tensorCoordinates Tₐ i := by
        simpa only [q, f, Tₐ, Function.comp_apply, eval₂Hom_C] using
          map_kronPow_sum f Q (gridTensor a) (gridTensor_eq_eval a) N (MvPolynomial.C ∘ c)
      have hd : ∀ i j o, (Tₐ i j o).natDegree ≤ K := by
        intro i j o
        have hd := degree_kronPow_le Polynomial.natDegree Polynomial.natDegree_zero Polynomial.natDegree_one
          (fun _ _ => Polynomial.natDegree_mul_le) (gridTensor (F := F) a) (gridTensor_degree_le a) N i j o
        have heK : K = 3 * D * N := by dsimp only [K, D]; ring
        rw [heK]
        exact hd
      apply Polynomial.ext
      intro j
      rw [he, Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
      simp only [Polynomial.coeff_C_mul]
      by_cases hj : j ≤ K
      · have hh := hz (a, ⟨j, Nat.lt_succ_of_le hj⟩)
        rw [evaluate_linearForm_tensor] at hh
        exact hh
      · apply sum_eq_zero
        intro i _
        change c i * (Tₐ i.1 i.2.1 i.2.2).coeff j = 0
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hd _ _ _).trans_lt (lt_of_not_ge hj)), mul_zero]
    rw [← hval] at hℓ
    exact hℓ (h p (hpq.trans hq0))
  obtain ⟨s, hs⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp hW
  have hb (a : I) : tensorRank (B a) ≤ r ^ N * (K + 2).choose 2 := by
    have hpow := tensorRank_le (((gridDecomposition (F := F) a.1).kronPow N).polynomialCoeff a.2.val)
    have ha := a.2.isLt
    exact hpow.trans (Nat.mul_le_mul_left _ (Nat.choose_le_choose 2 (by omega)))
  have hi : Fintype.card I = (D + 1) ^ (r * (m + (n + k))) * (K + 1) := by
    simp [I]
  calc
    tensorRank (T.kronPow N) = tensorRank (∑ a : I, s a • B a) := congrArg tensorRank hs.symm
    _ ≤ ∑ a : I, tensorRank (s a • B a) := tensorRank_finsetSum_le _ _
    _ ≤ ∑ _a : I, r ^ N * (K + 2).choose 2 := sum_le_sum fun a _ =>
      (tensorRank_smul_le _ _).trans (hb a)
    _ = _ := by rw [sum_const, card_univ, hi, nsmul_eq_mul]; dsimp [D, K]; ac_rfl

end OpenTanuki
