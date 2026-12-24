import OpenTanuki.Border.Basic

/-! Border rank does not increase under linear maps on the three modes and is invariant under
cyclic permutation of the modes. Each statement substitutes linear forms into a polynomial
equation of the secant variety, which gives another equation. -/

namespace OpenTanuki

open MvPolynomial

variable {F : Type*} [Field F] {m n k m' n' k' r : ℕ}

private theorem eval_bind₁_eq (x : TensorCoordinate m n k → F)
    (lin : TensorCoordinate m' n' k' → MvPolynomial (TensorCoordinate m n k) F)
    (f : MvPolynomial (TensorCoordinate m' n' k') F) :
    MvPolynomial.eval x (bind₁ lin f) = MvPolynomial.eval (fun c => MvPolynomial.eval x (lin c)) f :=
  eval₂Hom_bind₁ (RingHom.id F) x lin f

/-- Substituting `lin` into equations of the secant variety gives equations, when `lin` sends
the generic decomposition to a substitution `v` of the generic decomposition. -/
private theorem borderRankLE_of_substitution {T : Tensor m n k F} {T' : Tensor m' n' k' F}
    (h : BorderRankLE T r)
    (lin : TensorCoordinate m' n' k' → MvPolynomial (TensorCoordinate m n k) F)
    (v : DecompositionVariable m' n' k' r → MvPolynomial (DecompositionVariable m n k r) F)
    (hgen : ∀ c, bind₁ (genericDecomposition F m n k r) (lin c) =
      bind₁ v (genericDecomposition F m' n' k' r c))
    (hval : ∀ c, MvPolynomial.eval (tensorCoordinates T) (lin c) = tensorCoordinates T' c) :
    BorderRankLE T' r := by
  intro f hf
  have h₀ : bind₁ (genericDecomposition F m n k r) (bind₁ lin f) = 0 := by
    rw [bind₁_bind₁]
    simp only [hgen]
    rw [← bind₁_bind₁, hf, map_zero]
  have h₁ := h _ h₀
  rw [eval_bind₁_eq] at h₁
  simpa only [hval] using h₁

theorem BorderRankLE.cycle {T : Tensor m n k F} (h : BorderRankLE T r) : BorderRankLE T.cycle r := by
  refine borderRankLE_of_substitution h (fun c => X (c.2.2, c.1, c.2.1))
    (fun
      | (t, .inl j) => X (t, .inr (.inl j))
      | (t, .inr (.inl o)) => X (t, .inr (.inr o))
      | (t, .inr (.inr i)) => X (t, .inl i)) ?_ ?_
  · intro c
    simp only [bind₁_X_right, genericDecomposition, map_sum, map_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  · intro c
    simp [tensorCoordinates, Tensor.cycle]

/-- Exchanging the first two modes preserves a border-rank bound. -/
theorem BorderRankLE.swap {T : Tensor m n k F} (h : BorderRankLE T r) : BorderRankLE T.swap r := by
  refine borderRankLE_of_substitution h (fun c => X (c.2.1, c.1, c.2.2))
    (fun
      | (t, .inl j) => X (t, .inr (.inl j))
      | (t, .inr (.inl i)) => X (t, .inl i)
      | (t, .inr (.inr o)) => X (t, .inr (.inr o))) ?_ ?_
  · intro c
    simp only [bind₁_X_right, genericDecomposition, map_sum, map_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  · intro c
    simp [tensorCoordinates, Tensor.swap]

theorem BorderRankLE.mapFirst {T : Tensor m n k F} (h : BorderRankLE T r)
    (P : Matrix (Fin m') (Fin m) F) : BorderRankLE (Tensor.mapFirst P T) r := by
  refine borderRankLE_of_substitution h (fun c => ∑ i, C (P c.1 i) * X (i, c.2.1, c.2.2))
    (fun
      | (t, .inl i') => ∑ i, C (P i' i) * X (t, .inl i)
      | (t, .inr j) => X (t, .inr j)) ?_ ?_
  · intro c
    simp only [map_sum, map_mul, bind₁_X_right, bind₁_C_right, genericDecomposition,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  · intro c
    simp [tensorCoordinates, Tensor.mapFirst]

theorem BorderRankLE.mapSecond {T : Tensor m n k F} (h : BorderRankLE T r)
    (Q : Matrix (Fin n') (Fin n) F) : BorderRankLE (Tensor.mapSecond Q T) r := by
  have e : Tensor.mapSecond Q T = (Tensor.mapFirst Q T.cycle).cycle.cycle := by
    funext i j o
    rfl
  rw [e]
  exact (h.cycle.mapFirst Q).cycle.cycle

theorem BorderRankLE.mapThird {T : Tensor m n k F} (h : BorderRankLE T r)
    (S : Matrix (Fin k') (Fin k) F) : BorderRankLE (Tensor.mapThird S T) r := by
  have e : Tensor.mapThird S T = (Tensor.mapFirst S T.cycle.cycle).cycle := by
    funext i j o
    rfl
  rw [e]
  exact (h.cycle.cycle.mapFirst S).cycle

theorem BorderRankLE.transform {T : Tensor m n k F} (h : BorderRankLE T r)
    (P : Matrix (Fin m') (Fin m) F) (Q : Matrix (Fin n') (Fin n) F) (S : Matrix (Fin k') (Fin k) F) :
    BorderRankLE (T.transform P Q S) r :=
  ((h.mapThird S).mapSecond Q).mapFirst P

theorem borderRank_transform_le (T : Tensor m n k F) (P : Matrix (Fin m') (Fin m) F)
    (Q : Matrix (Fin n') (Fin n) F) (S : Matrix (Fin k') (Fin k) F) :
    borderRank (T.transform P Q S) ≤ borderRank T :=
  borderRank_le_iff.mpr ((borderRankLE_borderRank T).transform P Q S)

theorem IsRestriction.borderRank_le {T' : Tensor m' n' k' F} {T : Tensor m n k F}
    (h : IsRestriction T' T) : borderRank T' ≤ borderRank T := by
  obtain ⟨P, Q, S, rfl⟩ := h
  exact borderRank_transform_le T P Q S

theorem Equivalent.borderRank_eq {T' : Tensor m' n' k' F} {T : Tensor m n k F}
    (h : Equivalent T' T) : borderRank T' = borderRank T :=
  le_antisymm h.1.borderRank_le h.2.borderRank_le

@[simp] theorem borderRank_cycle (T : Tensor m n k F) : borderRank T.cycle = borderRank T := by
  apply le_antisymm
  · exact borderRank_le_iff.mpr (borderRankLE_borderRank T).cycle
  · have h := (borderRankLE_borderRank T.cycle).cycle.cycle
    exact borderRank_le_iff.mpr h

/-- Exchanging the first two modes preserves border rank. -/
@[simp] theorem borderRank_swap (T : Tensor m n k F) : borderRank T.swap = borderRank T := by
  apply le_antisymm (borderRank_le_iff.mpr (borderRankLE_borderRank T).swap)
  have h := (borderRankLE_borderRank T.swap).swap
  rw [Tensor.swap_swap] at h
  exact borderRank_le_iff.mpr h

end OpenTanuki
