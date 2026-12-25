import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.MatrixMultiplicationOneLayerBoundary

/-! Over every field and for every corner coefficient `λ`, the one-layer boundary of `(a+1) × (b+1)`
by `(b+1) × (c+1)` matrix multiplication has tensor rank at least
`max((a+1)(b+1), (b+1)(c+1), (a+1)(c+1))`. Every entry of each factor and of the output meets a term
`x_{ij} y_{jk}` with coefficient `1` that involves the last index and does not involve all three
last indices, and no other entry meets the same pair, so each flattening has a private witness for
every index. -/

namespace MatrixAlgebras.R010094

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, for positive `a`, `b`, and `c` and every `λ ∈ F`, the one-layer boundary
`S_λ` of `⟨a + 1, b + 1, c + 1⟩` has tensor rank at least
`max ((a + 1) * (b + 1)) (max ((b + 1) * (c + 1)) ((a + 1) * (c + 1)))`. -/
theorem main (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (F : Type*) [Field F] (lam : F) :
    max ((a + 1) * (b + 1)) (max ((b + 1) * (c + 1)) ((a + 1) * (c + 1))) ≤
      bilinearRank (matrixMultiplicationOneLayerBoundary F a b c lam) := by
  have hT : ∀ (i i' : Fin (a + 1)) (j j' : Fin (b + 1)) (k k' : Fin (c + 1)),
      Tensor.oneLayerBoundary F a b c lam (finProdFinEquiv (i, j)) (finProdFinEquiv (j', k))
        (finProdFinEquiv (i', k')) =
      if i = i' ∧ j = j' ∧ k = k' then
        (if (i : ℕ) < a ∧ (j : ℕ) < b ∧ (k : ℕ) < c then 0
          else if (i : ℕ) = a ∧ (j : ℕ) = b ∧ (k : ℕ) = c then lam else 1)
      else 0 := by
    intro i i' j j' k k'
    simp only [Tensor.oneLayerBoundary, Equiv.symm_apply_apply]
  have key : ∀ {i i' : Fin (a + 1)} {j j' : Fin (b + 1)} {k k' : Fin (c + 1)},
      Tensor.oneLayerBoundary F a b c lam (finProdFinEquiv (i, j)) (finProdFinEquiv (j', k))
        (finProdFinEquiv (i', k')) ≠ 0 → i = i' ∧ j = j' ∧ k = k' := by
    intro i i' j j' k k' h
    rw [hT] at h
    by_contra hc
    exact h (ite_eq_right hc)
  have one : ∀ {i : Fin (a + 1)} {j : Fin (b + 1)} {k : Fin (c + 1)},
      ¬((i : ℕ) < a ∧ (j : ℕ) < b ∧ (k : ℕ) < c) → ¬((i : ℕ) = a ∧ (j : ℕ) = b ∧ (k : ℕ) = c) →
      Tensor.oneLayerBoundary F a b c lam (finProdFinEquiv (i, j)) (finProdFinEquiv (j, k))
        (finProdFinEquiv (i, k)) ≠ 0 := by
    intro i j k h1 h2
    rw [hT, ite_eq_left ⟨rfl, rfl, rfl⟩, ite_eq_right h1, ite_eq_right h2]
    exact one_ne_zero
  refine max_le ?_ (max_le ?_ ?_)
  · refine le_bilinearRank_tensorBilin_first _ (fun x =>
      if ((finProdFinEquiv.symm x).1 : ℕ) = a ∧ ((finProdFinEquiv.symm x).2 : ℕ) = b then
        (finProdFinEquiv (Fin.last b, 0), finProdFinEquiv (Fin.last a, 0))
      else (finProdFinEquiv ((finProdFinEquiv.symm x).2, Fin.last c),
        finProdFinEquiv ((finProdFinEquiv.symm x).1, Fin.last c))) (fun _ => 0)
      (fun x => ?_) (fun x x' hne hz => ?_)
    · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
      simp only [Equiv.symm_apply_apply]
      split_ifs with h
      · have hi : i = Fin.last a := Fin.ext (by simp [h.1])
        have hj : j = Fin.last b := Fin.ext (by simp [h.2])
        subst hi hj
        exact one (by simp) (by simp; omega)
      · exact one (by simp only [Fin.val_last]; omega) (by simp only [Fin.val_last]; omega)
    · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
      obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective x'
      simp only [Equiv.symm_apply_apply] at hz
      split_ifs at hz with h
      · obtain ⟨h1, h2, -⟩ := key hz
        have hi : i = Fin.last a := Fin.ext (by simp [h.1])
        have hj : j = Fin.last b := Fin.ext (by simp [h.2])
        subst hi hj h1 h2
        exact (hne rfl).elim
      · obtain ⟨h1, h2, -⟩ := key hz
        subst h1 h2
        exact (hne rfl).elim
  · refine le_bilinearRank_tensorBilin_second _ (fun y =>
      if ((finProdFinEquiv.symm y).1 : ℕ) = b ∧ ((finProdFinEquiv.symm y).2 : ℕ) = c then
        (finProdFinEquiv (0, Fin.last b), finProdFinEquiv (0, Fin.last c))
      else (finProdFinEquiv (Fin.last a, (finProdFinEquiv.symm y).1),
        finProdFinEquiv (Fin.last a, (finProdFinEquiv.symm y).2))) (fun _ => 0)
      (fun y => ?_) (fun y y' hne hz => ?_)
    · obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective y
      simp only [Equiv.symm_apply_apply]
      split_ifs with h
      · have hj : j = Fin.last b := Fin.ext (by simp [h.1])
        have hk : k = Fin.last c := Fin.ext (by simp [h.2])
        subst hj hk
        exact one (by simp) (by simp; omega)
      · exact one (by simp only [Fin.val_last]; omega) (by simp only [Fin.val_last]; omega)
    · obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective y
      obtain ⟨⟨j', k'⟩, rfl⟩ := finProdFinEquiv.surjective y'
      simp only [Equiv.symm_apply_apply] at hz
      split_ifs at hz with h
      · obtain ⟨-, h1, h2⟩ := key hz
        have hj : j = Fin.last b := Fin.ext (by simp [h.1])
        have hk : k = Fin.last c := Fin.ext (by simp [h.2])
        subst hj hk h1 h2
        exact (hne rfl).elim
      · obtain ⟨-, h1, h2⟩ := key hz
        subst h1 h2
        exact (hne rfl).elim
  · refine le_bilinearRank_tensorBilin_third _ (fun z =>
      if ((finProdFinEquiv.symm z).1 : ℕ) < a ∧ ((finProdFinEquiv.symm z).2 : ℕ) < c then
        (finProdFinEquiv ((finProdFinEquiv.symm z).1, Fin.last b),
          finProdFinEquiv (Fin.last b, (finProdFinEquiv.symm z).2))
      else (finProdFinEquiv ((finProdFinEquiv.symm z).1, 0),
        finProdFinEquiv (0, (finProdFinEquiv.symm z).2))) (fun _ => 0)
      (fun z => ?_) (fun z z' hne hz => ?_)
    · obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective z
      simp only [Equiv.symm_apply_apply]
      split_ifs with h
      · exact one (by simp only [Fin.val_last]; omega) (by simp only [Fin.val_last]; omega)
      · exact one (by simp only [Fin.val_zero]; omega) (by simp only [Fin.val_zero]; omega)
    · obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective z
      obtain ⟨⟨i', k'⟩, rfl⟩ := finProdFinEquiv.surjective z'
      simp only [Equiv.symm_apply_apply] at hz
      split_ifs at hz with h
      · obtain ⟨h1, -, h2⟩ := key hz
        subst h1 h2
        exact (hne rfl).elim
      · obtain ⟨h1, -, h2⟩ := key hz
        subst h1 h2
        exact (hne rfl).elim

end MatrixAlgebras.R010094
