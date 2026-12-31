import Catalogue.Maps.MatrixMultiplicationOneLayerBoundary
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.SelectionFlattening

/-! For positive `a`, `b`, `c` the one-layer boundary `S_λ` of `⟨a+1, b+1, c+1⟩` is concise: in each
of the three flattenings, every basis index selects a pair of indices of the other two modes that
meets its own slice with coefficient one and every other slice with coefficient zero. A term
`x_ij y_jk z_ik` with `i`, `j`, `k` not all last and not all in the core has coefficient one, so
the selection uses a last index wherever possible and the index `0` of the remaining mode at the
corner. Each flattening then has an identity submatrix of full size, and the border rank is at
least each of the three dimensions. -/

namespace MatrixAlgebras.R000129
open OpenTanuki Catalogue

section OneLayer

variable {F : Type*} [Field F]

/-- The coefficient of `x_ij y_jk` in the output `z_ik` of the one-layer boundary. -/
def cf (a b c : ℕ) (lam : F) (i : Fin (a + 1)) (j : Fin (b + 1)) (k : Fin (c + 1)) : F :=
  if (i : ℕ) < a ∧ (j : ℕ) < b ∧ (k : ℕ) < c then 0
  else if (i : ℕ) = a ∧ (j : ℕ) = b ∧ (k : ℕ) = c then lam else 1

theorem olb_entry (a b c : ℕ) (lam : F) (i i' : Fin (a + 1)) (j j' : Fin (b + 1))
    (k k' : Fin (c + 1)) :
    Tensor.oneLayerBoundary F a b c lam (finProdFinEquiv (i, j)) (finProdFinEquiv (j', k))
        (finProdFinEquiv (i', k')) =
      if i = i' ∧ j = j' ∧ k = k' then cf a b c lam i j k else 0 := by
  simp only [Tensor.oneLayerBoundary, Equiv.symm_apply_apply, cf]

theorem cf_eq_one {a b c : ℕ} {lam : F} {i : Fin (a + 1)} {j : Fin (b + 1)} {k : Fin (c + 1)}
    (h₁ : ¬((i : ℕ) < a ∧ (j : ℕ) < b ∧ (k : ℕ) < c))
    (h₂ : ¬((i : ℕ) = a ∧ (j : ℕ) = b ∧ (k : ℕ) = c)) : cf a b c lam i j k = 1 := by
  simp only [cf, h₁, h₂, ↓reduceIte]

theorem ite_zero_of_not {P : Prop} [Decidable P] {x : F} (h : ¬P) :
    (if P then x else 0) = 0 := by
  simp [h]

theorem pair_eq_iff {p q : ℕ} (i i' : Fin p) (j j' : Fin q) :
    finProdFinEquiv (i, j) = finProdFinEquiv (i', j') ↔ i = i' ∧ j = j' := by
  rw [EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]

/-- The selected index of the third mode: the last one, or `0` at the corner. -/
def ksel (a b c : ℕ) (i : Fin (a + 1)) (j : Fin (b + 1)) : Fin (c + 1) :=
  if (i : ℕ) = a ∧ (j : ℕ) = b then 0 else Fin.last c

/-- The selected index of the first mode: the last one, or `0` at the corner. -/
def isel (a b c : ℕ) (j : Fin (b + 1)) (k : Fin (c + 1)) : Fin (a + 1) :=
  if (j : ℕ) = b ∧ (k : ℕ) = c then 0 else Fin.last a

/-- The selected index of the second mode: the last one, or `0` at the corner. -/
def jsel (a b c : ℕ) (i : Fin (a + 1)) (k : Fin (c + 1)) : Fin (b + 1) :=
  if (i : ℕ) = a ∧ (k : ℕ) = c then 0 else Fin.last b

theorem cf_ksel {a b c : ℕ} {lam : F} (hc : 1 ≤ c) (i : Fin (a + 1)) (j : Fin (b + 1)) :
    cf a b c lam i j (ksel a b c i j) = 1 := by
  unfold ksel
  split_ifs with h
  · exact cf_eq_one (by simp only [Fin.val_zero]; omega) (by simp only [Fin.val_zero]; omega)
  · exact cf_eq_one (by simp only [Fin.val_last]; omega) (by simp only [Fin.val_last]; tauto)

theorem cf_isel {a b c : ℕ} {lam : F} (ha : 1 ≤ a) (j : Fin (b + 1)) (k : Fin (c + 1)) :
    cf a b c lam (isel a b c j k) j k = 1 := by
  unfold isel
  split_ifs with h
  · exact cf_eq_one (by simp only [Fin.val_zero]; omega) (by simp only [Fin.val_zero]; omega)
  · exact cf_eq_one (by simp only [Fin.val_last]; omega) (by simp only [Fin.val_last]; tauto)

theorem cf_jsel {a b c : ℕ} {lam : F} (hb : 1 ≤ b) (i : Fin (a + 1)) (k : Fin (c + 1)) :
    cf a b c lam i (jsel a b c i k) k = 1 := by
  unfold jsel
  split_ifs with h
  · exact cf_eq_one (by simp only [Fin.val_zero]; omega) (by simp only [Fin.val_zero]; omega)
  · exact cf_eq_one (by simp only [Fin.val_last]; omega) (by simp only [Fin.val_last]; tauto)

theorem le_first {a b c : ℕ} (lam : F) (hc : 1 ≤ c) :
    (a + 1) * (b + 1) ≤ borderRank (Tensor.oneLayerBoundary F a b c lam) := by
  apply le_borderRank_of_selection_first _ fun x =>
    (finProdFinEquiv ((finProdFinEquiv.symm x).2,
        ksel a b c (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2),
      finProdFinEquiv ((finProdFinEquiv.symm x).1,
        ksel a b c (finProdFinEquiv.symm x).1 (finProdFinEquiv.symm x).2))
  intro x x'
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨i', j'⟩, rfl⟩ := finProdFinEquiv.surjective x'
  simp only [Equiv.symm_apply_apply]
  rw [olb_entry]
  simp only [pair_eq_iff]
  by_cases h : i = i' ∧ j = j'
  · obtain ⟨rfl, rfl⟩ := h
    simp [cf_ksel hc i j]
  · rw [ite_zero_of_not h, ite_zero_of_not]
    exact fun h' => h ⟨h'.1, h'.2.1⟩

theorem le_second {a b c : ℕ} (lam : F) (ha : 1 ≤ a) :
    (b + 1) * (c + 1) ≤ borderRank (Tensor.oneLayerBoundary F a b c lam) := by
  apply le_borderRank_of_selection_second _ fun y =>
    (finProdFinEquiv (isel a b c (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm y).2,
        (finProdFinEquiv.symm y).2),
      finProdFinEquiv (isel a b c (finProdFinEquiv.symm y).1 (finProdFinEquiv.symm y).2,
        (finProdFinEquiv.symm y).1))
  intro y y'
  obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨j', k'⟩, rfl⟩ := finProdFinEquiv.surjective y'
  simp only [Equiv.symm_apply_apply]
  rw [olb_entry]
  simp only [pair_eq_iff]
  by_cases h : j = j' ∧ k = k'
  · obtain ⟨rfl, rfl⟩ := h
    simp [cf_isel ha j k]
  · rw [ite_zero_of_not h, ite_zero_of_not]
    exact fun h' => h ⟨h'.2.1.symm, h'.2.2⟩

theorem le_third {a b c : ℕ} (lam : F) (hb : 1 ≤ b) :
    (a + 1) * (c + 1) ≤ borderRank (Tensor.oneLayerBoundary F a b c lam) := by
  apply le_borderRank_of_selection_third _ fun z =>
    (finProdFinEquiv ((finProdFinEquiv.symm z).1,
        jsel a b c (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2),
      finProdFinEquiv (jsel a b c (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2,
        (finProdFinEquiv.symm z).2))
  intro z z'
  obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective z
  obtain ⟨⟨i', k'⟩, rfl⟩ := finProdFinEquiv.surjective z'
  simp only [Equiv.symm_apply_apply]
  rw [olb_entry]
  simp only [pair_eq_iff]
  by_cases h : i = i' ∧ k = k'
  · obtain ⟨rfl, rfl⟩ := h
    simp [cf_jsel hb i k]
  · rw [ite_zero_of_not h, ite_zero_of_not]
    exact fun h' => h ⟨h'.1.symm, h'.2.2.symm⟩

end OneLayer

theorem main (R : Type) [Field R] (a b c : ℕ) (lam : R) (h_a : 1 ≤ a) (h_b : 1 ≤ b) (h_c : 1 ≤ c) :
    ((max ((a + 1) * (b + 1)) ((max ((b + 1) * (c + 1)) ((a + 1) * (c + 1)))))) ≤ OpenTanuki.bilinearBorderRank (Catalogue.matrixMultiplicationOneLayerBoundary R a b c lam) := by
  rw [bilinearBorderRank_of_eval _ _ fun _ _ => rfl]
  exact max_le (le_first lam h_c) (max_le (le_second lam h_a) (le_third lam h_b))

end MatrixAlgebras.R000129