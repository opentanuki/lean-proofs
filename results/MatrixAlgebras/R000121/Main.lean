import Catalogue.Maps.MatrixWeightedOneLayerBoundary
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.DiagonalMinor

/-! For positive `a`, `b`, `c`, every flattening of the matrix-weighted one-layer boundary
`S_{D,λ}` has an identity submatrix of size one less than its dimension, whatever `D_a`, `D_b`,
`D_c` and `λ`. In the first flattening, an entry of `X_0` meets `w` in the last column of the
output, an entry of `x` meets the first entry of `v`, and an entry of `u` meets the first column of
`Y_0`; the weighted terms never reach these pairs, because each of them carries `α`, `β` or the
corner of the output. The second and third flattenings select their pairs in the same way
through the first row of `X` and the first row of `Y`, which exist because `a` and `b` are
positive. Each identity submatrix bounds the border rank from below. -/

namespace MatrixAlgebras.R000121
open OpenTanuki Catalogue

section Helpers

variable {R : Type} [Field R]

theorem sum_cs_ite {n : ℕ} (p : Fin (n + 1)) (g : Fin n → R) :
    ∑ j : Fin n, (if j.castSucc = p then g j else 0) = if h : (p : ℕ) < n then g ⟨p, h⟩ else 0 := by
  induction p using Fin.lastCases with
  | last => simp [Fin.castSucc_ne_last]
  | cast q => simp [Fin.castSucc_inj, q.isLt]

theorem last_ne_of_lt {n : ℕ} {j : Fin (n + 1)} (h : (j : ℕ) < n) : Fin.last n ≠ j := by
  intro e
  rw [← e, Fin.val_last] at h
  exact lt_irrefl n h

theorem eq_last_of_not_lt {n : ℕ} {j : Fin (n + 1)} (h : ¬(j : ℕ) < n) : j = Fin.last n :=
  Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)

theorem lt_of_ne_last {n : ℕ} {j : Fin (n + 1)} (h : j ≠ Fin.last n) : (j : ℕ) < n := by
  by_contra h'
  exact h (eq_last_of_not_lt h')

/-- A diagonal minor indexed by all row pairs except the last one. -/
theorem le_of_key {n k p q : ℕ} (T : Tensor ((p + 1) * (q + 1)) n k R)
    (G : Fin (p + 1) → Fin (q + 1) → Fin n × Fin k)
    (hkey : ∀ (i i' : Fin (p + 1)) (j j' : Fin (q + 1)), ¬((i : ℕ) = p ∧ (j : ℕ) = q) → ¬((i' : ℕ) = p ∧ (j' : ℕ) = q) →
      T (finProdFinEquiv (i, j)) (G i' j').1 (G i' j').2 = if i = i' ∧ j = j' then 1 else 0) :
    p * q + p + q ≤ borderRank T := by
  have hlt : p * q + p + q < (p + 1) * (q + 1) := by nlinarith
  have hne : ∀ t : Fin (p * q + p + q),
      ¬(((finProdFinEquiv.symm (⟨t, by omega⟩ : Fin ((p + 1) * (q + 1)))).1 : ℕ) = p ∧
        ((finProdFinEquiv.symm (⟨t, by omega⟩ : Fin ((p + 1) * (q + 1)))).2 : ℕ) = q) := by
    intro t ⟨h1, h2⟩
    have e := congrArg Fin.val (finProdFinEquiv.apply_symm_apply
      (⟨t, by omega⟩ : Fin ((p + 1) * (q + 1))))
    rw [finProdFinEquiv_apply_val, h1, h2] at e
    have := t.isLt
    simp only at e
    nlinarith
  apply le_borderRank_of_diagonal_first T (fun t => ⟨t, by omega⟩)
    (fun t => G (finProdFinEquiv.symm (⟨t, by omega⟩ : Fin ((p + 1) * (q + 1)))).1
      (finProdFinEquiv.symm (⟨t, by omega⟩ : Fin ((p + 1) * (q + 1)))).2) (fun _ => 1)
    (fun _ => one_ne_zero)
  intro t t'
  have h := hkey _ _ _ _ (hne t) (hne t')
  rw [Prod.mk.eta, finProdFinEquiv.apply_symm_apply] at h
  rw [h]
  congr 1
  apply propext
  rw [← Prod.ext_iff, Equiv.apply_eq_iff_eq, Fin.mk.injEq, Fin.val_inj]

end Helpers

section Weighted

variable {R : Type} [Field R] {a b c : ℕ} (Da : Matrix (Fin a) (Fin a) R)
  (Db : Matrix (Fin b) (Fin b) R) (Dc : Matrix (Fin c) (Fin c) R) (lam : R)

/-- The selected pair of the first flattening for the row `(i, j)`. -/
def g₁ (a b c : ℕ) (i : Fin (a + 1)) (j : Fin (b + 1)) :
    Fin ((b + 1) * (c + 1)) × Fin ((a + 1) * (c + 1)) :=
  if (i : ℕ) < a ∧ (j : ℕ) < b then (finProdFinEquiv (j, Fin.last c), finProdFinEquiv (i, Fin.last c))
  else if (i : ℕ) < a then (finProdFinEquiv (Fin.last b, 0), finProdFinEquiv (i, 0))
  else (finProdFinEquiv (j, 0), finProdFinEquiv (Fin.last a, 0))

/-- The selected pair of the second flattening for the row `(j, k)`. -/
def g₂ (a b c : ℕ) (j : Fin (b + 1)) (k : Fin (c + 1)) :
    Fin ((a + 1) * (c + 1)) × Fin ((a + 1) * (b + 1)) :=
  if (j : ℕ) < b ∧ (k : ℕ) < c then (finProdFinEquiv (Fin.last a, k), finProdFinEquiv (Fin.last a, j))
  else if (j : ℕ) < b then (finProdFinEquiv (0, Fin.last c), finProdFinEquiv (0, j))
  else (finProdFinEquiv (0, k), finProdFinEquiv (0, Fin.last b))

/-- The selected pair of the third flattening for the row `(i, k)`. -/
def g₃ (a b c : ℕ) (i : Fin (a + 1)) (k : Fin (c + 1)) :
    Fin ((a + 1) * (b + 1)) × Fin ((b + 1) * (c + 1)) :=
  if (i : ℕ) < a ∧ (k : ℕ) < c then (finProdFinEquiv (i, Fin.last b), finProdFinEquiv (Fin.last b, k))
  else if (i : ℕ) < a then (finProdFinEquiv (i, 0), finProdFinEquiv (0, Fin.last c))
  else (finProdFinEquiv (Fin.last a, 0), finProdFinEquiv (0, k))

theorem key₁ (hc : 1 ≤ c) (i i' : Fin (a + 1)) (j j' : Fin (b + 1))
    (_hx : ¬((i : ℕ) = a ∧ (j : ℕ) = b)) (hx' : ¬((i' : ℕ) = a ∧ (j' : ℕ) = b)) :
    matrixWeightedOneLayerBoundary R a b c Da Db Dc lam (Pi.single (finProdFinEquiv (i, j)) 1)
      (Pi.single (g₁ a b c i' j').1 1) (g₁ a b c i' j').2 = if i = i' ∧ j = j' then 1 else 0 := by
  have hc0 : 0 < c := by omega
  unfold g₁
  by_cases h1 : (i' : ℕ) < a ∧ (j' : ℕ) < b
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    simp only [matrixWeightedOneLayerBoundary, LinearMap.mk₂_apply, Equiv.symm_apply_apply]
    simp only [h1.1, Fin.val_last, lt_irrefl, ↓reduceDIte, ↓reduceIte, Pi.single_apply,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    simp [ite_and, sum_cs_ite, last_ne_of_lt h1.2, h1.2, eq_comm (a := i'), eq_comm (a := j')]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : (i' : ℕ) < a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      have hj' : j' = Fin.last b := eq_last_of_not_lt (fun h => h1 ⟨h2, h⟩)
      subst hj'
      simp only [matrixWeightedOneLayerBoundary, LinearMap.mk₂_apply, Equiv.symm_apply_apply]
      simp only [h2, hc0, Fin.val_zero, ↓reduceDIte, ↓reduceIte,
        Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      simp [ite_and, eq_comm (a := i'), eq_comm (a := Fin.last b)]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      have hi' : i' = Fin.last a := eq_last_of_not_lt h2
      subst hi'
      have hj' : (j' : ℕ) < b := lt_of_ne_last (fun h => hx' ⟨by simp, by simp [h]⟩)
      simp only [matrixWeightedOneLayerBoundary, LinearMap.mk₂_apply, Equiv.symm_apply_apply]
      simp only [hc0, Fin.val_zero, Fin.val_last, lt_irrefl, ↓reduceDIte,
        Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      simp [ite_and, sum_cs_ite, last_ne_of_lt hj', hj', eq_comm (a := Fin.last a),
        eq_comm (a := j')]

theorem key₂ (ha : 1 ≤ a) (j j' : Fin (b + 1)) (k k' : Fin (c + 1))
    (hy' : ¬((j' : ℕ) = b ∧ (k' : ℕ) = c)) :
    matrixWeightedOneLayerBoundary R a b c Da Db Dc lam (Pi.single (g₂ a b c j' k').2 1)
      (Pi.single (finProdFinEquiv (j, k)) 1) (g₂ a b c j' k').1 =
        if j = j' ∧ k = k' then 1 else 0 := by
  have ha0 : 0 < a := by omega
  unfold g₂
  by_cases h1 : (j' : ℕ) < b ∧ (k' : ℕ) < c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    simp only [matrixWeightedOneLayerBoundary, LinearMap.mk₂_apply, Equiv.symm_apply_apply]
    simp only [h1.2, Fin.val_last, lt_irrefl, ↓reduceDIte, Pi.single_apply,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    simp [ite_and, sum_cs_ite, last_ne_of_lt h1.1, eq_comm (a := k')]
    rcases eq_or_ne j j' with rfl | e
    · simp [h1.1]
    · simp [e]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : (j' : ℕ) < b
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      have hk' : k' = Fin.last c := eq_last_of_not_lt (fun h => h1 ⟨h2, h⟩)
      subst hk'
      simp only [matrixWeightedOneLayerBoundary, LinearMap.mk₂_apply, Equiv.symm_apply_apply]
      simp only [ha0, Fin.val_zero, Fin.val_last, lt_irrefl, ↓reduceDIte, ↓reduceIte,
        Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      simp [ite_and, sum_cs_ite, last_ne_of_lt h2, eq_comm (a := Fin.last c)]
      rcases eq_or_ne j j' with rfl | e
      · simp [h2]
      · simp [e]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      have hj' : j' = Fin.last b := eq_last_of_not_lt h2
      subst hj'
      have hk' : (k' : ℕ) < c := lt_of_ne_last (fun h => hy' ⟨by simp, by simp [h]⟩)
      simp only [matrixWeightedOneLayerBoundary, LinearMap.mk₂_apply, Equiv.symm_apply_apply]
      simp only [ha0, hk', Fin.val_zero, ↓reduceDIte, ↓reduceIte,
        Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      simp [ite_and, eq_comm (a := Fin.last b), eq_comm (a := k')]

theorem key₃ (hb : 1 ≤ b) (i i' : Fin (a + 1)) (k k' : Fin (c + 1))
    (hz : ¬((i : ℕ) = a ∧ (k : ℕ) = c)) (hz' : ¬((i' : ℕ) = a ∧ (k' : ℕ) = c)) :
    matrixWeightedOneLayerBoundary R a b c Da Db Dc lam (Pi.single (g₃ a b c i' k').1 1)
      (Pi.single (g₃ a b c i' k').2 1) (finProdFinEquiv (i, k)) =
        if i = i' ∧ k = k' then 1 else 0 := by
  have hb0 : 0 < b := by omega
  have hi1 := i.isLt
  have hk1 := k.isLt
  have hne : ∀ {n : ℕ}, 0 < n → (0 : Fin (n + 1)) ≠ Fin.last n := fun h e => by
    have := congrArg Fin.val e
    simp only [Fin.val_zero, Fin.val_last] at this
    omega
  unfold g₃
  by_cases h1 : (i' : ℕ) < a ∧ (k' : ℕ) < c
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h1)]
    simp only [matrixWeightedOneLayerBoundary, LinearMap.mk₂_apply, Equiv.symm_apply_apply]
    by_cases hi : (i : ℕ) < a <;> by_cases hk : (k : ℕ) < c
    all_goals simp only [hi, hk, ↓reduceDIte, ↓reduceIte, Pi.single_apply,
      EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
    all_goals simp [ite_and, sum_cs_ite, last_ne_of_lt h1.1, last_ne_of_lt h1.2]
    all_goals (try simp only [Fin.ext_iff] at *)
    all_goals first
      | (exfalso; omega)
      | omega
      | (split_ifs <;> rfl)
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h1)]
    by_cases h2 : (i' : ℕ) < a
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)]
      have hk' : k' = Fin.last c := eq_last_of_not_lt (fun h => h1 ⟨h2, h⟩)
      subst hk'
      simp only [matrixWeightedOneLayerBoundary, LinearMap.mk₂_apply, Equiv.symm_apply_apply]
      by_cases hi : (i : ℕ) < a <;> by_cases hk : (k : ℕ) < c
      all_goals simp only [hi, hk, ↓reduceDIte, ↓reduceIte,
        Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      all_goals simp [ite_and, sum_cs_ite, (hne hb0).symm]
      all_goals (try simp only [Fin.ext_iff, Fin.val_last, Fin.val_zero] at *)
      all_goals first
        | (exfalso; omega)
        | omega
        | (split_ifs <;> first | rfl | (exfalso; omega))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)]
      have hi' : i' = Fin.last a := eq_last_of_not_lt h2
      subst hi'
      have hk' : (k' : ℕ) < c := lt_of_ne_last (fun h => hz' ⟨by simp, by simp [h]⟩)
      simp only [matrixWeightedOneLayerBoundary, LinearMap.mk₂_apply, Equiv.symm_apply_apply]
      by_cases hi : (i : ℕ) < a <;> by_cases hk : (k : ℕ) < c
      all_goals simp only [hi, hk, ↓reduceDIte, ↓reduceIte,
        Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      all_goals simp [ite_and, sum_cs_ite, (hne hb0).symm, last_ne_of_lt hk']
      all_goals (try simp only [Fin.ext_iff, Fin.val_last] at *)
      all_goals first
        | (exfalso; omega)
        | omega
        | (split_ifs <;> first | rfl | (exfalso; omega))

end Weighted

theorem main (R : Type) [Field R] (a b c : ℕ) (Da : Matrix (Fin a) (Fin a) R) (Db : Matrix (Fin b) (Fin b) R) (Dc : Matrix (Fin c) (Fin c) R) (lam : R) (h_a : 1 ≤ a) (h_b : 1 ≤ b) (h_c : 1 ≤ c) :
    ((max (a * b + a + b) ((max (b * c + b + c) (a * c + a + c))))) ≤ OpenTanuki.bilinearBorderRank (Catalogue.matrixWeightedOneLayerBoundary R a b c Da Db Dc lam) := by
  rw [bilinearBorderRank_eq (Pi.basisFun R _) (Pi.basisFun R _) (Pi.basisFun R _)]
  set T := bilinearTensor (Pi.basisFun R _) (Pi.basisFun R _) (Pi.basisFun R _)
    (matrixWeightedOneLayerBoundary R a b c Da Db Dc lam) with hT
  have hTe : ∀ x y z, T x y z =
      matrixWeightedOneLayerBoundary R a b c Da Db Dc lam (Pi.single x 1) (Pi.single y 1) z := by
    intro x y z
    simp [T, bilinearTensor]
  refine max_le ?_ (max_le ?_ ?_)
  · exact le_of_key T (g₁ a b c) fun i i' j j' hx hx' => by
      rw [hTe]
      exact key₁ Da Db Dc lam h_c i i' j j' hx hx'
  · rw [← borderRank_cycle]
    exact le_of_key T.cycle (g₂ a b c) fun j j' k k' _ hy' => by
      change T _ _ _ = _
      rw [hTe]
      exact key₂ Da Db Dc lam h_a j j' k k' hy'
  · rw [← borderRank_cycle, ← borderRank_cycle]
    exact le_of_key T.cycle.cycle (g₃ a b c) fun i i' k k' hz hz' => by
      change T _ _ _ = _
      rw [hTe]
      exact key₃ Da Db Dc lam h_b i i' k k' hz hz'

end MatrixAlgebras.R000121