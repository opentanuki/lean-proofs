import OpenTanuki.Border.Flattening
import OpenTanuki.Border.Transform
import OpenTanuki.Standard.MatrixMultiplication

/-! Border rank bounds from an identity submatrix of an ordinary flattening. Suppose each index
of one mode selects a pair of indices of the other two modes, such that the selected pair meets
the slice of its own index with coefficient one and every other slice of that mode with
coefficient zero. Then the flattening of that mode has an identity submatrix, and the border
rank is at least the dimension of that mode. For the matrix multiplication tensor `⟨m, n, p⟩`
with positive sides this gives border rank at least `m n`, `n p`, and `m p`. -/

namespace OpenTanuki

variable {F : Type*} [Field F] {m n k : ℕ}

/-- A selection of second- and third-mode indices that picks out each first-mode slice with
coefficient one gives border rank at least the first dimension. -/
theorem le_borderRank_of_selection_first (T : Tensor m n k F) (g : Fin m → Fin n × Fin k)
    (h : ∀ i i', T i (g i').1 (g i').2 = if i = i' then 1 else 0) : m ≤ borderRank T := by
  have hb := NaturalFlattening.flatFirst.le_borderRank_of_mul_eq_one T (q := m) id g 1 (by
    rw [Matrix.mul_one]
    funext i i'
    simp only [NaturalFlattening.flatFirst, Tensor.flatFirst, Matrix.submatrix_apply, id, h,
      Matrix.one_apply])
  simpa using hb

/-- A selection of third- and first-mode indices that picks out each second-mode slice with
coefficient one gives border rank at least the second dimension. -/
theorem le_borderRank_of_selection_second (T : Tensor m n k F) (g : Fin n → Fin k × Fin m)
    (h : ∀ j j', T (g j').2 j (g j').1 = if j = j' then 1 else 0) : n ≤ borderRank T := by
  rw [← borderRank_cycle]
  exact le_borderRank_of_selection_first T.cycle g h

/-- A selection of first- and second-mode indices that picks out each third-mode slice with
coefficient one gives border rank at least the third dimension. -/
theorem le_borderRank_of_selection_third (T : Tensor m n k F) (g : Fin k → Fin m × Fin n)
    (h : ∀ o o', T (g o').1 (g o').2 o = if o = o' then 1 else 0) : k ≤ borderRank T := by
  rw [← borderRank_cycle, ← borderRank_cycle]
  exact le_borderRank_of_selection_first T.cycle.cycle g h

namespace Tensor

/-- The border rank of `⟨m, n, p⟩` is at least `m n` when `p` is positive. -/
theorem le_borderRank_matMul_first {m n p : ℕ} (hp : 0 < p) :
    m * n ≤ borderRank (matMul (R := F) m n p) := by
  let c : Fin p := ⟨0, hp⟩
  apply le_borderRank_of_selection_first _ fun x =>
    (finProdFinEquiv ((finProdFinEquiv.symm x).2, c), finProdFinEquiv ((finProdFinEquiv.symm x).1, c))
  intro x x'
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨a', b'⟩, rfl⟩ := finProdFinEquiv.surjective x'
  simp only [Equiv.symm_apply_apply, matMul_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
    and_true]

/-- The border rank of `⟨m, n, p⟩` is at least `n p` when `m` is positive. -/
theorem le_borderRank_matMul_second {m n p : ℕ} (hm : 0 < m) :
    n * p ≤ borderRank (matMul (R := F) m n p) := by
  let a : Fin m := ⟨0, hm⟩
  apply le_borderRank_of_selection_second _ fun y =>
    (finProdFinEquiv (a, (finProdFinEquiv.symm y).2), finProdFinEquiv (a, (finProdFinEquiv.symm y).1))
  intro y y'
  obtain ⟨⟨b, c⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨b', c'⟩, rfl⟩ := finProdFinEquiv.surjective y'
  simp only [Equiv.symm_apply_apply, matMul_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
    true_and]
  by_cases hb : b = b' <;> by_cases hc : c = c' <;> simp [hb, hc, eq_comm]

/-- The border rank of `⟨m, n, p⟩` is at least `m p` when `n` is positive. -/
theorem le_borderRank_matMul_third {m n p : ℕ} (hn : 0 < n) :
    m * p ≤ borderRank (matMul (R := F) m n p) := by
  let b : Fin n := ⟨0, hn⟩
  apply le_borderRank_of_selection_third _ fun z =>
    (finProdFinEquiv ((finProdFinEquiv.symm z).1, b), finProdFinEquiv (b, (finProdFinEquiv.symm z).2))
  intro z z'
  obtain ⟨⟨a, c⟩, rfl⟩ := finProdFinEquiv.surjective z
  obtain ⟨⟨a', c'⟩, rfl⟩ := finProdFinEquiv.surjective z'
  simp only [Equiv.symm_apply_apply, matMul_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq,
    true_and]
  by_cases ha : a = a' <;> by_cases hc : c = c' <;> simp [ha, hc, eq_comm]

/-- The border rank of `⟨m, n, p⟩` with positive sides is at least the largest of `m n`, `n p`,
and `m p`. -/
theorem max_le_borderRank_matMul {m n p : ℕ} (hm : 0 < m) (hn : 0 < n) (hp : 0 < p) :
    max (m * n) (max (n * p) (m * p)) ≤ borderRank (matMul (R := F) m n p) :=
  max_le (le_borderRank_matMul_first hp)
    (max_le (le_borderRank_matMul_second hm) (le_borderRank_matMul_third hn))

end Tensor

end OpenTanuki
