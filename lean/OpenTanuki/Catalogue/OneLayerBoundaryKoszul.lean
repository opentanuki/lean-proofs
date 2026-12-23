import OpenTanuki.Catalogue.SelectionFlattening

/-! The one-layer boundary of matrix multiplication. Its tensor keeps the terms
`x_{ij} y_{jk} z_{ik}` of `⟨a + 1, b + 1, c + 1⟩` in which at least one of `i`, `j`, and `k` is
the last index, and it multiplies the term in which all three are the last index by a constant
`λ`. For positive `a` and every `λ`, its second flattening has an identity submatrix of size
`(b + 1)(c + 1)`, so its border rank is at least `(b + 1)(c + 1)` over every field. -/

namespace OpenTanuki

variable {R : Type*} [CommRing R]

namespace Tensor

/-- The one-layer boundary of `⟨a + 1, b + 1, c + 1⟩` with corner coefficient `l`. -/
def oneLayerBoundaryKoszul (a b c : ℕ) (l : R) : Tensor ((a + 1) * (b + 1)) ((b + 1) * (c + 1))
    ((a + 1) * (c + 1)) R := fun x y z =>
  if (finProdFinEquiv.symm x).1 = (finProdFinEquiv.symm z).1 ∧
      (finProdFinEquiv.symm x).2 = (finProdFinEquiv.symm y).1 ∧
      (finProdFinEquiv.symm y).2 = (finProdFinEquiv.symm z).2 then
    if (finProdFinEquiv.symm x).1 = Fin.last a ∧ (finProdFinEquiv.symm x).2 = Fin.last b ∧
        (finProdFinEquiv.symm y).2 = Fin.last c then l
    else if (finProdFinEquiv.symm x).1 = Fin.last a ∨ (finProdFinEquiv.symm x).2 = Fin.last b ∨
        (finProdFinEquiv.symm y).2 = Fin.last c then 1
    else 0
  else 0

@[simp] theorem oneLayerBoundaryKoszul_apply (a b c : ℕ) (l : R) (i i' : Fin (a + 1)) (j j' : Fin (b + 1))
    (k k' : Fin (c + 1)) :
    oneLayerBoundaryKoszul a b c l (finProdFinEquiv (i, j)) (finProdFinEquiv (j', k))
      (finProdFinEquiv (i', k')) =
      if i = i' ∧ j = j' ∧ k = k' then
        (if i = Fin.last a ∧ j = Fin.last b ∧ k = Fin.last c then l
        else if i = Fin.last a ∨ j = Fin.last b ∨ k = Fin.last c then 1 else 0)
      else 0 := by
  simp only [oneLayerBoundaryKoszul, Equiv.symm_apply_apply]

/-- For positive `a`, the one-layer boundary of `⟨a + 1, b + 1, c + 1⟩` has border rank at least
`(b + 1)(c + 1)` over every field, whatever its corner coefficient. -/
theorem le_borderRank_oneLayerBoundary {F : Type*} [Field F] {a : ℕ} (b c : ℕ) (ha : 0 < a)
    (l : F) : (b + 1) * (c + 1) ≤ borderRank (oneLayerBoundaryKoszul a b c l) := by
  let row (jk : Fin (b + 1) × Fin (c + 1)) : Fin (a + 1) :=
    if jk.1 = Fin.last b ∨ jk.2 = Fin.last c then 0 else Fin.last a
  apply le_borderRank_of_selection_second _ fun y =>
    (finProdFinEquiv (row (finProdFinEquiv.symm y), (finProdFinEquiv.symm y).2),
      finProdFinEquiv (row (finProdFinEquiv.symm y), (finProdFinEquiv.symm y).1))
  intro y y'
  obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨j', k'⟩, rfl⟩ := finProdFinEquiv.surjective y'
  have h0 : (0 : Fin (a + 1)) ≠ Fin.last a := by
    rw [ne_eq, Fin.ext_iff, Fin.val_zero, Fin.val_last]
    omega
  simp only [Equiv.symm_apply_apply, oneLayerBoundaryKoszul_apply, EmbeddingLike.apply_eq_iff_eq,
    Prod.mk.injEq, true_and]
  by_cases hj : j' = j <;> by_cases hk : k = k'
  · subst hj hk
    by_cases hl : j' = Fin.last b ∨ k = Fin.last c
    · simp [row, hl, h0]
    · simp only [not_or] at hl
      simp [row, hl]
  · simp [hj, hk]
  · simp [hj, Ne.symm hj]
  · simp [hj, Ne.symm hj]

end Tensor

end OpenTanuki
