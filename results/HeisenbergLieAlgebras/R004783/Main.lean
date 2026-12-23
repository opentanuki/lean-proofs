import HeisenbergLieAlgebras.R004773.Main

/-! Over the complex numbers, the bracket of the Heisenberg Lie algebra `𝔥_7` has tensor rank 6.
The first flattening has a `6 × 6` minor with successive unit pivots, which bounds the border
rank below over every field, and the 6 products `[x_i, y_i]` and `[y_i, x_i]` give a decomposition. -/

namespace HeisenbergLieAlgebras.R004783

open OpenTanuki

private def rowTable : List ℕ := [0,3,1,4,2,5]

private def colTable : List (ℕ × ℕ) := [(3,6),(0,6),(4,6),(1,6),(5,6),(2,6)]

private def rows (i : Fin 6) : Fin (2 * 3 + 1) := finMod (by decide) (rowTable.getD i.val 0)

private def cols (i : Fin 6) : Fin (2 * 3 + 1) × Fin (2 * 3 + 1) :=
  let x := colTable.getD i.val (0, 0)
  (finMod (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 6) : ℤ := (NaturalFlattening.flatFirst).toFun (HeisenbergLieAlgebras.R004773.bracketTensor (R := ℤ) 3) (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 6) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 6, 0 ≤ i.val → i.val < 6 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 6) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 6) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the bracket of `𝔥_7` has border rank at least 6. -/
theorem borderRank_ge (F : Type) [Field F] :
    6 ≤ borderRank (HeisenbergLieAlgebras.R004773.bracketTensor (R := F) 3) := by
  have h := NaturalFlattening.le_borderRank_of_int_sparse_pivots
    (NaturalFlattening.flatFirst) F (HeisenbergLieAlgebras.R004773.bracketTensor (R := ℤ) 3) rows cols unit good
  rw [HeisenbergLieAlgebras.R004773.bracketTensor_cast] at h
  simpa using h

/-- Over every field, the bracket of `𝔥_7` has tensor rank at most 6. -/
theorem tensorRank_le_3 (F : Type) [Field F] : tensorRank (HeisenbergLieAlgebras.R004773.bracketTensor (R := F) 3) ≤ 6 :=
  HeisenbergLieAlgebras.R004773.tensorRank_le F 3 (by decide)

/-- Over the complex numbers, the bracket of `𝔥_7` has tensor rank 6. -/
theorem main : tensorRank (HeisenbergLieAlgebras.R004773.bracketTensor (R := ℂ) 3) = 6 :=
  le_antisymm (tensorRank_le_3 ℂ) ((borderRank_ge ℂ).trans (borderRank_le_tensorRank _))

end HeisenbergLieAlgebras.R004783
