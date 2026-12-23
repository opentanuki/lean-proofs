import HeisenbergLieAlgebras.R004773.Main

/-! Over the complex numbers, the bracket of the Heisenberg Lie algebra `𝔥_5` has tensor rank 4.
The first flattening has a `4 × 4` minor with successive unit pivots, which bounds the border
rank below over every field, and the 4 products `[x_i, y_i]` and `[y_i, x_i]` give a decomposition. -/

namespace HeisenbergLieAlgebras.R004778

open OpenTanuki

private def rowTable : List ℕ := [0,2,1,3]

private def colTable : List (ℕ × ℕ) := [(2,4),(0,4),(3,4),(1,4)]

private def rows (i : Fin 4) : Fin (2 * 2 + 1) := finMod (by decide) (rowTable.getD i.val 0)

private def cols (i : Fin 4) : Fin (2 * 2 + 1) × Fin (2 * 2 + 1) :=
  let x := colTable.getD i.val (0, 0)
  (finMod (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 4) : ℤ := (NaturalFlattening.flatFirst).toFun (HeisenbergLieAlgebras.R004773.bracketTensor (R := ℤ) 2) (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true]

private abbrev GoodDir (i : Fin 4) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 4, 0 ≤ i.val → i.val < 4 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 4) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 4) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the bracket of `𝔥_5` has border rank at least 4. -/
theorem borderRank_ge (F : Type) [Field F] :
    4 ≤ borderRank (HeisenbergLieAlgebras.R004773.bracketTensor (R := F) 2) := by
  have h := NaturalFlattening.le_borderRank_of_int_sparse_pivots
    (NaturalFlattening.flatFirst) F (HeisenbergLieAlgebras.R004773.bracketTensor (R := ℤ) 2) rows cols unit good
  rw [HeisenbergLieAlgebras.R004773.bracketTensor_cast] at h
  simpa using h

/-- Over every field, the bracket of `𝔥_5` has tensor rank at most 4. -/
theorem tensorRank_le_2 (F : Type) [Field F] : tensorRank (HeisenbergLieAlgebras.R004773.bracketTensor (R := F) 2) ≤ 4 :=
  HeisenbergLieAlgebras.R004773.tensorRank_le F 2 (by decide)

/-- Over the complex numbers, the bracket of `𝔥_5` has tensor rank 4. -/
theorem main : tensorRank (HeisenbergLieAlgebras.R004773.bracketTensor (R := ℂ) 2) = 4 :=
  le_antisymm (tensorRank_le_2 ℂ) ((borderRank_ge ℂ).trans (borderRank_le_tensorRank _))

end HeisenbergLieAlgebras.R004778
