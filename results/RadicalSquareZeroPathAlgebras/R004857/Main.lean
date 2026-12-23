import RadicalSquareZeroPathAlgebras.R004851.Main

/-! Over the complex numbers, multiplication in `F Q / J²` for the directed 2-cycle, with one arrow from each vertex to the other, has border rank at least 5. A Koszul flattening of degree 1 of a projection of the third mode to dimension 3 has a `9 × 9` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace RadicalSquareZeroPathAlgebras.R004857

open OpenTanuki

private def projectionTable : List ℤ := [-1,0,-1,0,0,-1,-1,0,1,0,0,-1]

private def projection : Matrix (Fin 3) (Fin (2 + 2)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 4 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[-1,0,1],[0,0,0],[-1,-1,0],[0,0,0]],[[0,0,0],[0,-1,0],[0,0,0],[0,0,-1]],[[0,0,0],[-1,-1,0],[0,0,0],[0,0,0]],[[0,0,-1],[0,0,0],[0,0,0],[0,0,0]]]

private def projected : Tensor (2 + 2) (2 + 2) 3 ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapThird projection (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := ℤ) 2 2 ![0, 1] ![1, 0]) = projected := by
  have h : ∀ i j o, Tensor.mapThird projection (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := ℤ) 2 2 ![0, 1] ![1, 0]) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(4,1),(2,1),(2,2),(1,1),(4,2),(1,3),(1,0),(2,3),(2,0)]]

private def colTable : List (List (ℕ × ℕ)) := [[(6,1),(6,3),(3,1),(5,3),(5,1),(5,0),(3,2),(6,0),(3,0)]]

private def rows (i : Fin 9) : Set.powersetCard (Fin 3) 1 × Fin (2 + 2) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 9) : Set.powersetCard (Fin 3) 2 × Fin (2 + 2) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 9) : ℤ := (NaturalFlattening.koszulDegreeThird 1).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 9) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 9, 0 ≤ i.val → i.val < 9 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 9) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 9) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, multiplication in `F Q / J²` for the directed 2-cycle, with one arrow from each vertex to the other has border rank at least 5. -/
theorem borderRank_ge (F : Type) [Field F] :
    5 ≤ borderRank (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := F) 2 2 ![0, 1] ![1, 0]) := by
  have h := NaturalFlattening.le_borderRank_of_mapThird_sparse_pivots
    (NaturalFlattening.koszulDegreeThird 1) F (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := ℤ) 2 2 ![0, 1] ![1, 0]) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [RadicalSquareZeroPathAlgebras.R004851.pathTensor_cast] at h
  change 9 ≤ (3 - 1).choose 1 * _ at h
  have hc : (3 - 1).choose 1 = 2 := by decide
  rw [hc] at h
  omega

/-- Over the complex numbers, multiplication in `F Q / J²` for the directed 2-cycle, with one arrow from each vertex to the other, has border rank at least
5. -/
theorem main : 5 ≤ borderRank (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := ℂ) 2 2 ![0, 1] ![1, 0]) :=
  borderRank_ge ℂ

end RadicalSquareZeroPathAlgebras.R004857
