import RadicalSquareZeroPathAlgebras.R004851.Main

/-! Over the complex numbers, multiplication in `F Q / J²` for the `D_4` quiver with arrows outward from the central vertex, numbered first, has border rank at least 9. A Koszul flattening of degree 1 of a projection of the first mode to dimension 3 has a `17 × 17` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace RadicalSquareZeroPathAlgebras.R004869

open OpenTanuki

private def projectionTable : List ℤ := [-1,-1,1,-1,0,-1,-1,1,0,0,1,-1,0,0,1,0,0,0,0,-1,0]

private def projection : Matrix (Fin 3) (Fin (4 + 3)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 7 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[-1,0,0,0,0,0,0],[0,-1,0,0,0,0,0],[0,0,1,0,0,-1,0],[0,0,0,-1,0,0,-1],[0,0,0,0,-1,0,0],[0,0,0,0,0,-1,0],[0,0,0,0,0,0,-1]],[[1,0,0,0,0,0,0],[0,0,0,0,-1,0,0],[0,0,0,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]],[[1,0,0,0,0,0,0],[0,0,0,0,0,0,0],[0,0,0,0,0,-1,0],[0,0,0,0,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1]]]

private def projected : Tensor 3 (4 + 3) (4 + 3) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapFirst projection (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := ℤ) 4 3 ![0, 0, 0] ![1, 2, 3]) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := ℤ) 4 3 ![0, 0, 0] ![1, 2, 3]) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(2,1),(1,3),(2,3),(2,6),(4,6),(1,1),(2,4),(4,4),(4,1),(1,2),(4,5),(2,5),(2,2),(4,2),(4,3),(2,0)],[(4,0)]]

private def colTable : List (List (ℕ × ℕ)) := [[(3,1),(3,3),(3,6),(6,6),(5,6),(3,4),(6,4),(5,4),(5,1),(5,5),(6,5),(3,5),(3,2),(5,2),(5,3),(6,0)],[(5,0)]]

private def rows (i : Fin 17) : Set.powersetCard (Fin 3) 1 × Fin (4 + 3) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 17) : Set.powersetCard (Fin 3) 2 × Fin (4 + 3) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 17) : ℤ := (NaturalFlattening.koszulDegreeFirst 1).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 17) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 17, 0 ≤ i.val → i.val < 17 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 17) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 17) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, multiplication in `F Q / J²` for the `D_4` quiver with arrows outward from the central vertex, numbered first has border rank at least 9. -/
theorem borderRank_ge (F : Type) [Field F] :
    9 ≤ borderRank (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := F) 4 3 ![0, 0, 0] ![1, 2, 3]) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 1) F (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := ℤ) 4 3 ![0, 0, 0] ![1, 2, 3]) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [RadicalSquareZeroPathAlgebras.R004851.pathTensor_cast] at h
  change 17 ≤ (3 - 1).choose 1 * _ at h
  have hc : (3 - 1).choose 1 = 2 := by decide
  rw [hc] at h
  omega

/-- Over the complex numbers, multiplication in `F Q / J²` for the `D_4` quiver with arrows outward from the central vertex, numbered first, has border rank at least
9. -/
theorem main : 9 ≤ borderRank (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := ℂ) 4 3 ![0, 0, 0] ![1, 2, 3]) :=
  borderRank_ge ℂ

end RadicalSquareZeroPathAlgebras.R004869
