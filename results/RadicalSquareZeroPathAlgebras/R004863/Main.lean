import RadicalSquareZeroPathAlgebras.R004851.Main

/-! Over the complex numbers, multiplication in `F Q / J²` for the fork-oriented `A_3` quiver has
border rank at least 6, for both arrows leaving the middle vertex and for both arrows entering it.
A Koszul flattening of degree 1 of a projection of the first mode to dimension 3 has a `11 × 11` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace RadicalSquareZeroPathAlgebras.R004863

open OpenTanuki

namespace Out

def projectionTable : List ℤ := [0,0,1,0,-1,-1,-1,-1,0,0,-1,0,-1,-1,0]

def projection : Matrix (Fin 3) (Fin (3 + 2)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 5 + a.val) 0

def projectedTable : List (List (List ℤ)) := [[[0,0,0,0,0],[0,0,0,0,0],[0,0,1,0,-1],[0,0,0,0,0],[0,0,0,0,0]],[[-1,0,0,0,0],[0,-1,0,0,0],[0,0,-1,0,0],[0,0,0,-1,0],[0,0,0,0,-1]],[[-1,0,0,-1,0],[0,0,0,0,0],[0,0,-1,0,0],[0,0,0,0,0],[0,0,0,0,0]]]

def projected : Tensor 3 (3 + 2) (3 + 2) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

theorem projected_eq : Tensor.mapFirst projection (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := ℤ) 3 2 ![1, 1] ![0, 2]) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := ℤ) 3 2 ![1, 1] ![0, 2]) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

def rowTable : List (List (ℕ × ℕ)) := [[(4,0),(2,0),(1,1),(4,1),(1,3),(1,4),(4,4),(1,0),(4,2),(1,2),(2,2)]]

def colTable : List (List (ℕ × ℕ)) := [[(6,0),(6,3),(3,1),(6,1),(3,3),(3,4),(6,4),(3,0),(5,4),(5,2),(3,2)]]

def rows (i : Fin 11) : Set.powersetCard (Fin 3) 1 × Fin (3 + 2) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

def cols (i : Fin 11) : Set.powersetCard (Fin 3) 2 × Fin (3 + 2) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

noncomputable abbrev entry (i j : Fin 11) : ℤ := (NaturalFlattening.koszulDegreeFirst 1).toFun projected (rows i) (cols j)

theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

def dirTable : List Bool := [true,true,true,true,true,true,true,true,false,false,true]

abbrev GoodDir (i : Fin 11) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

theorem good0 : ∀ i : Fin 11, 0 ≤ i.val → i.val < 11 → GoodDir i := by
  decide +kernel

theorem goodDir (i : Fin 11) : GoodDir i :=
  good0 i (by omega) (by omega)

theorem good (i : Fin 11) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, multiplication in `F Q / J²` for the `A_3` quiver with both arrows leaving the middle vertex has border rank at least 6. -/
theorem borderRank_ge (F : Type) [Field F] :
    6 ≤ borderRank (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := F) 3 2 ![1, 1] ![0, 2]) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 1) F (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := ℤ) 3 2 ![1, 1] ![0, 2]) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [RadicalSquareZeroPathAlgebras.R004851.pathTensor_cast] at h
  change 11 ≤ (3 - 1).choose 1 * _ at h
  have hc : (3 - 1).choose 1 = 2 := by decide
  rw [hc] at h
  omega

end Out

namespace In

def projectionTable : List ℤ := [0,0,1,0,-1,-1,-1,-1,0,0,-1,0,-1,-1,0]

def projection : Matrix (Fin 3) (Fin (3 + 2)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 5 + a.val) 0

def projectedTable : List (List (List ℤ)) := [[[0,0,0,0,0],[0,0,0,0,-1],[0,0,1,0,0],[0,0,0,0,0],[0,0,0,0,1]],[[-1,0,0,0,0],[0,-1,0,0,0],[0,0,-1,0,0],[0,0,0,-1,0],[0,0,0,0,-1]],[[-1,0,0,0,0],[0,0,0,-1,0],[0,0,-1,0,0],[0,0,0,-1,0],[0,0,0,0,-1]]]

def projected : Tensor 3 (3 + 2) (3 + 2) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

theorem projected_eq : Tensor.mapFirst projection (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := ℤ) 3 2 ![0, 2] ![1, 1]) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := ℤ) 3 2 ![0, 2] ![1, 1]) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

def rowTable : List (List (ℕ × ℕ)) := [[(4,0),(4,3),(2,1),(2,4),(4,4),(4,1),(1,0),(1,3),(1,1),(2,2),(4,2)]]

def colTable : List (List (ℕ × ℕ)) := [[(6,0),(6,3),(3,4),(6,4),(5,4),(6,1),(3,0),(3,3),(5,3),(6,2),(5,2)]]

def rows (i : Fin 11) : Set.powersetCard (Fin 3) 1 × Fin (3 + 2) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

def cols (i : Fin 11) : Set.powersetCard (Fin 3) 2 × Fin (3 + 2) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

noncomputable abbrev entry (i j : Fin 11) : ℤ := (NaturalFlattening.koszulDegreeFirst 1).toFun projected (rows i) (cols j)

theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

def dirTable : List Bool := [true,true,true,true,true,true,true,false,true,true,true]

abbrev GoodDir (i : Fin 11) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

theorem good0 : ∀ i : Fin 11, 0 ≤ i.val → i.val < 11 → GoodDir i := by
  decide +kernel

theorem goodDir (i : Fin 11) : GoodDir i :=
  good0 i (by omega) (by omega)

theorem good (i : Fin 11) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, multiplication in `F Q / J²` for the `A_3` quiver with both arrows entering the middle vertex has border rank at least 6. -/
theorem borderRank_ge (F : Type) [Field F] :
    6 ≤ borderRank (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := F) 3 2 ![0, 2] ![1, 1]) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 1) F (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := ℤ) 3 2 ![0, 2] ![1, 1]) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [RadicalSquareZeroPathAlgebras.R004851.pathTensor_cast] at h
  change 11 ≤ (3 - 1).choose 1 * _ at h
  have hc : (3 - 1).choose 1 = 2 := by decide
  rw [hc] at h
  omega

end In

/-- Over the complex numbers, multiplication in `F Q / J²` for the `A_3` quiver with both arrows
leaving the middle vertex has border rank at least 6. -/
theorem main : 6 ≤ borderRank (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := ℂ) 3 2 ![1, 1] ![0, 2]) :=
  Out.borderRank_ge ℂ

/-- Over the complex numbers, multiplication in `F Q / J²` for the `A_3` quiver with both arrows
entering the middle vertex has border rank at least 6. -/
theorem main_inward : 6 ≤ borderRank (RadicalSquareZeroPathAlgebras.R004851.pathTensor (R := ℂ) 3 2 ![0, 2] ![1, 1]) :=
  In.borderRank_ge ℂ

end RadicalSquareZeroPathAlgebras.R004863
