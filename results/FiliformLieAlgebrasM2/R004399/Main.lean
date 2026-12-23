import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the bracket of the filiform Lie algebra `𝔪₂(6)` has border rank at
least 6. A Koszul flattening of degree 1 of a projection of the third mode to dimension 3 has a `11 × 11` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace FiliformLieAlgebrasM2.R004399

open OpenTanuki

/-- The coefficient of `e_{k+1}` in the bracket `[e_{i+1}, e_{j+1}]` given by the defining brackets
`[e_1, e_i] = e_{i+1}` for `2 ≤ i ≤ n - 1` and `[e_2, e_j] = e_{j+2}` for `3 ≤ j ≤ n - 2`. -/
def generatorCoeff (n i j k : ℕ) : ℤ :=
  (if i = 0 ∧ 1 ≤ j ∧ j ≤ n - 2 ∧ k = j + 1 then 1 else 0) +
    (if i = 1 ∧ 2 ≤ j ∧ j ≤ n - 3 ∧ k = j + 2 then 1 else 0)

/-- The bracket tensor of `𝔪₂(n)` in the basis `e_1, …, e_n`, extended from the defining brackets by
antisymmetry. -/
def bracketTensor {R : Type*} [CommRing R] (n : ℕ) : Tensor n n n R := fun i j k =>
  ((generatorCoeff n i.val j.val k.val - generatorCoeff n j.val i.val k.val : ℤ) : R)

/-- The bracket tensor over a ring is the cast of the bracket tensor over `ℤ`. -/
theorem bracketTensor_cast {R : Type*} [CommRing R] (n : ℕ) :
    (fun i j k => ((bracketTensor (R := ℤ) n i j k : ℤ) : R)) = bracketTensor n := by
  funext i j k
  simp [bracketTensor]

private def projectionTable : List ℤ := [1,0,-1,0,0,1,0,1,-1,0,1,1,-1,-1,0,-1,0,-1]

private def projection : Matrix (Fin 3) (Fin 6) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 6 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,0,0],[-1,-1,0],[0,0,-1],[0,1,0],[1,1,-1],[0,0,0]],[[1,1,0],[0,0,0],[0,1,0],[1,1,-1],[0,0,0],[0,0,0]],[[0,0,1],[0,-1,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]],[[0,-1,0],[-1,-1,1],[0,0,0],[0,0,0],[0,0,0],[0,0,0]],[[-1,-1,1],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]],[[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0],[0,0,0]]]

private def projected : Tensor 6 6 3 ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapThird projection (bracketTensor (R := ℤ) 6) = projected := by
  have h : ∀ i j o, Tensor.mapThird projection (bracketTensor (R := ℤ) 6) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(2,2),(4,2),(4,3),(2,3),(1,2),(1,3),(1,0),(2,0),(4,1),(4,0),(2,1)]]

private def colTable : List (List (ℕ × ℕ)) := [[(6,0),(6,1),(5,1),(3,1),(5,0),(3,0),(5,2),(3,4),(6,2),(5,4),(6,3)]]

private def rows (i : Fin 11) : Set.powersetCard (Fin 3) 1 × Fin 6 :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 11) : Set.powersetCard (Fin 3) 2 × Fin 6 :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 11) : ℤ := (NaturalFlattening.koszulDegreeThird 1).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,false,false,false,false,true]

private abbrev GoodDir (i : Fin 11) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 11, 0 ≤ i.val → i.val < 11 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 11) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 11) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the bracket of `𝔪₂(6)` has border rank at least 6. -/
theorem borderRank_ge (F : Type) [Field F] :
    6 ≤ borderRank (bracketTensor (R := F) 6) := by
  have h := NaturalFlattening.le_borderRank_of_mapThird_sparse_pivots
    (NaturalFlattening.koszulDegreeThird 1) F (bracketTensor (R := ℤ) 6) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [bracketTensor_cast] at h
  change 11 ≤ (3 - 1).choose 1 * _ at h
  have hc : (3 - 1).choose 1 = 2 := by decide
  rw [hc] at h
  omega

/-- Over the complex numbers, the bracket of `𝔪₂(6)` has border rank at least 6. -/
theorem main : 6 ≤ borderRank (bracketTensor (R := ℂ) 6) :=
  borderRank_ge ℂ

end FiliformLieAlgebrasM2.R004399
