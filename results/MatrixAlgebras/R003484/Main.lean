import OpenTanuki.Catalogue.StructuredMatrixProducts
import OpenTanuki.Standard.MatrixMultiplication
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the multiplication of two `3 × 3` matrices has border rank
at least 15. A Koszul flattening of degree 2 of a projection of the second mode to dimension 5
has an `85 × 85` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace MatrixAlgebras.R003484

open OpenTanuki

/-- The matrix multiplication tensor over a field is the cast of the one over `ℤ`. -/
private theorem matMul_cast (F : Type) [Field F] :
    (fun i j o => ((Tensor.matMul (R := ℤ) 3 3 3 i j o : ℤ) : F)) = Tensor.matMul 3 3 3 := by
  funext i j o
  simp only [Tensor.matMul]
  split_ifs <;> simp

private def projectionTable : List ℤ := [-1,0,0,0,0,0,0,0,-1,-1,1,0,0,0,-1,1,0,-1,0,0,0,1,1,0,1,1,-1,1,-1,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,1]

private def projection : Matrix (Fin 5) (Fin (3 * 3)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 9 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[-1,0,0,0,0,0,0,0,0],[-1,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[1,-1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0],[1,1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]],[[0,0,-1,0,0,0,0,0,0],[1,0,-1,0,0,0,0,0,0],[1,1,-1,0,0,0,0,0,0],[-1,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0]],[[0,0,0,-1,0,0,0,0,0],[0,0,0,-1,1,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,1,-1,0,0,0,0],[0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,-1,0,0,0],[0,0,0,1,1,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,-1,0,0,0],[0,0,0,1,0,-1,0,0,0],[0,0,0,1,1,-1,0,0,0],[0,0,0,-1,0,0,0,0,0],[0,0,0,0,0,1,0,0,0]],[[0,0,0,0,0,0,-1,0,0],[0,0,0,0,0,0,-1,1,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,-1,0],[0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1],[0,0,0,0,0,0,1,1,0],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,-1],[0,0,0,0,0,0,1,0,-1],[0,0,0,0,0,0,1,1,-1],[0,0,0,0,0,0,-1,0,0],[0,0,0,0,0,0,0,0,1]]]

private def projected : Tensor (3 * 3) 5 (3 * 3) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapSecond projection (Tensor.matMul (R := ℤ) 3 3 3) = projected := by
  have h : ∀ i j o, Tensor.mapSecond projection (Tensor.matMul (R := ℤ) 3 3 3) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(12,1),(6,1),(10,1),(6,0),(10,0),(12,0),(5,1),(9,1),(5,0),(9,0),(3,0),(3,1),(5,2),(9,2),(12,2),(6,2)],[(20,2),(10,2),(24,2),(18,1),(18,0),(24,1),(24,0),(18,2),(17,0),(17,1),(17,2),(12,4),(6,4),(10,4),(6,3),(10,3)],[(12,3),(5,4),(9,4),(5,3),(9,3),(3,3),(3,4),(5,5),(9,5),(12,5),(6,5),(20,5),(10,5),(24,5),(18,4),(18,3)],[(24,4),(24,3),(18,5),(17,3),(17,4),(17,5),(12,7),(6,7),(10,7),(6,6),(10,6),(12,6),(5,7),(9,7),(5,6),(9,6)],[(3,6),(3,7),(5,8),(9,8),(12,8),(6,8),(20,8),(10,8),(24,8),(18,7),(18,6),(24,7),(24,6),(18,8),(17,6),(17,7)],[(17,8),(20,0),(20,1),(20,3),(20,4)]]

private def colTable : List (List (ℕ × ℕ)) := [[(14,0),(14,1),(14,2),(7,0),(11,0),(13,0),(13,1),(13,2),(7,2),(11,2),(7,1),(11,1),(21,2),(25,2),(28,2),(22,2)],[(22,1),(26,2),(26,1),(26,0),(19,0),(28,1),(25,0),(19,2),(21,1),(25,1),(19,1),(14,3),(14,4),(14,5),(7,3),(11,3)],[(13,3),(13,4),(13,5),(7,5),(11,5),(7,4),(11,4),(21,5),(25,5),(28,5),(22,5),(22,4),(26,5),(26,4),(26,3),(19,3)],[(28,4),(25,3),(19,5),(21,4),(25,4),(19,4),(14,6),(14,7),(14,8),(7,6),(11,6),(13,6),(13,7),(13,8),(7,8),(11,8)],[(7,7),(11,7),(21,8),(25,8),(28,8),(22,8),(22,7),(26,8),(26,7),(26,6),(19,6),(28,7),(25,6),(19,8),(21,7),(25,7)],[(19,7),(21,0),(22,0),(21,3),(22,3)]]

private def rows (i : Fin 85) : Set.powersetCard (Fin 5) 2 × Fin (3 * 3) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 85) : Set.powersetCard (Fin 5) 3 × Fin (3 * 3) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 85) : ℤ := (NaturalFlattening.koszulDegreeSecond 2).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,true]

private abbrev GoodDir (i : Fin 85) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 85, 0 ≤ i.val → i.val < 17 → GoodDir i := by
  decide +kernel

private theorem good1 : ∀ i : Fin 85, 17 ≤ i.val → i.val < 34 → GoodDir i := by
  decide +kernel

private theorem good2 : ∀ i : Fin 85, 34 ≤ i.val → i.val < 51 → GoodDir i := by
  decide +kernel

private theorem good3 : ∀ i : Fin 85, 51 ≤ i.val → i.val < 68 → GoodDir i := by
  decide +kernel

private theorem good4 : ∀ i : Fin 85, 68 ≤ i.val → i.val < 85 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 85) : GoodDir i :=
  if h : i.val < 17 then good0 i (by omega) h else if h : i.val < 34 then good1 i (by omega) h else if h : i.val < 51 then good2 i (by omega) h else if h : i.val < 68 then good3 i (by omega) h else good4 i (by omega) (by omega)

private theorem good (i : Fin 85) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the multiplication of two `3 × 3` matrices has border rank at least 15. -/
theorem borderRank_ge (F : Type) [Field F] :
    15 ≤ borderRank (Tensor.matMul (R := F) 3 3 3) := by
  have h := NaturalFlattening.le_borderRank_of_mapSecond_sparse_pivots
    (NaturalFlattening.koszulDegreeSecond 2) F (Tensor.matMul (R := ℤ) 3 3 3) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [matMul_cast] at h
  change 85 ≤ (5 - 1).choose 2 * _ at h
  have hc : (5 - 1).choose 2 = 6 := by decide
  rw [hc] at h
  omega

/-- Over the field with two elements, the multiplication of two `3 × 3` matrices has border rank
at least 15. -/
theorem main : 15 ≤ borderRank (Tensor.matMul (R := ZMod 2) 3 3 3) :=
  borderRank_ge (ZMod 2)

end MatrixAlgebras.R003484
