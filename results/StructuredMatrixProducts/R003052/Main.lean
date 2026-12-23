import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over the field with two elements, the product of a zero-diagonal skew-symmetric `4 × 4` matrix and a dense `4 × 4` matrix has tensor rank at least 24. A Koszul flattening of degree 2 of a projection of the first mode to dimension 5 has a `139 × 139` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R003052

open OpenTanuki

private def projectionTable : List ℤ := [1,-1,-1,0,0,0,0,1,-1,0,1,-1,0,0,0,0,0,1,1,0,0,1,0,0,0,1,0,0,0,1]

private def projection : Matrix (Fin 5) (Fin (MatrixShape.dim .skew 4 4)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 6 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,0,0,0,-1,0,0,0,1,0,0,0,1,0,0,0],[0,0,0,0,0,-1,0,0,0,1,0,0,0,1,0,0],[0,0,0,0,0,0,-1,0,0,0,1,0,0,0,1,0],[0,0,0,0,0,0,0,-1,0,0,0,1,0,0,0,1],[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,-1,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,0,0,-1,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,1,0],[0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],[1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1],[-1,0,0,0,1,0,0,0,-1,0,0,0,0,0,0,0],[0,-1,0,0,0,1,0,0,0,-1,0,0,0,0,0,0],[0,0,-1,0,0,0,1,0,0,0,-1,0,0,0,0,0],[0,0,0,-1,0,0,0,1,0,0,0,-1,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0]],[[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,-1,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,-1,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,-1,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,-1],[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0]]]

private def projected : Tensor 5 (MatrixShape.dim .dense 4 4) (4 * 4) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapFirst projection (structuredProduct (R := ℤ) .skew .dense 4 4 4) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (structuredProduct (R := ℤ) .skew .dense 4 4 4) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(10,4),(3,4),(10,5),(3,5),(10,6),(3,6),(10,7),(3,7),(9,4),(9,0),(9,5),(9,1),(9,6),(9,2),(9,7),(9,3)],[(20,0),(20,8),(20,1),(20,9),(20,2),(20,10),(20,3),(20,11),(20,12),(6,8),(20,13),(6,9),(20,14),(6,10),(20,15),(6,11)],[(10,0),(3,0),(10,12),(9,12),(3,12),(10,1),(3,1),(10,13),(9,13),(3,13),(10,2),(3,2),(10,14),(9,14),(3,14),(10,3)],[(3,3),(10,15),(9,15),(3,15),(5,8),(12,8),(17,8),(18,8),(24,8),(5,9),(12,9),(17,9),(18,9),(24,9),(5,10),(12,10)],[(17,10),(18,10),(24,10),(5,11),(12,11),(17,11),(18,11),(24,11),(17,0),(17,4),(24,4),(24,0),(9,8),(18,4),(10,8),(12,4)],[(5,4),(18,12),(6,12),(6,4),(12,0),(5,0),(12,12),(6,0),(24,12),(18,0),(17,1),(17,5),(24,5),(24,1),(9,9),(18,5)],[(10,9),(12,5),(5,5),(18,13),(6,13),(6,5),(12,1),(5,1),(12,13),(6,1),(24,13),(18,1),(17,2),(17,6),(24,6),(24,2)],[(9,10),(18,6),(10,10),(12,6),(5,6),(18,14),(6,14),(6,6),(12,2),(5,2),(12,14),(6,2),(24,14),(18,2),(17,3),(17,7)],[(24,7),(24,3),(9,11),(18,7),(10,11),(12,7),(5,7),(18,15),(6,15),(6,7),(12,3)]]

private def colTable : List (List (ℕ × ℕ)) := [[(11,0),(11,8),(11,1),(11,9),(11,2),(11,10),(11,3),(11,11),(11,12),(25,8),(11,13),(25,9),(11,14),(25,10),(11,15),(25,11)],[(21,4),(28,4),(21,5),(28,5),(21,6),(28,6),(21,7),(28,7),(22,4),(22,0),(22,5),(22,1),(22,6),(22,2),(22,7),(22,3)],[(26,8),(19,8),(14,8),(13,8),(7,8),(26,9),(19,9),(14,9),(13,9),(7,9),(26,10),(19,10),(14,10),(13,10),(7,10),(26,11)],[(19,11),(14,11),(13,11),(7,11),(21,0),(28,0),(21,12),(22,12),(28,12),(21,1),(28,1),(21,13),(22,13),(28,13),(21,2),(28,2)],[(21,14),(22,14),(28,14),(21,3),(28,3),(21,15),(22,15),(28,15),(25,4),(25,0),(26,12),(25,12),(13,12),(26,0),(14,12),(13,0)],[(7,12),(22,8),(7,0),(14,0),(13,4),(21,8),(14,4),(7,4),(26,4),(19,4),(25,5),(25,1),(26,13),(25,13),(13,13),(26,1)],[(14,13),(13,1),(7,13),(22,9),(7,1),(14,1),(13,5),(21,9),(14,5),(7,5),(26,5),(19,5),(25,6),(25,2),(26,14),(25,14)],[(13,14),(26,2),(14,14),(13,2),(7,14),(22,10),(7,2),(14,2),(13,6),(21,10),(14,6),(7,6),(26,6),(19,6),(25,7),(25,3)],[(26,15),(25,15),(13,15),(26,3),(14,15),(13,3),(7,15),(22,11),(7,3),(14,3),(13,7)]]

private def rows (i : Fin 139) : Set.powersetCard (Fin 5) 2 × Fin (MatrixShape.dim .dense 4 4) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 139) : Set.powersetCard (Fin 5) 3 × Fin (4 * 4) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 139) : ℤ := (NaturalFlattening.koszulDegreeFirst 2).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 139) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 139, 0 ≤ i.val → i.val < 10 → GoodDir i := by
  decide +kernel

private theorem good1 : ∀ i : Fin 139, 10 ≤ i.val → i.val < 20 → GoodDir i := by
  decide +kernel

private theorem good2 : ∀ i : Fin 139, 20 ≤ i.val → i.val < 30 → GoodDir i := by
  decide +kernel

private theorem good3 : ∀ i : Fin 139, 30 ≤ i.val → i.val < 40 → GoodDir i := by
  decide +kernel

private theorem good4 : ∀ i : Fin 139, 40 ≤ i.val → i.val < 50 → GoodDir i := by
  decide +kernel

private theorem good5 : ∀ i : Fin 139, 50 ≤ i.val → i.val < 60 → GoodDir i := by
  decide +kernel

private theorem good6 : ∀ i : Fin 139, 60 ≤ i.val → i.val < 70 → GoodDir i := by
  decide +kernel

private theorem good7 : ∀ i : Fin 139, 70 ≤ i.val → i.val < 80 → GoodDir i := by
  decide +kernel

private theorem good8 : ∀ i : Fin 139, 80 ≤ i.val → i.val < 90 → GoodDir i := by
  decide +kernel

private theorem good9 : ∀ i : Fin 139, 90 ≤ i.val → i.val < 100 → GoodDir i := by
  decide +kernel

private theorem good10 : ∀ i : Fin 139, 100 ≤ i.val → i.val < 110 → GoodDir i := by
  decide +kernel

private theorem good11 : ∀ i : Fin 139, 110 ≤ i.val → i.val < 120 → GoodDir i := by
  decide +kernel

private theorem good12 : ∀ i : Fin 139, 120 ≤ i.val → i.val < 130 → GoodDir i := by
  decide +kernel

private theorem good13 : ∀ i : Fin 139, 130 ≤ i.val → i.val < 139 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 139) : GoodDir i :=
  if h : i.val < 10 then good0 i (by omega) h else if h : i.val < 20 then good1 i (by omega) h else if h : i.val < 30 then good2 i (by omega) h else if h : i.val < 40 then good3 i (by omega) h else if h : i.val < 50 then good4 i (by omega) h else if h : i.val < 60 then good5 i (by omega) h else if h : i.val < 70 then good6 i (by omega) h else if h : i.val < 80 then good7 i (by omega) h else if h : i.val < 90 then good8 i (by omega) h else if h : i.val < 100 then good9 i (by omega) h else if h : i.val < 110 then good10 i (by omega) h else if h : i.val < 120 then good11 i (by omega) h else if h : i.val < 130 then good12 i (by omega) h else good13 i (by omega) (by omega)

private theorem good (i : Fin 139) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of a zero-diagonal skew-symmetric `4 × 4` matrix and a dense `4 × 4` matrix has border rank at least 24. -/
theorem borderRank_ge (F : Type) [Field F] :
    24 ≤ borderRank (structuredProduct (R := F) .skew .dense 4 4 4) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 2) F (structuredProduct (R := ℤ) .skew .dense 4 4 4) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 139 ≤ (5 - 1).choose 2 * _ at h
  have hc : (5 - 1).choose 2 = 6 := by decide
  rw [hc] at h
  omega

/-- Over the field with two elements, the product of a zero-diagonal skew-symmetric `4 × 4` matrix and a dense `4 × 4` matrix has tensor rank at least 24. -/
theorem main :
    24 ≤ tensorRank (structuredProduct (R := (ZMod 2)) .skew .dense 4 4 4) :=
  le_trans (by decide) ((borderRank_ge (ZMod 2)).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R003052
