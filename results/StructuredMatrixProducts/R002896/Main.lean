import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of a symmetric `4 × 4` matrix and a dense `4 × 4` matrix has tensor rank at least 27. A Koszul flattening of degree 2 of a projection of the first mode to dimension 5 has a `157 × 157` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R002896

open OpenTanuki

private def projectionTable : List ℤ := [0,0,0,0,0,1,0,0,0,0,-1,-1,-1,0,0,1,-1,0,0,0,1,1,0,-1,0,0,1,1,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,1]

private def projection : Matrix (Fin 5) (Fin (MatrixShape.dim .symmetric 4 4)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 10 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[-1,0,0,0,-1,0,0,0,-1,0,0,0,0,0,0,0],[0,-1,0,0,0,-1,0,0,0,-1,0,0,0,0,0,0],[0,0,-1,0,0,0,-1,0,0,0,-1,0,0,0,0,0],[0,0,0,-1,0,0,0,-1,0,0,0,-1,0,0,0,0],[-1,0,0,0,0,0,0,0,1,0,0,0,-1,0,0,0],[0,-1,0,0,0,0,0,0,0,1,0,0,0,-1,0,0],[0,0,-1,0,0,0,0,0,0,0,1,0,0,0,-1,0],[0,0,0,-1,0,0,0,0,0,0,0,1,0,0,0,-1],[-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0]],[[1,0,0,0,1,0,0,0,0,0,0,0,-1,0,0,0],[0,1,0,0,0,1,0,0,0,0,0,0,0,-1,0,0],[0,0,1,0,0,0,1,0,0,0,0,0,0,0,-1,0],[0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,-1],[1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,1,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,1,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],[-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0]],[[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,0,1,0,0,0],[0,0,0,0,0,-1,0,0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,-1,0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,1]]]

private def projected : Tensor 5 (MatrixShape.dim .dense 4 4) (4 * 4) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapFirst projection (structuredProduct (R := ℤ) .symmetric .dense 4 4 4) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (structuredProduct (R := ℤ) .symmetric .dense 4 4 4) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(6,0),(6,1),(6,2),(6,3),(6,8),(5,8),(6,9),(5,9),(6,10),(5,10),(6,11),(5,11),(20,12),(18,12),(20,8),(5,12)],[(6,12),(18,0),(20,13),(18,13),(20,9),(5,13),(6,13),(18,1),(20,14),(18,14),(20,10),(5,14),(6,14),(18,2),(20,15),(18,15)],[(20,11),(5,15),(6,15),(18,3),(3,8),(5,0),(6,4),(12,0),(10,0),(12,8),(5,4),(3,0),(10,8),(3,4),(9,8),(12,4)],[(3,12),(17,12),(18,8),(20,0),(12,12),(20,4),(17,8),(24,12),(24,0),(18,4),(17,0),(17,4),(24,8),(9,12),(10,12),(24,4)],[(10,4),(9,0),(9,4),(3,9),(5,1),(6,5),(12,1),(10,1),(12,9),(5,5),(3,1),(10,9),(3,5),(9,9),(12,5),(3,13)],[(17,13),(18,9),(20,1),(12,13),(20,5),(17,9),(24,13),(24,1),(18,5),(17,1),(17,5),(24,9),(9,13),(10,13),(24,5),(10,5)],[(9,1),(9,5),(3,10),(5,2),(6,6),(12,2),(10,2),(12,10),(5,6),(3,2),(10,10),(3,6),(9,10),(12,6),(3,14),(17,14)],[(18,10),(20,2),(12,14),(20,6),(17,10),(24,14),(24,2),(18,6),(17,2),(17,6),(24,10),(9,14),(10,14),(24,6),(10,6),(9,2)],[(9,6),(3,11),(5,3),(6,7),(12,3),(10,3),(12,11),(5,7),(3,3),(10,11),(3,7),(9,11),(12,7),(3,15),(17,15),(18,11)],[(20,3),(12,15),(20,7),(17,11),(24,15),(24,3),(18,7),(17,3),(17,7),(24,11),(9,15),(10,15),(24,7)]]

private def colTable : List (List (ℕ × ℕ)) := [[(14,0),(14,1),(14,2),(14,3),(7,4),(7,0),(7,5),(7,1),(7,6),(7,2),(7,7),(7,3),(22,4),(22,0),(21,4),(21,12)],[(22,12),(26,0),(22,5),(22,1),(21,5),(21,13),(22,13),(26,1),(22,6),(22,2),(21,6),(21,14),(22,14),(26,2),(22,7),(22,3)],[(21,7),(21,15),(22,15),(26,3),(7,8),(13,0),(14,4),(14,8),(14,12),(13,4),(7,12),(11,0),(11,4),(19,12),(13,8),(28,12)],[(19,4),(21,0),(22,8),(28,0),(28,4),(21,8),(19,0),(26,4),(26,8),(19,8),(25,0),(25,4),(28,8),(25,12),(26,12),(25,8)],[(11,8),(13,12),(11,12),(7,9),(13,1),(14,5),(14,9),(14,13),(13,5),(7,13),(11,1),(11,5),(19,13),(13,9),(28,13),(19,5)],[(21,1),(22,9),(28,1),(28,5),(21,9),(19,1),(26,5),(26,9),(19,9),(25,1),(25,5),(28,9),(25,13),(26,13),(25,9),(11,9)],[(13,13),(11,13),(7,10),(13,2),(14,6),(14,10),(14,14),(13,6),(7,14),(11,2),(11,6),(19,14),(13,10),(28,14),(19,6),(21,2)],[(22,10),(28,2),(28,6),(21,10),(19,2),(26,6),(26,10),(19,10),(25,2),(25,6),(28,10),(25,14),(26,14),(25,10),(11,10),(13,14)],[(11,14),(7,11),(13,3),(14,7),(14,11),(14,15),(13,7),(7,15),(11,3),(11,7),(19,15),(13,11),(28,15),(19,7),(21,3),(22,11)],[(28,3),(28,7),(21,11),(19,3),(26,7),(26,11),(19,11),(25,3),(25,7),(28,11),(25,15),(26,15),(25,11)]]

private def rows (i : Fin 157) : Set.powersetCard (Fin 5) 2 × Fin (MatrixShape.dim .dense 4 4) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 157) : Set.powersetCard (Fin 5) 3 × Fin (4 * 4) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 157) : ℤ := (NaturalFlattening.koszulDegreeFirst 2).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 157) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 157, 0 ≤ i.val → i.val < 9 → GoodDir i := by
  decide +kernel

private theorem good1 : ∀ i : Fin 157, 9 ≤ i.val → i.val < 18 → GoodDir i := by
  decide +kernel

private theorem good2 : ∀ i : Fin 157, 18 ≤ i.val → i.val < 27 → GoodDir i := by
  decide +kernel

private theorem good3 : ∀ i : Fin 157, 27 ≤ i.val → i.val < 36 → GoodDir i := by
  decide +kernel

private theorem good4 : ∀ i : Fin 157, 36 ≤ i.val → i.val < 45 → GoodDir i := by
  decide +kernel

private theorem good5 : ∀ i : Fin 157, 45 ≤ i.val → i.val < 54 → GoodDir i := by
  decide +kernel

private theorem good6 : ∀ i : Fin 157, 54 ≤ i.val → i.val < 63 → GoodDir i := by
  decide +kernel

private theorem good7 : ∀ i : Fin 157, 63 ≤ i.val → i.val < 72 → GoodDir i := by
  decide +kernel

private theorem good8 : ∀ i : Fin 157, 72 ≤ i.val → i.val < 81 → GoodDir i := by
  decide +kernel

private theorem good9 : ∀ i : Fin 157, 81 ≤ i.val → i.val < 90 → GoodDir i := by
  decide +kernel

private theorem good10 : ∀ i : Fin 157, 90 ≤ i.val → i.val < 99 → GoodDir i := by
  decide +kernel

private theorem good11 : ∀ i : Fin 157, 99 ≤ i.val → i.val < 108 → GoodDir i := by
  decide +kernel

private theorem good12 : ∀ i : Fin 157, 108 ≤ i.val → i.val < 117 → GoodDir i := by
  decide +kernel

private theorem good13 : ∀ i : Fin 157, 117 ≤ i.val → i.val < 126 → GoodDir i := by
  decide +kernel

private theorem good14 : ∀ i : Fin 157, 126 ≤ i.val → i.val < 135 → GoodDir i := by
  decide +kernel

private theorem good15 : ∀ i : Fin 157, 135 ≤ i.val → i.val < 144 → GoodDir i := by
  decide +kernel

private theorem good16 : ∀ i : Fin 157, 144 ≤ i.val → i.val < 153 → GoodDir i := by
  decide +kernel

private theorem good17 : ∀ i : Fin 157, 153 ≤ i.val → i.val < 157 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 157) : GoodDir i :=
  if h : i.val < 9 then good0 i (by omega) h else if h : i.val < 18 then good1 i (by omega) h else if h : i.val < 27 then good2 i (by omega) h else if h : i.val < 36 then good3 i (by omega) h else if h : i.val < 45 then good4 i (by omega) h else if h : i.val < 54 then good5 i (by omega) h else if h : i.val < 63 then good6 i (by omega) h else if h : i.val < 72 then good7 i (by omega) h else if h : i.val < 81 then good8 i (by omega) h else if h : i.val < 90 then good9 i (by omega) h else if h : i.val < 99 then good10 i (by omega) h else if h : i.val < 108 then good11 i (by omega) h else if h : i.val < 117 then good12 i (by omega) h else if h : i.val < 126 then good13 i (by omega) h else if h : i.val < 135 then good14 i (by omega) h else if h : i.val < 144 then good15 i (by omega) h else if h : i.val < 153 then good16 i (by omega) h else good17 i (by omega) (by omega)

private theorem good (i : Fin 157) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of a symmetric `4 × 4` matrix and a dense `4 × 4` matrix has border rank at least 27. -/
theorem borderRank_ge (F : Type) [Field F] :
    27 ≤ borderRank (structuredProduct (R := F) .symmetric .dense 4 4 4) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 2) F (structuredProduct (R := ℤ) .symmetric .dense 4 4 4) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 157 ≤ (5 - 1).choose 2 * _ at h
  have hc : (5 - 1).choose 2 = 6 := by decide
  rw [hc] at h
  omega

/-- Over every field of characteristic zero, the product of a symmetric `4 × 4` matrix and a dense `4 × 4` matrix has tensor rank at least 27. -/
    theorem main (F : Type) [Field F] [CharZero F] :
        27 ≤ tensorRank (structuredProduct (R := F) .symmetric .dense 4 4 4) :=
      le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002896
