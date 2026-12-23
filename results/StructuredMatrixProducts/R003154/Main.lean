import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of a symmetric `5 × 5` matrix and a zero-diagonal skew-symmetric `5 × 5` matrix has tensor rank at least 25. A Koszul flattening of degree 2 of a projection of the second mode to dimension 5 has a `145 × 145` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R003154

open OpenTanuki

private def projectionTable : List ℤ := [-1,0,0,0,0,0,1,0,0,1,1,0,-1,1,0,1,1,-1,-1,0,0,0,0,0,0,0,0,-1,0,0,0,-1,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,-1,0]

private def projection : Matrix (Fin 5) (Fin (MatrixShape.dim .skew 5 5)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 10 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[1,0,0,0,1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,1,1,0,1,0,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-1,-1,0,0,0,0,0,0,1,0,-1,1,0,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],[1,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1,1,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0]],[[0,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0],[-1,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,-1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0]],[[0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,-1,0,0,1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,-1,-1,0,0,1,1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,1,0,0,0,0,0],[0,0,0,0,0,1,-1,1,0,0,0,0,0,0,0,-1,0,0,1,1,0,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,1],[0,0,0,0,0,-1,-1,1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,1,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,1,-1,1,0,0,0,0,0,-1,-1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,-1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,-1,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,-1,-1,1,0,0,0,0,0,0,0,0,0,0,-1,-1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,-1]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,-1,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,1,0,0,1,-1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,0,0,0,0,1],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,-1,1,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,0,0]]]

private def projected : Tensor (MatrixShape.dim .symmetric 5 5) 5 (5 * 5) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapSecond projection (structuredProduct (R := ℤ) .symmetric .skew 5 5 5) = projected := by
  have h : ∀ i j o, Tensor.mapSecond projection (structuredProduct (R := ℤ) .symmetric .skew 5 5 5) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(3,1),(18,1),(17,1),(3,6),(18,0),(17,0),(3,0),(18,6),(17,6),(18,4),(10,11),(9,11),(3,11),(17,4),(18,11),(17,11)],[(3,12),(17,12),(18,12),(3,4),(10,4),(9,4),(3,2),(9,3),(10,0),(10,6),(3,7),(18,7),(10,16),(18,16),(9,16),(17,16)],[(3,17),(17,17),(18,17),(5,18),(17,18),(5,19),(17,19),(18,21),(3,8),(10,8),(6,15),(6,14),(18,15),(18,14),(18,10),(17,10)],[(3,10),(9,14),(9,13),(3,5),(17,9),(24,19),(24,18),(18,5),(17,5),(9,9),(9,8),(24,14),(17,14),(9,19),(9,6),(24,4)],[(10,1),(9,1),(17,2),(18,2),(24,0),(24,1),(17,3),(24,3),(17,7),(20,12),(6,12),(3,3),(5,11),(6,11),(20,11),(6,16)],[(9,18),(20,19),(9,2),(5,17),(20,16),(6,17),(6,4),(5,4),(5,3),(6,0),(6,6),(5,6),(20,0),(6,2),(20,2),(12,3)],[(12,4),(5,0),(6,1),(5,1),(20,1),(5,2),(12,1),(20,3),(20,4),(12,0),(5,7),(20,6),(12,18),(20,18),(12,19),(6,21)],[(10,21),(5,22),(20,21),(5,23),(9,23),(12,11),(5,13),(12,13),(5,14),(17,13),(24,11),(24,13),(17,23),(12,23),(12,6),(5,8)],[(12,8),(5,9),(17,8),(24,6),(20,14),(20,13),(20,23),(6,5),(20,8),(10,5),(24,8),(12,9),(24,9),(12,5),(20,5),(20,9)],[(6,19)]]

private def colTable : List (List (ℕ × ℕ)) := [[(19,0),(19,4),(19,3),(19,1),(26,2),(25,2),(11,2),(19,8),(19,7),(26,3),(11,11),(11,10),(19,2),(25,3),(19,11),(19,10)],[(7,10),(21,10),(22,10),(11,3),(11,1),(11,0),(7,3),(13,2),(26,1),(11,8),(7,7),(22,7),(11,13),(19,13),(11,12),(19,12)],[(7,12),(21,12),(22,12),(13,13),(25,13),(13,12),(25,12),(19,14),(7,6),(14,6),(14,10),(22,9),(26,10),(19,6),(26,9),(25,9)],[(11,9),(11,6),(13,9),(19,5),(25,7),(26,7),(28,10),(26,6),(25,6),(11,5),(13,6),(25,10),(19,9),(11,7),(25,1),(26,0)],[(11,4),(25,0),(21,3),(22,3),(26,4),(25,4),(21,2),(28,2),(21,7),(22,11),(14,2),(7,2),(7,11),(22,2),(21,11),(7,13)],[(13,10),(28,12),(13,3),(21,13),(22,13),(14,3),(7,1),(7,0),(13,4),(22,1),(7,8),(21,1),(22,4),(14,0),(28,0),(14,1)],[(13,1),(7,4),(22,0),(21,0),(21,4),(13,0),(14,4),(28,4),(28,3),(28,1),(21,8),(22,8),(14,7),(28,13),(13,7),(7,14)],[(11,14),(21,14),(22,14),(13,14),(13,11),(14,11),(7,9),(14,9),(21,9),(25,11),(26,11),(28,9),(25,14),(14,8),(13,8),(7,5)],[(14,5),(21,6),(25,8),(26,8),(22,6),(28,11),(28,14),(22,5),(28,8),(26,5),(28,6),(13,5),(25,5),(28,5),(21,5),(28,7)],[(14,12)]]

private def rows (i : Fin 145) : Set.powersetCard (Fin 5) 2 × Fin (5 * 5) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 145) : Set.powersetCard (Fin 5) 3 × Fin (MatrixShape.dim .symmetric 5 5) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 145) : ℤ := (NaturalFlattening.koszulDegreeSecond 2).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 145) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 145, 0 ≤ i.val → i.val < 10 → GoodDir i := by
  decide +kernel

private theorem good1 : ∀ i : Fin 145, 10 ≤ i.val → i.val < 20 → GoodDir i := by
  decide +kernel

private theorem good2 : ∀ i : Fin 145, 20 ≤ i.val → i.val < 30 → GoodDir i := by
  decide +kernel

private theorem good3 : ∀ i : Fin 145, 30 ≤ i.val → i.val < 40 → GoodDir i := by
  decide +kernel

private theorem good4 : ∀ i : Fin 145, 40 ≤ i.val → i.val < 50 → GoodDir i := by
  decide +kernel

private theorem good5 : ∀ i : Fin 145, 50 ≤ i.val → i.val < 60 → GoodDir i := by
  decide +kernel

private theorem good6 : ∀ i : Fin 145, 60 ≤ i.val → i.val < 70 → GoodDir i := by
  decide +kernel

private theorem good7 : ∀ i : Fin 145, 70 ≤ i.val → i.val < 80 → GoodDir i := by
  decide +kernel

private theorem good8 : ∀ i : Fin 145, 80 ≤ i.val → i.val < 90 → GoodDir i := by
  decide +kernel

private theorem good9 : ∀ i : Fin 145, 90 ≤ i.val → i.val < 100 → GoodDir i := by
  decide +kernel

private theorem good10 : ∀ i : Fin 145, 100 ≤ i.val → i.val < 110 → GoodDir i := by
  decide +kernel

private theorem good11 : ∀ i : Fin 145, 110 ≤ i.val → i.val < 120 → GoodDir i := by
  decide +kernel

private theorem good12 : ∀ i : Fin 145, 120 ≤ i.val → i.val < 130 → GoodDir i := by
  decide +kernel

private theorem good13 : ∀ i : Fin 145, 130 ≤ i.val → i.val < 140 → GoodDir i := by
  decide +kernel

private theorem good14 : ∀ i : Fin 145, 140 ≤ i.val → i.val < 145 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 145) : GoodDir i :=
  if h : i.val < 10 then good0 i (by omega) h else if h : i.val < 20 then good1 i (by omega) h else if h : i.val < 30 then good2 i (by omega) h else if h : i.val < 40 then good3 i (by omega) h else if h : i.val < 50 then good4 i (by omega) h else if h : i.val < 60 then good5 i (by omega) h else if h : i.val < 70 then good6 i (by omega) h else if h : i.val < 80 then good7 i (by omega) h else if h : i.val < 90 then good8 i (by omega) h else if h : i.val < 100 then good9 i (by omega) h else if h : i.val < 110 then good10 i (by omega) h else if h : i.val < 120 then good11 i (by omega) h else if h : i.val < 130 then good12 i (by omega) h else if h : i.val < 140 then good13 i (by omega) h else good14 i (by omega) (by omega)

private theorem good (i : Fin 145) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of a symmetric `5 × 5` matrix and a zero-diagonal skew-symmetric `5 × 5` matrix has border rank at least 25. -/
theorem borderRank_ge (F : Type) [Field F] :
    25 ≤ borderRank (structuredProduct (R := F) .symmetric .skew 5 5 5) := by
  have h := NaturalFlattening.le_borderRank_of_mapSecond_sparse_pivots
    (NaturalFlattening.koszulDegreeSecond 2) F (structuredProduct (R := ℤ) .symmetric .skew 5 5 5) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 145 ≤ (5 - 1).choose 2 * _ at h
  have hc : (5 - 1).choose 2 = 6 := by decide
  rw [hc] at h
  omega

/-- Over every field of characteristic zero, the product of a symmetric `5 × 5` matrix and a zero-diagonal skew-symmetric `5 × 5` matrix has tensor rank at least 25. -/
theorem main (F : Type) [Field F] [CharZero F] :
    25 ≤ tensorRank (structuredProduct (R := F) .symmetric .skew 5 5 5) :=
  le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R003154
