import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of an upper triangular `4 × 4` matrix and a dense `4 × 4` matrix has tensor rank at least 23. A Koszul flattening of degree 2 of a projection of the first mode to dimension 5 has a `133 × 133` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R002962

open OpenTanuki

private def projectionTable : List ℤ := [0,-1,0,1,0,1,0,0,-1,0,-1,-1,1,1,1,0,0,0,0,0,0,0,0,0,0,-1,-1,0,0,1,1,0,0,0,0,0,-1,0,0,0,0,1,0,-1,-1,0,-1,1,-1,1]

private def projection : Matrix (Fin 5) (Fin (MatrixShape.dim .upper 4 4)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 10 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,-1,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,-1,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,-1,0,0,0,0]],[[-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0,0],[-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,1,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,0,1,0,0,0],[0,0,0,0,0,-1,0,0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,-1,0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,1]],[[1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0],[1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0,0],[0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,-1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0,0,1,0,0,0,0],[-1,0,0,0,-1,0,0,0,-1,0,0,0,1,0,0,0],[0,-1,0,0,0,-1,0,0,0,-1,0,0,0,1,0,0],[0,0,-1,0,0,0,-1,0,0,0,-1,0,0,0,1,0],[0,0,0,-1,0,0,0,-1,0,0,0,-1,0,0,0,1]]]

private def projected : Tensor 5 (MatrixShape.dim .dense 4 4) (4 * 4) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapFirst projection (structuredProduct (R := ℤ) .upper .dense 4 4 4) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (structuredProduct (R := ℤ) .upper .dense 4 4 4) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(9,0),(12,0),(24,0),(9,1),(12,1),(24,1),(9,2),(12,2),(24,2),(9,3),(12,3),(24,3),(10,4),(18,4),(17,0),(17,4)],[(10,5),(18,5),(17,1),(17,5),(10,6),(18,6),(17,2),(17,6),(10,7),(18,7),(17,3),(17,7),(17,8),(20,8),(20,0),(17,9)],[(20,9),(20,1),(17,10),(20,10),(20,2),(17,11),(20,11),(20,3),(18,8),(6,4),(5,0),(20,4),(5,4),(5,8),(20,12),(12,4)],[(24,8),(9,4),(17,12),(5,12),(9,8),(12,8),(24,12),(12,12),(6,8),(10,8),(3,8),(18,12),(6,12),(18,9),(6,5),(5,1)],[(20,5),(5,5),(5,9),(20,13),(12,5),(24,9),(9,5),(17,13),(5,13),(9,9),(12,9),(24,13),(12,13),(6,9),(10,9),(3,9)],[(18,13),(6,13),(18,10),(6,6),(5,2),(20,6),(5,6),(5,10),(20,14),(12,6),(24,10),(9,6),(17,14),(5,14),(9,10),(12,10)],[(24,14),(12,14),(6,10),(10,10),(3,10),(18,14),(6,14),(18,11),(6,7),(5,3),(20,7),(5,7),(5,11),(20,15),(12,7),(24,11)],[(9,7),(17,15),(5,15),(9,11),(12,11),(24,15),(12,15),(6,11),(10,11),(3,11),(18,15),(6,15),(10,12),(10,13),(10,14),(10,15)],[(3,12),(9,12),(3,13),(9,13),(3,14)]]

private def colTable : List (List (ℕ × ℕ)) := [[(11,0),(14,0),(26,0),(11,1),(14,1),(26,1),(11,2),(14,2),(26,2),(11,3),(14,3),(26,3),(26,4),(19,0),(25,0),(19,4)],[(26,5),(19,1),(25,1),(19,5),(26,6),(19,2),(25,2),(19,6),(26,7),(19,3),(25,3),(19,7),(21,4),(22,0),(28,0),(21,5)],[(22,1),(28,1),(21,6),(22,2),(28,2),(21,7),(22,3),(28,3),(22,4),(7,0),(13,0),(21,0),(7,4),(21,8),(28,4),(14,4)],[(25,4),(11,4),(21,12),(13,4),(25,8),(28,8),(28,12),(13,8),(22,8),(26,8),(19,8),(22,12),(7,8),(22,5),(7,1),(13,1)],[(21,1),(7,5),(21,9),(28,5),(14,5),(25,5),(11,5),(21,13),(13,5),(25,9),(28,9),(28,13),(13,9),(22,9),(26,9),(19,9)],[(22,13),(7,9),(22,6),(7,2),(13,2),(21,2),(7,6),(21,10),(28,6),(14,6),(25,6),(11,6),(21,14),(13,6),(25,10),(28,10)],[(28,14),(13,10),(22,10),(26,10),(19,10),(22,14),(7,10),(22,7),(7,3),(13,3),(21,3),(7,7),(21,11),(28,7),(14,7),(25,7)],[(11,7),(21,15),(13,7),(25,11),(28,11),(28,15),(13,11),(22,11),(26,11),(19,11),(22,15),(7,11),(11,8),(11,9),(11,10),(11,11)],[(7,12),(13,12),(7,13),(13,13),(7,14)]]

private def rows (i : Fin 133) : Set.powersetCard (Fin 5) 2 × Fin (MatrixShape.dim .dense 4 4) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 133) : Set.powersetCard (Fin 5) 3 × Fin (4 * 4) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 133) : ℤ := (NaturalFlattening.koszulDegreeFirst 2).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 133) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 133, 0 ≤ i.val → i.val < 11 → GoodDir i := by
  decide +kernel

private theorem good1 : ∀ i : Fin 133, 11 ≤ i.val → i.val < 22 → GoodDir i := by
  decide +kernel

private theorem good2 : ∀ i : Fin 133, 22 ≤ i.val → i.val < 33 → GoodDir i := by
  decide +kernel

private theorem good3 : ∀ i : Fin 133, 33 ≤ i.val → i.val < 44 → GoodDir i := by
  decide +kernel

private theorem good4 : ∀ i : Fin 133, 44 ≤ i.val → i.val < 55 → GoodDir i := by
  decide +kernel

private theorem good5 : ∀ i : Fin 133, 55 ≤ i.val → i.val < 66 → GoodDir i := by
  decide +kernel

private theorem good6 : ∀ i : Fin 133, 66 ≤ i.val → i.val < 77 → GoodDir i := by
  decide +kernel

private theorem good7 : ∀ i : Fin 133, 77 ≤ i.val → i.val < 88 → GoodDir i := by
  decide +kernel

private theorem good8 : ∀ i : Fin 133, 88 ≤ i.val → i.val < 99 → GoodDir i := by
  decide +kernel

private theorem good9 : ∀ i : Fin 133, 99 ≤ i.val → i.val < 110 → GoodDir i := by
  decide +kernel

private theorem good10 : ∀ i : Fin 133, 110 ≤ i.val → i.val < 121 → GoodDir i := by
  decide +kernel

private theorem good11 : ∀ i : Fin 133, 121 ≤ i.val → i.val < 132 → GoodDir i := by
  decide +kernel

private theorem good12 : ∀ i : Fin 133, 132 ≤ i.val → i.val < 133 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 133) : GoodDir i :=
  if h : i.val < 11 then good0 i (by omega) h else if h : i.val < 22 then good1 i (by omega) h else if h : i.val < 33 then good2 i (by omega) h else if h : i.val < 44 then good3 i (by omega) h else if h : i.val < 55 then good4 i (by omega) h else if h : i.val < 66 then good5 i (by omega) h else if h : i.val < 77 then good6 i (by omega) h else if h : i.val < 88 then good7 i (by omega) h else if h : i.val < 99 then good8 i (by omega) h else if h : i.val < 110 then good9 i (by omega) h else if h : i.val < 121 then good10 i (by omega) h else if h : i.val < 132 then good11 i (by omega) h else good12 i (by omega) (by omega)

private theorem good (i : Fin 133) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of an upper triangular `4 × 4` matrix and a dense `4 × 4` matrix has border rank at least 23. -/
theorem borderRank_ge (F : Type) [Field F] :
    23 ≤ borderRank (structuredProduct (R := F) .upper .dense 4 4 4) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 2) F (structuredProduct (R := ℤ) .upper .dense 4 4 4) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 133 ≤ (5 - 1).choose 2 * _ at h
  have hc : (5 - 1).choose 2 = 6 := by decide
  rw [hc] at h
  omega

/-- Over every field of characteristic zero, the product of an upper triangular `4 × 4` matrix and a dense `4 × 4` matrix has tensor rank at least 23. -/
theorem main (F : Type) [Field F] [CharZero F] :
    23 ≤ tensorRank (structuredProduct (R := F) .upper .dense 4 4 4) :=
  le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002962
