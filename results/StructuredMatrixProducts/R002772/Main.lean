import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of an upper triangular `3 × 3` matrix and a dense `3 × 3` matrix has tensor rank at least 12. A Koszul flattening of degree 2 of a projection of the first mode to dimension 5 has a `67 × 67` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace StructuredMatrixProducts.R002772

open OpenTanuki

private def projectionTable : List ℤ := [0,0,0,1,0,0,-1,0,-1,0,1,-1,-1,1,0,0,0,0,-1,0,-1,0,1,0,0,0,0,0,1,0]

private def projection : Matrix (Fin 5) (Fin (MatrixShape.dim .upper 3 3)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 6 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]],[[-1,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[-1,0,0,1,0,0,-1,0,0],[0,-1,0,0,1,0,0,-1,0],[0,0,-1,0,0,1,0,0,-1]],[[-1,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0],[0,0,1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0]],[[-1,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[-1,0,0,1,0,0,0,0,0],[0,-1,0,0,1,0,0,0,0],[0,0,-1,0,0,1,0,0,0]],[[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0]]]

private def projected : Tensor 5 (MatrixShape.dim .dense 3 3) (3 * 3) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapFirst projection (structuredProduct (R := ℤ) .upper .dense 3 3 3) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (structuredProduct (R := ℤ) .upper .dense 3 3 3) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(12,0),(12,1),(12,2),(3,3),(5,0),(9,0),(17,3),(10,3),(3,4),(5,1),(9,1),(17,4),(10,4),(3,5),(5,2),(9,2)],[(17,5),(10,5),(3,6),(18,3),(20,0),(24,0),(24,3),(9,6),(18,6),(24,6),(3,7),(18,4),(20,1),(24,1),(24,4),(9,7)],[(18,7),(24,7),(3,8),(18,5),(20,2),(24,2),(24,5),(9,8),(18,8),(24,8),(6,3),(12,3),(20,3),(5,6),(6,4),(12,4)],[(20,4),(5,7),(6,5),(12,5),(20,5),(5,8),(17,6),(17,0),(12,6),(6,6),(20,6),(17,7),(17,1),(12,7),(6,7),(20,7)],[(17,8),(17,2),(12,8)]]

private def colTable : List (List (ℕ × ℕ)) := [[(14,0),(14,1),(14,2),(7,0),(13,0),(11,0),(21,0),(11,3),(7,1),(13,1),(11,1),(21,1),(11,4),(7,2),(13,2),(11,2)],[(21,2),(11,5),(19,3),(22,0),(28,0),(26,0),(25,3),(11,6),(26,3),(26,6),(19,4),(22,1),(28,1),(26,1),(25,4),(11,7)],[(26,4),(26,7),(19,5),(22,2),(28,2),(26,2),(25,5),(11,8),(26,5),(26,8),(7,3),(13,3),(21,3),(7,6),(7,4),(13,4)],[(21,4),(7,7),(7,5),(13,5),(21,5),(7,8),(19,6),(19,0),(14,6),(14,3),(22,3),(19,7),(19,1),(14,7),(14,4),(22,4)],[(19,8),(19,2),(14,8)]]

private def rows (i : Fin 67) : Set.powersetCard (Fin 5) 2 × Fin (MatrixShape.dim .dense 3 3) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 67) : Set.powersetCard (Fin 5) 3 × Fin (3 * 3) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 67) : ℤ := (NaturalFlattening.koszulDegreeFirst 2).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,true,false,false,true,false,true,false,false,true,false,true,true]

private abbrev GoodDir (i : Fin 67) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 67, 0 ≤ i.val → i.val < 22 → GoodDir i := by
  decide +kernel

private theorem good1 : ∀ i : Fin 67, 22 ≤ i.val → i.val < 44 → GoodDir i := by
  decide +kernel

private theorem good2 : ∀ i : Fin 67, 44 ≤ i.val → i.val < 66 → GoodDir i := by
  decide +kernel

private theorem good3 : ∀ i : Fin 67, 66 ≤ i.val → i.val < 67 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 67) : GoodDir i :=
  if h : i.val < 22 then good0 i (by omega) h else if h : i.val < 44 then good1 i (by omega) h else if h : i.val < 66 then good2 i (by omega) h else good3 i (by omega) (by omega)

private theorem good (i : Fin 67) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of an upper triangular `3 × 3` matrix and a dense `3 × 3` matrix has border rank at least 12. -/
theorem borderRank_ge (F : Type) [Field F] :
    12 ≤ borderRank (structuredProduct (R := F) .upper .dense 3 3 3) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 2) F (structuredProduct (R := ℤ) .upper .dense 3 3 3) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 67 ≤ (5 - 1).choose 2 * _ at h
  have hc : (5 - 1).choose 2 = 6 := by decide
  rw [hc] at h
  omega

/-- Over every field of characteristic zero, the product of an upper triangular `3 × 3` matrix and a dense `3 × 3` matrix has tensor rank at least 12. -/
theorem main (F : Type) [Field F] [CharZero F] :
    12 ≤ tensorRank (structuredProduct (R := F) .upper .dense 3 3 3) :=
  le_trans (by decide) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002772
