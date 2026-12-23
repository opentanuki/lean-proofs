import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Algebra.Field.ZMod

/-! Over every field of characteristic zero, the product of a symmetric `2 × 2` matrix and a dense `2 × 2` matrix has tensor rank 6. A Koszul flattening of degree 1 of a projection of the first mode to dimension 3 has a `11 × 11` minor with successive unit pivots, which bounds the border rank below over every field, and an explicit integer decomposition of length 6 bounds the tensor rank above. -/

namespace StructuredMatrixProducts.R002564

open OpenTanuki

private def projectionTable : List ℤ := [0,0,1,0,-1,-1,-1,-1,0]

private def projection : Matrix (Fin 3) (Fin (MatrixShape.dim .symmetric 2 2)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 3 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,0,0,0],[0,0,0,0],[0,0,1,0],[0,0,0,1]],[[0,0,-1,0],[0,0,0,-1],[-1,0,-1,0],[0,-1,0,-1]],[[-1,0,-1,0],[0,-1,0,-1],[-1,0,0,0],[0,-1,0,0]]]

private def projected : Tensor 3 (MatrixShape.dim .dense 2 2) (2 * 2) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapFirst projection (structuredProduct (R := ℤ) .symmetric .dense 2 2 2) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (structuredProduct (R := ℤ) .symmetric .dense 2 2 2) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(4,0),(2,0),(4,1),(2,1),(4,2),(2,2),(1,0),(1,2),(4,3),(2,3),(1,1)]]

private def colTable : List (List (ℕ × ℕ)) := [[(6,2),(6,0),(6,3),(6,1),(5,2),(3,2),(5,0),(3,0),(5,3),(3,3),(5,1)]]

private def rows (i : Fin 11) : Set.powersetCard (Fin 3) 1 × Fin (MatrixShape.dim .dense 2 2) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 11) : Set.powersetCard (Fin 3) 2 × Fin (2 * 2) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 11) : ℤ := (NaturalFlattening.koszulDegreeFirst 1).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true]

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

/-- Over every field, the product of a symmetric `2 × 2` matrix and a dense `2 × 2` matrix has border rank at least 6. -/
theorem borderRank_ge (F : Type) [Field F] :
    6 ≤ borderRank (structuredProduct (R := F) .symmetric .dense 2 2 2) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 1) F (structuredProduct (R := ℤ) .symmetric .dense 2 2 2) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 11 ≤ (3 - 1).choose 1 * _ at h
  have hc : (3 - 1).choose 1 = 2 := by decide
  rw [hc] at h
  omega

private def aTable : List (List ℤ) := [[0,1,0],[1,-1,0],[0,-1,1],[0,1,0],[1,-1,0],[0,-1,1]]

private def bTable : List (List ℤ) := [[1,0,1,0],[1,0,0,0],[0,0,1,0],[0,1,0,1],[0,1,0,0],[0,0,0,1]]

private def cTable : List (List ℤ) := [[1,0,1,0],[1,0,0,0],[0,0,1,0],[0,1,0,1],[0,1,0,0],[0,0,0,1]]

/-- A decomposition of length 6 with integer factors. -/
private def decomposition : Decomposition (structuredProduct (R := ℤ) .symmetric .dense 2 2 2) 6 where
  a t i := (aTable.getD t.val []).getD i.val 0
  b t j := (bTable.getD t.val []).getD j.val 0
  c t o := (cTable.getD t.val []).getD o.val 0
  coefficients := by decide +kernel

/-- Over every field, the product of a symmetric `2 × 2` matrix and a dense `2 × 2` matrix has tensor rank at most 6. -/
theorem tensorRank_le (F : Type) [Field F] : tensorRank (structuredProduct (R := F) .symmetric .dense 2 2 2) ≤ 6 := by
  have d := decomposition.map (Int.castRingHom F)
  rw [show (fun i j o => (Int.castRingHom F) ((structuredProduct (R := ℤ) .symmetric .dense 2 2 2) i j o)) = structuredProduct (R := F) .symmetric .dense 2 2 2 from
    structuredProduct_cast _ _ _ _ _] at d
  exact OpenTanuki.tensorRank_le d

/-- Over every field of characteristic zero, the product of a symmetric `2 × 2` matrix and a dense `2 × 2` matrix has tensor rank 6. -/
theorem main (F : Type) [Field F] [CharZero F] :
    tensorRank (structuredProduct (R := F) .symmetric .dense 2 2 2) = 6 :=
  le_antisymm (tensorRank_le F) ((borderRank_ge F).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R002564
