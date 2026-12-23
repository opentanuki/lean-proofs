import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the bracket of the free nilpotent Lie algebra `𝔣_{2,4}` of rank two and
class four has border rank at least 7. A Koszul flattening of degree 1 of a projection of the second mode to dimension 3 has a `13 × 13` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace FreeNilpotentLieAlgebras.R004241

open OpenTanuki

/-- The brackets `[b_i, b_j] = b_k` with `i < j` among the Hall basis elements
`b_1, …, b_8 = x, y, [x, y], [x, [x, y]], [y, [x, y]], [x, [x, [x, y]]], [y, [x, [x, y]]],
[y, [y, [x, y]]]` of `𝔣_{2,4}`, as triples `(i, j, k)` of indices counted from zero. The bracket
`[x, [y, [x, y]]] = [y, [x, [x, y]]]` follows from the Jacobi identity, and brackets of total degree
above four vanish. -/
def brackets : List (ℕ × ℕ × ℕ) :=
  [(0, 1, 2), (0, 2, 3), (1, 2, 4), (0, 3, 5), (1, 3, 6), (0, 4, 6), (1, 4, 7)]

/-- The bracket tensor of `𝔣_{2,4}` in the Hall basis, extended by antisymmetry. -/
def bracketTensor {R : Type*} [CommRing R] : Tensor 8 8 8 R := fun i j k =>
  if (i.val, j.val, k.val) ∈ brackets then 1
  else if (j.val, i.val, k.val) ∈ brackets then -1 else 0

/-- The bracket tensor over a ring is the cast of the bracket tensor over `ℤ`. -/
theorem bracketTensor_cast {R : Type*} [CommRing R] :
    (fun i j k => ((bracketTensor (R := ℤ) i j k : ℤ) : R)) = bracketTensor := by
  funext i j k
  simp only [bracketTensor]
  split_ifs <;> simp

private def projectionTable : List ℤ := [-1,0,-1,0,0,-1,-1,0,1,0,0,-1,1,0,-1,0,0,1,0,1,-1,0,1,1]

private def projection : Matrix (Fin 3) (Fin 8) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 8 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,0,0,-1,0,0,0,0],[0,0,0,0,0,-1,1,0],[0,0,1,0,0,1,-1,0]],[[0,0,1,0,-1,0,0,0],[0,0,-1,0,0,0,-1,1],[0,0,0,0,0,0,1,-1]],[[0,0,0,1,0,0,0,0],[0,0,0,-1,0,0,0,0],[0,0,0,0,-1,0,0,0]],[[0,0,0,0,0,1,0,0],[0,0,0,0,0,-1,0,0],[0,0,0,0,0,0,-1,0]],[[0,0,0,0,0,0,1,0],[0,0,0,0,0,0,-1,0],[0,0,0,0,0,0,0,-1]],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0]]]

private def projected : Tensor 8 3 8 ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapSecond projection (bracketTensor (R := ℤ)) = projected := by
  have h : ∀ i j o, Tensor.mapSecond projection (bracketTensor (R := ℤ)) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(1,3),(2,3),(4,4),(4,2),(1,4),(2,7),(1,2),(2,2),(4,3),(1,5),(4,6),(4,5),(1,6)]]

private def colTable : List (List (ℕ × ℕ)) := [[(3,2),(3,0),(5,1),(6,1),(5,2),(6,4),(5,0),(6,0),(6,2),(3,3),(5,4),(6,3),(3,4)]]

private def rows (i : Fin 13) : Set.powersetCard (Fin 3) 1 × Fin 8 :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 13) : Set.powersetCard (Fin 3) 2 × Fin 8 :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 13) : ℤ := (NaturalFlattening.koszulDegreeSecond 1).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 13) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 13, 0 ≤ i.val → i.val < 13 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 13) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 13) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the bracket of the free nilpotent Lie algebra `𝔣_{2,4}` has border rank at least 7. -/
theorem borderRank_ge (F : Type) [Field F] :
    7 ≤ borderRank (bracketTensor (R := F)) := by
  have h := NaturalFlattening.le_borderRank_of_mapSecond_sparse_pivots
    (NaturalFlattening.koszulDegreeSecond 1) F (bracketTensor (R := ℤ)) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [bracketTensor_cast] at h
  change 13 ≤ (3 - 1).choose 1 * _ at h
  have hc : (3 - 1).choose 1 = 2 := by decide
  rw [hc] at h
  omega

/-- Over the complex numbers, the bracket of `𝔣_{2,4}` has border rank at least 7. -/
theorem main : 7 ≤ borderRank (bracketTensor (R := ℂ)) :=
  borderRank_ge ℂ

end FreeNilpotentLieAlgebras.R004241
