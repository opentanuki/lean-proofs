import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the preprojective algebra `Π(A_3)` has border rank at
least 13. A Koszul flattening of degree 1 of a projection of the third mode to dimension 4 has a `37 × 37` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace PreprojectiveAlgebrasTypeA.R004270

open OpenTanuki

/-- The products `e_a e_b = e_c` of basis elements of `Π(A_3)` as triples `(a, b, c)`. The basis is
`e_1, e_2, e_3, a_1, a_2, a_1^*, a_2^*, a_1 a_2, a_2^* a_1^*, a_1^* a_1`, indexed from zero, with
`a_i : i → i + 1`, `a_i^* : i + 1 → i`, paths read from left to right, and
`a_1 a_1^* = 0`, `a_1^* a_1 = a_2 a_2^*`, `a_2^* a_2 = 0`. The idempotents act on the paths that
start or end at their vertex, and the remaining products of two arrows are the paths of length two;
every other product of basis elements vanishes. -/
def products : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (1, 1, 1), (2, 2, 2), (0, 3, 3), (3, 1, 3), (1, 4, 4), (4, 2, 4), (1, 5, 5), (5, 0, 5),
    (2, 6, 6), (6, 1, 6), (0, 7, 7), (7, 2, 7), (2, 8, 8), (8, 0, 8), (1, 9, 9), (9, 1, 9),
    (3, 4, 7), (6, 5, 8), (5, 3, 9), (4, 6, 9)]

/-- The multiplication tensor of the preprojective algebra `Π(A_3)`. -/
def productTensor {R : Type*} [CommRing R] : Tensor 10 10 10 R := fun a b c =>
  if (a.val, b.val, c.val) ∈ products then 1 else 0

/-- The product tensor over a ring is the cast of the product tensor over `ℤ`. -/
theorem productTensor_cast {R : Type*} [CommRing R] :
    (fun a b c => ((productTensor (R := ℤ) a b c : ℤ) : R)) = productTensor := by
  funext a b c
  simp only [productTensor]
  split_ifs <;> simp

private def projectionTable : List ℤ := [0,0,0,-1,0,0,-1,0,1,0,0,-1,0,-1,0,-1,1,-1,0,1,-1,1,0,0,0,1,0,1,-1,0,1,0,-1,1,-1,0,0,0,0,0]

private def projection : Matrix (Fin 4) (Fin 10) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 10 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,0,-1,1],[0,0,0,0],[0,0,0,0],[-1,-1,0,1],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,-1,1,0],[0,0,0,0],[0,0,0,0]],[[0,0,0,0],[0,-1,1,0],[0,0,0,0],[0,0,0,0],[0,0,0,-1],[0,-1,1,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,1,0,0]],[[0,0,0,0],[0,0,0,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0],[0,0,0,0],[-1,1,0,0],[0,0,0,0],[1,0,-1,0],[0,0,0,0]],[[0,0,0,0],[-1,-1,0,1],[0,0,0,0],[0,0,0,0],[0,-1,1,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,0,0,0],[0,0,0,0],[0,0,0,-1],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,1,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,-1,1,0],[0,0,0,0],[0,0,0,0],[0,1,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,0,0,0],[-1,1,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[1,0,-1,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,0,0,0],[0,0,0,0],[0,-1,1,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[[1,0,-1,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]],[[0,0,0,0],[0,1,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0],[0,0,0,0]]]

private def projected : Tensor 10 10 4 ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapThird projection (productTensor (R := ℤ)) = projected := by
  have h : ∀ i j o, Tensor.mapThird projection (productTensor (R := ℤ)) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(2,4),(2,5),(4,5),(4,7),(8,7),(4,4),(2,8),(4,8),(1,5),(1,9),(1,6),(4,9),(4,6),(8,9),(2,3),(4,3)],[(8,4),(4,0),(1,1),(2,6),(8,1),(8,6),(4,2),(8,2),(1,0),(8,8),(8,0),(8,5),(2,0),(1,7),(2,2),(1,2)],[(1,4),(4,1),(8,3),(1,3),(2,1)]]

private def colTable : List (List (ℕ × ℕ)) := [[(10,2),(6,0),(6,3),(6,2),(12,2),(6,6),(3,0),(5,0),(3,3),(3,1),(5,5),(6,1),(5,1),(10,1),(6,4),(12,1)],[(10,6),(5,3),(9,4),(3,5),(10,5),(12,5),(5,6),(9,6),(3,7),(9,0),(9,3),(12,0),(10,0),(3,2),(3,8),(5,8)],[(9,2),(6,9),(12,4),(9,1),(10,4)]]

private def rows (i : Fin 37) : Set.powersetCard (Fin 4) 1 × Fin 10 :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 37) : Set.powersetCard (Fin 4) 2 × Fin 10 :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 37) : ℤ := (NaturalFlattening.koszulDegreeThird 1).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,false,false,false,true,false,false,false,false,true,true,true,false,true,false,false,true,true]

private abbrev GoodDir (i : Fin 37) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 37, 0 ≤ i.val → i.val < 37 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 37) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 37) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, multiplication in the preprojective algebra `Π(A_3)` has border rank at least 13. -/
theorem borderRank_ge (F : Type) [Field F] :
    13 ≤ borderRank (productTensor (R := F)) := by
  have h := NaturalFlattening.le_borderRank_of_mapThird_sparse_pivots
    (NaturalFlattening.koszulDegreeThird 1) F (productTensor (R := ℤ)) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [productTensor_cast] at h
  change 37 ≤ (4 - 1).choose 1 * _ at h
  have hc : (4 - 1).choose 1 = 3 := by decide
  rw [hc] at h
  omega

/-- Over the complex numbers, multiplication in `Π(A_3)` has border rank at least 13. -/
theorem main : 13 ≤ borderRank (productTensor (R := ℂ)) :=
  borderRank_ge ℂ

end PreprojectiveAlgebrasTypeA.R004270
