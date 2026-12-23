import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Perm.Fin

/-! Over the complex numbers, multiplication in the conjugation quandle algebra of the symmetric
group `S_3` has border rank at least 7. A Koszul flattening of degree 1 of a projection of the second mode to dimension 4 has a `19 × 19` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace ConjugationQuandleAlgebras.R004371

open OpenTanuki

/-- The six elements of the symmetric group on three letters. -/
def elements : List (Equiv.Perm (Fin 3)) :=
  [1, Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 1 2, Equiv.swap 0 1 * Equiv.swap 1 2,
    Equiv.swap 1 2 * Equiv.swap 0 1]

/-- The list of elements has no repetition and contains every permutation. -/
theorem elements_nodup_and_complete :
    elements.Nodup ∧ ∀ g : Equiv.Perm (Fin 3), g ∈ elements := by
  decide

/-- The multiplication tensor of the conjugation quandle algebra of `S_3`, with basis `e_g` indexed by
`elements` and product `e_a e_b = e_{b⁻¹ a b}`. -/
def productTensor {R : Type*} [CommRing R] : Tensor 6 6 6 R := fun i j k =>
  if elements.getD k.val 1 =
      (elements.getD j.val 1)⁻¹ * elements.getD i.val 1 * elements.getD j.val 1 then 1 else 0

/-- The product tensor over a ring is the cast of the product tensor over `ℤ`. -/
theorem productTensor_cast {R : Type*} [CommRing R] :
    (fun i j k => ((productTensor (R := ℤ) i j k : ℤ) : R)) = productTensor := by
  funext i j k
  simp only [productTensor]
  split_ifs <;> simp

private def projectionTable : List ℤ := [1,0,0,0,0,0,0,0,0,-1,-1,-1,0,0,0,0,0,-1,1,-1,0,0,1,-1]

private def projection : Matrix (Fin 4) (Fin 6) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 6 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[1,0,0,0,0,0],[-3,0,0,0,0,0],[-1,0,0,0,0,0],[0,0,0,0,0,0]],[[0,1,0,0,0,0],[0,0,-2,-1,0,0],[0,0,0,-1,0,0],[0,0,1,-1,0,0]],[[0,0,1,0,0,0],[0,-2,0,-1,0,0],[0,-1,0,0,0,0],[0,-1,1,0,0,0]],[[0,0,0,1,0,0],[0,-1,-1,-1,0,0],[0,0,-1,0,0,0],[0,1,-2,1,0,0]],[[0,0,0,0,1,0],[0,0,0,0,-2,-1],[0,0,0,0,-1,0],[0,0,0,0,1,-1]],[[0,0,0,0,0,1],[0,0,0,0,-1,-2],[0,0,0,0,0,-1],[0,0,0,0,-1,1]]]

private def projected : Tensor 6 4 6 ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapSecond projection (productTensor (R := ℤ)) = projected := by
  have h : ∀ i j o, Tensor.mapSecond projection (productTensor (R := ℤ)) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(8,0),(2,0),(4,0),(1,3),(2,1),(8,1),(4,2),(1,1),(2,2),(8,2),(8,3),(2,3),(4,3),(1,4),(2,4),(8,4)],[(4,5),(2,5),(8,5)]]

private def colTable : List (List (ℕ × ℕ)) := [[(9,0),(6,0),(5,0),(5,1),(3,1),(9,1),(12,2),(5,2),(3,2),(9,2),(10,2),(10,1),(6,1),(5,4),(3,4),(9,4)],[(12,4),(3,5),(10,4)]]

private def rows (i : Fin 19) : Set.powersetCard (Fin 4) 1 × Fin 6 :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 19) : Set.powersetCard (Fin 4) 2 × Fin 6 :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 19) : ℤ := (NaturalFlattening.koszulDegreeSecond 1).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,false,false,false,false,false,false,false,false,false,true,false,false,false,true,false,true]

private abbrev GoodDir (i : Fin 19) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 19, 0 ≤ i.val → i.val < 19 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 19) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 19) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, multiplication in the conjugation quandle algebra of `S_3` has border rank at least 7. -/
theorem borderRank_ge (F : Type) [Field F] :
    7 ≤ borderRank (productTensor (R := F)) := by
  have h := NaturalFlattening.le_borderRank_of_mapSecond_sparse_pivots
    (NaturalFlattening.koszulDegreeSecond 1) F (productTensor (R := ℤ)) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [productTensor_cast] at h
  change 19 ≤ (4 - 1).choose 1 * _ at h
  have hc : (4 - 1).choose 1 = 3 := by decide
  rw [hc] at h
  omega

/-- Over the complex numbers, multiplication in the conjugation quandle algebra of `S_3` has border
rank at least 7. -/
theorem main : 7 ≤ borderRank (productTensor (R := ℂ)) :=
  borderRank_ge ℂ

end ConjugationQuandleAlgebras.R004371
