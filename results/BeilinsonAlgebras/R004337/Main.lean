import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the Beilinson algebra `B(2, 2)` has border rank at
least 12. A Koszul flattening of degree 1 of a projection of the first mode to dimension 3 has a `23 × 23` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace BeilinsonAlgebras.R004337

open OpenTanuki

/-- The basis of `B(2, 2)`: a path from `i` to `j ≥ i` is the monomial `x_1^e x_2^(j - i - e)`, written
`(i, j, e)`, ordered by `(i, j)` and then by decreasing exponent of `x_1`. -/
def basis : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 0), (0, 1, 1), (0, 1, 0), (0, 2, 2), (0, 2, 1), (0, 2, 0), (1, 1, 0), (1, 2, 1), (1, 2, 0),
    (2, 2, 0)]

/-- The multiplication tensor of `B(2, 2)`: the product of a path from `i` to `j` with a path from
`j` to `k` is the path from `i` to `k` given by the product of the monomials, and other products of
basis elements vanish. -/
def productTensor {R : Type*} [CommRing R] : Tensor 10 10 10 R := fun a b c =>
  let x := basis.getD a.val (0, 0, 0)
  let y := basis.getD b.val (0, 0, 0)
  if x.2.1 = y.1 ∧ basis.getD c.val (0, 0, 0) = (x.1, y.2.1, x.2.2 + y.2.2) then 1 else 0

/-- The product tensor over a ring is the cast of the product tensor over `ℤ`. -/
theorem productTensor_cast {R : Type*} [CommRing R] :
    (fun a b c => ((productTensor (R := ℤ) a b c : ℤ) : R)) = productTensor := by
  funext a b c
  simp only [productTensor]
  split_ifs <;> simp

private def projectionTable : List ℤ := [0,0,1,0,-1,-1,-1,-1,0,0,-1,0,-1,-1,0,-1,1,0,0,1,0,0,0,0,-1,0,-1,0,0,-1]

private def projection : Matrix (Fin 3) (Fin 10) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 10 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,1,0,0,0,-1,0,0,0],[0,0,0,0,1,0,0,-1,0,0],[0,0,0,0,0,1,0,0,-1,0],[0,0,0,0,-1,-1,0,-1,0,0]],[[-1,0,0,0,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,0,0,0],[0,0,0,-1,0,0,0,0,0,0],[0,0,0,0,-1,0,0,0,0,0],[0,0,0,0,0,-1,0,0,0,0],[0,0,-1,0,0,0,1,0,0,0],[0,0,0,0,-1,0,0,1,0,0],[0,0,0,0,0,-1,0,0,1,0],[0,0,0,-1,0,-1,0,0,0,1]],[[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,-1,0,0,0],[0,0,0,0,0,0,0,-1,0,0],[0,0,0,0,0,0,0,0,-1,0],[0,0,0,0,-1,0,0,0,0,-1]]]

private def projected : Tensor 3 10 10 ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapFirst projection (productTensor (R := ℤ)) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (productTensor (R := ℤ)) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(1,0),(4,0),(1,1),(4,1),(1,2),(4,2),(1,3),(4,3),(1,4),(4,4),(1,5),(4,5),(4,6),(1,6),(2,6),(1,9)],[(2,7),(1,7),(4,7),(2,9),(4,9),(2,8),(4,8)]]

private def colTable : List (List (ℕ × ℕ)) := [[(3,0),(6,0),(3,1),(6,1),(3,2),(6,2),(3,3),(6,3),(3,4),(6,4),(3,5),(6,5),(5,2),(5,6),(3,6),(3,9)],[(6,7),(5,7),(5,4),(6,9),(5,5),(6,8),(5,8)]]

private def rows (i : Fin 23) : Set.powersetCard (Fin 3) 1 × Fin 10 :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 23) : Set.powersetCard (Fin 3) 2 × Fin 10 :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 23) : ℤ := (NaturalFlattening.koszulDegreeFirst 1).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,true,true,true,false,false,true,false,true,true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 23) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 23, 0 ≤ i.val → i.val < 23 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 23) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 23) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, multiplication in the Beilinson algebra `B(2, 2)` has border rank at least 12. -/
theorem borderRank_ge (F : Type) [Field F] :
    12 ≤ borderRank (productTensor (R := F)) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 1) F (productTensor (R := ℤ)) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [productTensor_cast] at h
  change 23 ≤ (3 - 1).choose 1 * _ at h
  have hc : (3 - 1).choose 1 = 2 := by decide
  rw [hc] at h
  omega

/-- Over the complex numbers, multiplication in `B(2, 2)` has border rank at least 12. -/
theorem main : 12 ≤ borderRank (productTensor (R := ℂ)) :=
  borderRank_ge ℂ

end BeilinsonAlgebras.R004337
