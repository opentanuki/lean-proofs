import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in `F Q / J²` for the Kronecker quiver, with two arrows from the first vertex to the second, has border rank at least 5. A Koszul flattening of degree 1 of a projection of the first mode to dimension 4 has a `13 × 13` minor with successive unit pivots, which bounds the border rank over every field. -/

namespace RadicalSquareZeroPathAlgebras.R004851

open OpenTanuki

/-- The multiplication tensor of `F Q / J²` for a quiver `Q` with `v` vertices and `a` arrows, the
arrow `α` going from `s α` to `t α`. The basis lists the trivial paths and then the arrows, paths are
read from left to right, and the nonzero products of basis elements are `e_i e_i = e_i`,
`e_{s α} α = α`, and `α e_{t α} = α`. -/
def pathTensor {R : Type*} [CommRing R] (v a : ℕ) (s t : Fin a → Fin v) :
    Tensor (v + a) (v + a) (v + a) R := fun x y z =>
  if hx : x.val < v then
    if hy : y.val < v then (if x = y ∧ z = x then 1 else 0)
    else if s ⟨y.val - v, by have := y.isLt; omega⟩ = ⟨x.val, hx⟩ ∧ z = y then 1 else 0
  else if hy : y.val < v then
    (if t ⟨x.val - v, by have := x.isLt; omega⟩ = ⟨y.val, hy⟩ ∧ z = x then 1 else 0)
  else 0

/-- The path tensor over a ring is the cast of the path tensor over `ℤ`. -/
theorem pathTensor_cast {R : Type*} [CommRing R] (v a : ℕ) (s t : Fin a → Fin v) :
    (fun x y z => ((pathTensor (R := ℤ) v a s t x y z : ℤ) : R)) = pathTensor v a s t := by
  funext x y z
  simp only [pathTensor]
  split_ifs <;> simp

private def projectionTable : List ℤ := [1,0,-1,0,0,1,0,1,-1,0,1,1,-1,-1,0,-1]

private def projection : Matrix (Fin 4) (Fin (2 + 2)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 4 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[1,0,0,0],[0,0,-1,0],[0,0,1,0],[0,0,0,1]],[[0,0,0,0],[0,1,0,1],[0,0,0,0],[0,0,0,0]],[[-1,0,0,0],[0,0,1,1],[0,0,-1,0],[0,0,0,-1]],[[-1,0,0,0],[0,-1,0,-1],[0,0,-1,0],[0,0,0,-1]]]

private def projected : Tensor 4 (2 + 2) (2 + 2) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapFirst projection (pathTensor (R := ℤ) 2 2 ![0, 0] ![1, 1]) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (pathTensor (R := ℤ) 2 2 ![0, 0] ![1, 1]) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(2,0),(2,2),(2,1),(1,1),(2,3),(4,1),(8,1),(4,0),(8,0),(4,2),(8,2),(4,3),(8,3)]]

private def colTable : List (List (ℕ × ℕ)) := [[(3,0),(10,2),(3,2),(3,1),(3,3),(6,3),(10,3),(12,0),(9,0),(12,2),(9,2),(12,3),(9,3)]]

private def rows (i : Fin 13) : Set.powersetCard (Fin 4) 1 × Fin (2 + 2) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 13) : Set.powersetCard (Fin 4) 2 × Fin (2 + 2) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 13) : ℤ := (NaturalFlattening.koszulDegreeFirst 1).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,false,false,false,false,false,false,true,true,true,true,true,true]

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

/-- Over every field, multiplication in `F Q / J²` for the Kronecker quiver, with two arrows from the first vertex to the second has border rank at least 5. -/
theorem borderRank_ge (F : Type) [Field F] :
    5 ≤ borderRank (pathTensor (R := F) 2 2 ![0, 0] ![1, 1]) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 1) F (pathTensor (R := ℤ) 2 2 ![0, 0] ![1, 1]) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [pathTensor_cast] at h
  change 13 ≤ (4 - 1).choose 1 * _ at h
  have hc : (4 - 1).choose 1 = 3 := by decide
  rw [hc] at h
  omega

/-- Over the complex numbers, multiplication in `F Q / J²` for the Kronecker quiver, with two arrows from the first vertex to the second, has border rank at least
5. -/
theorem main : 5 ≤ borderRank (pathTensor (R := ℂ) 2 2 ![0, 0] ![1, 1]) :=
  borderRank_ge ℂ

end RadicalSquareZeroPathAlgebras.R004851
