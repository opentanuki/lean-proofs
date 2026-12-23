import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the bracket of the nilpotent Lie algebra `L_{5,6}` has border rank at
least 5. A Koszul flattening of degree 1 of a projection of the second mode to dimension 3 has a
`9 × 9` minor with determinant `-2`, certified by its integral adjugate, which bounds the border rank
over every field of characteristic other than two. -/

namespace ClassifiedNilpotentLieAlgebras.R004212

open OpenTanuki

/-- The brackets `[x_i, x_j] = x_k` of `L_{5,6}` with `i < j`, as triples `(i, j, k)` of indices
counted from zero: `[x_1, x_2] = x_3`, `[x_1, x_3] = x_4`, `[x_1, x_4] = x_5`, `[x_2, x_3] = x_5`. -/
def brackets : List (ℕ × ℕ × ℕ) := [(0, 1, 2), (0, 2, 3), (0, 3, 4), (1, 2, 4)]

/-- The bracket tensor of `L_{5,6}` in the basis `x_1, …, x_5`, extended by antisymmetry. -/
def bracketTensor {R : Type*} [CommRing R] : Tensor 5 5 5 R := fun i j k =>
  if (i.val, j.val, k.val) ∈ brackets then 1
  else if (j.val, i.val, k.val) ∈ brackets then -1 else 0

/-- The bracket tensor over a ring is the cast of the bracket tensor over `ℤ`. -/
theorem bracketTensor_cast {R : Type*} [CommRing R] :
    (fun i j k => ((bracketTensor (R := ℤ) i j k : ℤ) : R)) = bracketTensor := by
  funext i j k
  simp only [bracketTensor]
  split_ifs <;> simp

private def projectionTable : List ℤ := [0,1,-1,0,0,-1,0,1,-1,0,-1,0,0,0,1]

private def projection : Matrix (Fin 3) (Fin 5) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 5 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,0,1,-1,0],[0,0,0,1,-1],[0,0,0,0,0]],[[0,0,0,0,-1],[0,0,1,0,1],[0,0,1,0,0]],[[0,0,0,0,-1],[0,0,0,1,0],[0,0,0,1,0]],[[0,0,0,0,0],[0,0,0,0,1],[0,0,0,0,1]],[[0,0,0,0,0],[0,0,0,0,0],[0,0,0,0,0]]]

private def projected : Tensor 5 3 5 ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapSecond projection (bracketTensor (R := ℤ)) = projected := by
  have h : ∀ i j o, Tensor.mapSecond projection (bracketTensor (R := ℤ)) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (ℕ × ℕ) := [(1,2),(1,3),(1,4),(2,2),(2,3),(2,4),(4,2),(4,3),(4,4)]

private def colTable : List (ℕ × ℕ) := [(3,0),(3,1),(3,2),(3,3),(5,0),(5,1),(6,0),(6,1),(6,2)]

private def rows (i : Fin 9) : Set.powersetCard (Fin 3) 1 × Fin 5 :=
  let x := rowTable.getD i.val (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 9) : Set.powersetCard (Fin 3) 2 × Fin 5 :=
  let x := colTable.getD i.val (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def adjugateTable : List (List ℤ) := [[-1,-1,0,2,1,1,1,1,1],[-1,1,0,2,1,-1,1,1,1],[1,-1,0,-2,-1,-1,-1,-1,-1],[0,-2,-2,0,0,2,0,0,0],[1,1,0,0,-1,-1,1,-1,-1],[-1,-1,0,-2,-1,1,-1,-1,-1],[0,0,0,2,2,0,2,2,0],[-1,-1,0,0,1,1,1,1,1],[1,1,0,-2,-3,-1,-1,-1,-1]]

private def adjugate : Matrix (Fin 9) (Fin 9) ℤ :=
  Matrix.of fun i j => (adjugateTable.getD i.val []).getD j.val 0

private theorem certificate :
    ((NaturalFlattening.koszulDegreeSecond.{0} 1).intMatrix projected).submatrix rows cols *
      adjugate = (-2 : ℤ) • 1 := by
  have key : ∀ w : Fin 9 × Fin 9, (((NaturalFlattening.koszulDegreeSecond.{0} 1).toFun projected).submatrix
      rows cols * adjugate) w.1 w.2 = ((-2 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ)) w.1 w.2 := by
    decide +kernel
  rw [NaturalFlattening.intMatrix_eq]
  funext i j
  exact key (i, j)

/-- Over every field of characteristic other than two, the bracket of `L_{5,6}` has border rank at
least 5. -/
theorem borderRank_ge (F : Type) [Field F] (h2 : (2 : F) ≠ 0) :
    5 ≤ borderRank (bracketTensor (R := F)) := by
  have h := (NaturalFlattening.koszulDegreeSecond.{0} 1).le_borderRank_of_int_mul_eq_smul_one
    (F := F) projected rows cols adjugate certificate (by push_cast; exact neg_ne_zero.mpr h2)
  rw [← projected_eq] at h
  have hcast : (fun i j o => ((Tensor.mapSecond projection (bracketTensor (R := ℤ)) i j o : ℤ) : F)) =
      Tensor.mapSecond (projection.map (Int.castRingHom F)) (fun i j o => ((bracketTensor (R := ℤ) i j o : ℤ) : F)) := by
    funext i j o
    simp [Tensor.mapSecond]
  rw [hcast, bracketTensor_cast] at h
  have hmono := borderRank_le_iff.mpr
    ((borderRankLE_borderRank (bracketTensor (R := F))).mapSecond (projection.map (Int.castRingHom F)))
  change 9 ≤ (3 - 1).choose 1 * _ at h
  have hc : (3 - 1).choose 1 = 2 := by decide
  rw [hc] at h
  omega

/-- Over the complex numbers, the bracket of `L_{5,6}` has border rank at least 5. -/
theorem main : 5 ≤ borderRank (bracketTensor (R := ℂ)) :=
  borderRank_ge ℂ two_ne_zero

end ClassifiedNilpotentLieAlgebras.R004212
