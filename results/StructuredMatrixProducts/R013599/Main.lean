import Catalogue.Maps.UpperTriangularTimesDiagonalPlusSkewMatrixMultiplication
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.FieldTheory.Finite.Basic

/-! Over a field with two elements `-1 = 1`, so a diagonal-plus-skew matrix with given coordinates
is the symmetric matrix with the same coordinates, and the coordinate tensor of the product of an
upper triangular and a diagonal-plus-skew `2 × 2` matrix is that of the product of an upper
triangular and a symmetric matrix. An integer minor with successive unit pivots of a natural
flattening of that tensor bounds its border rank from below over every field. An integer
decomposition of that tensor with `5` terms bounds its tensor rank from above over every commutative
ring. -/

namespace StructuredMatrixProducts.R013599
open OpenTanuki Catalogue

/-- In a field with two elements, `2 = 0`. -/
theorem two_eq_zero (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    (2 : R) = 0 := by
  have h := FiniteField.cast_card_eq_zero R
  rw [hcard] at h
  exact_mod_cast h

/-- Two shapes with the same positions of coordinates and reflection signs equal in `R` have the
same basis matrices over `R`. -/
theorem entry_congr {R : Type} [CommRing R] (s t : MatrixShape) (r c : ℕ)
    (hp : s.positions r c = t.positions r c) (hr : ((s.reflection : ℤ) : R) = t.reflection)
    (a : Fin (s.dim r c)) (i : Fin r) (j : Fin c) :
    ((s.entry r c a i j : ℤ) : R) =
      ((t.entry r c (Fin.cast (congrArg List.length hp) a) i j : ℤ) : R) := by
  have hx : (s.positions r c).get a = (t.positions r c).get (Fin.cast (congrArg List.length hp) a) :=
    List.get_of_eq hp a
  simp only [MatrixShape.entry, hx, apply_ite (Int.cast : ℤ → R), hr]
  rfl

/-- Diagonal-plus-skew and symmetric matrices have their coordinates at the same positions. -/
theorem positions_diagSkew (r c : ℕ) :
    MatrixShape.diagSkew.positions r c = MatrixShape.symmetric.positions r c := rfl

/-- In characteristic two the reflection signs `-1` and `1` agree. -/
theorem reflection_diagSkew {R : Type} [CommRing R] (h2 : (2 : R) = 0) :
    ((MatrixShape.diagSkew.reflection : ℤ) : R) = MatrixShape.symmetric.reflection := by
  simp only [MatrixShape.reflection, Int.reduceNeg, Int.cast_neg, Int.cast_one]
  linear_combination -h2

/-- Replacing the shape of the second factor by one with the same basis matrices over `R`. -/
theorem sp_right_congr {R : Type} [CommRing R] (s t t' : MatrixShape) (n m p : ℕ)
    (hp : t.positions m p = t'.positions m p) (hr : ((t.reflection : ℤ) : R) = t'.reflection)
    (a : Fin (s.dim n m)) (b : Fin (t.dim m p)) (o : Fin (n * p)) :
    structuredProduct (R := R) s t n m p a b o =
      structuredProduct (R := R) s t' n m p a (Fin.cast (congrArg List.length hp) b) o := by
  unfold structuredProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [entry_congr t t' m p hp hr]

/-- Replacing the shape of the first factor by one with the same basis matrices over `R`. -/
theorem sp_left_congr {R : Type} [CommRing R] (s s' t : MatrixShape) (n m p : ℕ)
    (hp : s.positions n m = s'.positions n m) (hr : ((s.reflection : ℤ) : R) = s'.reflection)
    (a : Fin (s.dim n m)) (b : Fin (t.dim m p)) (o : Fin (n * p)) :
    structuredProduct (R := R) s t n m p a b o =
      structuredProduct (R := R) s' t n m p (Fin.cast (congrArg List.length hp) a) b o := by
  unfold structuredProduct
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [entry_congr s s' n m hp hr]

/-- In characteristic two a diagonal-plus-skew second factor is a symmetric one. -/
theorem canon_right {R : Type} [CommRing R] (h2 : (2 : R) = 0) (s : MatrixShape) (n : ℕ)
    (hs : s.dim n n = n * (n + 1) / 2) :
    (fun i j o => structuredProduct (R := R) s .diagSkew n n n (Fin.cast hs.symm i)
        (Fin.cast (MatrixShape.dim_diagSkew n).symm j) o : Tensor _ _ _ R) =
      fun i j o => structuredProduct (R := R) s .symmetric n n n (Fin.cast hs.symm i)
        (Fin.cast (MatrixShape.dim_symmetric n).symm j) o := by
  funext i j o
  rw [sp_right_congr s .diagSkew .symmetric n n n (positions_diagSkew n n) (reflection_diagSkew h2)]
  rfl

/-- In characteristic two a diagonal-plus-skew first factor is a symmetric one. -/
theorem canon_left {R : Type} [CommRing R] (h2 : (2 : R) = 0) (t : MatrixShape) (n : ℕ)
    (ht : t.dim n n = n * (n + 1) / 2) :
    (fun i j o => structuredProduct (R := R) .diagSkew t n n n
        (Fin.cast (MatrixShape.dim_diagSkew n).symm i) (Fin.cast ht.symm j) o : Tensor _ _ _ R) =
      fun i j o => structuredProduct (R := R) .symmetric t n n n
        (Fin.cast (MatrixShape.dim_symmetric n).symm i) (Fin.cast ht.symm j) o := by
  funext i j o
  rw [sp_left_congr .diagSkew .symmetric t n n n (positions_diagSkew n n) (reflection_diagSkew h2)]
  rfl

/-- Reindexing the first two modes along equalities of their sizes keeps the border rank. -/
theorem borderRank_cast {F : Type} [Field F] {m m' n n' k : ℕ} (h1 : m = m') (h2 : n = n')
    (T : Tensor m n k F) :
    borderRank (fun a b o => T (Fin.cast h1.symm a) (Fin.cast h2.symm b) o : Tensor m' n' k F) =
      borderRank T := by
  subst h1 h2
  rfl

namespace Cert

open OpenTanuki SparseDecomposition

private def projectionTable : List ℤ := [-1,-1,0,-1,0,0,-1,1,-1]

private def projection : Matrix (Fin 3) (Fin (MatrixShape.dim .symmetric 2 2)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 3 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[-1,-1,0,0],[-1,0,0,0],[-1,1,0,0]],[[-1,0,0,0],[0,0,0,0],[1,-1,0,0]],[[0,0,-1,0],[0,0,0,0],[0,0,1,-1]]]

private def projected : Tensor (MatrixShape.dim .upper 2 2) 3 (2 * 2) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapSecond projection (structuredProduct (R := ℤ) .upper .symmetric 2 2 2) = projected := by
  have h : ∀ i j o, Tensor.mapSecond projection (structuredProduct (R := ℤ) .upper .symmetric 2 2 2) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(4,1),(1,1),(4,0),(1,0),(2,1),(2,0),(4,2),(2,3),(2,2)]]

private def colTable : List (List (ℕ × ℕ)) := [[(5,0),(5,1),(6,0),(3,0),(6,1),(3,1),(5,2),(6,2),(3,2)]]

private def rows (i : Fin 9) : Set.powersetCard (Fin 3) 1 × Fin (2 * 2) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 9) : Set.powersetCard (Fin 3) 2 × Fin (MatrixShape.dim .upper 2 2) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 9) : ℤ := (NaturalFlattening.koszulDegreeSecond 1).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true]

private abbrev GoodDir (i : Fin 9) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 9, 0 ≤ i.val → i.val < 9 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 9) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 9) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of an upper triangular `2 × 2` matrix and a symmetric `2 × 2` matrix has border rank at least 5. -/
theorem borderRank_ge (F : Type) [Field F] :
    5 ≤ borderRank (structuredProduct (R := F) .upper .symmetric 2 2 2) := by
  have h := NaturalFlattening.le_borderRank_of_mapSecond_sparse_pivots
    (NaturalFlattening.koszulDegreeSecond 1) F (structuredProduct (R := ℤ) .upper .symmetric 2 2 2) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 9 ≤ (3 - 1).choose 1 * _ at h
  have hc : (3 - 1).choose 1 = 2 := by decide
  rw [hc] at h
  omega

private def aTable : List (List ℤ) := [[1,1,0],[1,0,0],[0,1,0],[0,0,1],[0,0,1]]

private def bTable : List (List ℤ) := [[0,1,0],[1,-1,0],[0,-1,1],[0,1,0],[0,0,1]]

private def cTable : List (List ℤ) := [[1,1,0,0],[1,0,0,0],[0,1,0,0],[0,0,1,0],[0,0,0,1]]

/-- A decomposition of length 5 with integer factors. -/
private def decomposition : Decomposition (structuredProduct (R := ℤ) .upper .symmetric 2 2 2) 5 where
  a t i := (aTable.getD t.val []).getD i.val 0
  b t j := (bTable.getD t.val []).getD j.val 0
  c t o := (cTable.getD t.val []).getD o.val 0
  coefficients := by decide +kernel

/-- Over every field, the product of an upper triangular `2 × 2` matrix and a symmetric `2 × 2` matrix has tensor rank at most 5. -/
theorem tensorRank_le (F : Type) [Field F] : tensorRank (structuredProduct (R := F) .upper .symmetric 2 2 2) ≤ 5 := by
  have d := decomposition.map (Int.castRingHom F)
  rw [show (fun i j o => (Int.castRingHom F) ((structuredProduct (R := ℤ) .upper .symmetric 2 2 2) i j o)) = structuredProduct (R := F) .upper .symmetric 2 2 2 from
    structuredProduct_cast _ _ _ _ _] at d
  exact OpenTanuki.tensorRank_le d

end Cert

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.bilinearBorderRank (Catalogue.upperTriangularTimesDiagonalPlusSkewMatrixMultiplication R 2) = 5 := by
  have h2 := two_eq_zero R hcard
  rw [bilinearBorderRank_eq (Pi.basisFun R _) (Pi.basisFun R _) (Pi.basisFun R _),
    bilinearTensor_upperTriangularTimesDiagonalPlusSkewMatrixMultiplication]
  rw [canon_right h2 .upper 2 (MatrixShape.dim_upper 2)]
  rw [borderRank_cast (MatrixShape.dim_upper 2) (MatrixShape.dim_symmetric 2)]
  exact le_antisymm ((borderRank_le_tensorRank _).trans (Cert.tensorRank_le R))
    (Cert.borderRank_ge R)

end StructuredMatrixProducts.R013599