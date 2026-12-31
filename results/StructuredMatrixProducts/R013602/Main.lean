import Catalogue.Maps.UpperTriangularTimesDiagonalPlusSkewMatrixMultiplication
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.FieldTheory.Finite.Basic

/-! Over a field with two elements `-1 = 1`, so a diagonal-plus-skew matrix with given coordinates
is the symmetric matrix with the same coordinates, and the coordinate tensor of the product of an
upper triangular and a diagonal-plus-skew `3 × 3` matrix is that of the product of an upper
triangular and a symmetric matrix. An integer minor with successive unit pivots of a natural
flattening of that tensor bounds its border rank from below over every field. -/

namespace StructuredMatrixProducts.R013602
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

/-- Reindexing the first two modes along equalities of their sizes keeps the tensor rank. -/
theorem tensorRank_cast {F : Type} [Field F] {m m' n n' k : ℕ} (h1 : m = m') (h2 : n = n')
    (T : Tensor m n k F) :
    tensorRank (fun a b o => T (Fin.cast h1.symm a) (Fin.cast h2.symm b) o : Tensor m' n' k F) =
      tensorRank T := by
  subst h1 h2
  rfl

namespace Cert

open OpenTanuki SparseDecomposition

private def projectionTable : List ℤ := [1,0,-1,0,-1,0,1,0,0,1,1,0,0,0,0,-1,0,0,1,0,0,1,1,1]

private def projection : Matrix (Fin 4) (Fin (MatrixShape.dim .symmetric 3 3)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 6 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[1,0,-1,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[1,0,0,0,0,0,0,0,0]],[[0,0,-1,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0],[0,-1,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0]],[[-1,-1,0,0,0,0,0,0,0],[0,1,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,1,1,0,0,0,0,0,0]],[[0,0,0,0,0,-1,0,0,0],[0,0,0,0,1,1,0,0,0],[0,0,0,0,-1,0,0,0,0],[0,0,0,0,1,1,0,0,0]],[[0,0,0,-1,-1,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,1,1,0,0,0]],[[0,0,0,0,0,0,-1,-1,0],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1,1]]]

private def projected : Tensor (MatrixShape.dim .upper 3 3) 4 (3 * 3) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapSecond projection (structuredProduct (R := ℤ) .upper .symmetric 3 3 3) = projected := by
  have h : ∀ i j o, Tensor.mapSecond projection (structuredProduct (R := ℤ) .upper .symmetric 3 3 3) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(2,3),(4,3),(8,3),(2,6),(4,6),(8,6),(2,7),(4,8),(4,7),(4,0),(4,2),(1,1),(4,1),(2,1),(8,1),(2,0)],[(8,0),(1,2),(2,2),(1,0),(8,2),(4,4),(4,5),(2,4),(1,4),(8,4),(2,5),(1,5)]]

private def colTable : List (List (ℕ × ℕ)) := [[(3,4),(5,4),(9,4),(3,5),(5,5),(9,5),(10,5),(12,5),(6,5),(6,0),(5,0),(5,1),(5,2),(6,1),(12,1),(3,2)],[(10,0),(9,2),(3,1),(3,0),(9,0),(6,4),(12,4),(6,3),(5,3),(12,3),(10,4),(3,3)]]

private def rows (i : Fin 28) : Set.powersetCard (Fin 4) 1 × Fin (3 * 3) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 28) : Set.powersetCard (Fin 4) 2 × Fin (MatrixShape.dim .upper 3 3) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 28) : ℤ := (NaturalFlattening.koszulDegreeSecond 1).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,true,true,true,true,true,true,false,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,true]

private abbrev GoodDir (i : Fin 28) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 28, 0 ≤ i.val → i.val < 28 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 28) : GoodDir i :=
  good0 i (by omega) (by omega)

private theorem good (i : Fin 28) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of an upper triangular `3 × 3` matrix and a symmetric `3 × 3` matrix has border rank at least 10. -/
theorem borderRank_ge (F : Type) [Field F] :
    10 ≤ borderRank (structuredProduct (R := F) .upper .symmetric 3 3 3) := by
  have h := NaturalFlattening.le_borderRank_of_mapSecond_sparse_pivots
    (NaturalFlattening.koszulDegreeSecond 1) F (structuredProduct (R := ℤ) .upper .symmetric 3 3 3) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 28 ≤ (4 - 1).choose 1 * _ at h
  have hc : (4 - 1).choose 1 = 3 := by decide
  rw [hc] at h
  omega

end Cert

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    10 ≤ OpenTanuki.bilinearRank (Catalogue.upperTriangularTimesDiagonalPlusSkewMatrixMultiplication R 3) := by
  have h2 := two_eq_zero R hcard
  rw [bilinearRank_eq (Pi.basisFun R _) (Pi.basisFun R _) (Pi.basisFun R _),
    bilinearTensor_upperTriangularTimesDiagonalPlusSkewMatrixMultiplication]
  rw [canon_right h2 .upper 3 (MatrixShape.dim_upper 3)]
  rw [tensorRank_cast (MatrixShape.dim_upper 3) (MatrixShape.dim_symmetric 3)]
  exact le_trans (by decide) ((Cert.borderRank_ge R).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R013602