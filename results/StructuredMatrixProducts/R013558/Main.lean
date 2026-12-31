import Catalogue.Maps.ProductOfTwoDiagonalPlusSkewMatrices
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.FieldTheory.Finite.Basic

/-! Over a field with two elements `-1 = 1`, so a diagonal-plus-skew matrix with given coordinates
is the symmetric matrix with the same coordinates, and the coordinate tensor of the product of two
diagonal-plus-skew `3 × 3` matrices is that of the product of two symmetric matrices. An integer
minor with successive unit pivots of a natural flattening of that tensor bounds its border rank from
below over every field. -/

namespace StructuredMatrixProducts.R013558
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

private def projectionTable : List ℤ := [0,-1,0,0,0,-1,0,0,0,1,0,0,0,0,0,0,0,1,-1,-1,-1,-1,0,1,0,0,-1,0,1,-1]

private def projection : Matrix (Fin 5) (Fin (MatrixShape.dim .symmetric 3 3)) ℤ :=
  Matrix.of fun i a => projectionTable.getD (i.val * 6 + a.val) 0

private def projectedTable : List (List (List ℤ)) := [[[0,0,0,-1,0,0,0,0,0],[-1,0,0,0,-1,0,0,0,0],[0,0,0,0,0,-1,-1,0,0],[0,-1,0,0,0,0,0,0,0],[0,0,-1,0,0,0,0,-1,0],[0,0,0,0,0,0,0,0,-1]],[[0,0,0,0,0,0,0,0,0],[0,0,0,1,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,1,0,0,0,0],[0,0,0,0,0,1,0,0,0],[0,0,0,0,0,0,0,0,0]],[[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,1,0,0],[0,0,0,0,0,0,0,0,0],[0,0,0,0,0,0,0,1,0],[0,0,0,0,0,0,0,0,1]],[[-1,0,0,-1,0,0,-1,0,0],[-1,-1,0,-1,-1,0,0,-1,0],[-1,0,-1,0,0,-1,1,0,-1],[0,-1,0,0,-1,0,0,0,0],[0,-1,-1,0,0,-1,0,1,0],[0,0,-1,0,0,0,0,0,1]],[[0,0,0,0,0,0,-1,0,0],[0,0,0,0,0,0,1,-1,0],[-1,0,0,1,0,0,-1,0,-1],[0,0,0,0,0,0,0,1,0],[0,-1,0,0,1,0,0,-1,1],[0,0,-1,0,0,1,0,0,-1]]]

private def projected : Tensor 5 (MatrixShape.dim .symmetric 3 3) (3 * 3) ℤ := fun i j o =>
  ((projectedTable.getD i.val []).getD j.val []).getD o.val 0

private theorem projected_eq : Tensor.mapFirst projection (structuredProduct (R := ℤ) .symmetric .symmetric 3 3 3) = projected := by
  have h : ∀ i j o, Tensor.mapFirst projection (structuredProduct (R := ℤ) .symmetric .symmetric 3 3 3) i j o = projected i j o := by
    decide +kernel
  funext i j o
  exact h i j o

private def rowTable : List (List (ℕ × ℕ)) := [[(24,0),(9,0),(17,0),(6,1),(5,3),(6,3),(6,4),(12,3),(10,4),(18,4),(3,5),(6,2),(6,0),(6,5),(5,1),(5,4)],[(12,1),(20,1),(5,2),(5,0),(12,0),(20,0),(12,2),(20,2),(5,5),(12,4),(20,3),(20,4),(12,5),(20,5),(9,2),(10,2)],[(24,2),(17,2),(18,2),(17,4),(9,5),(9,4),(24,4),(17,5),(10,5),(18,5),(3,2),(3,4),(18,1),(18,0),(18,3),(17,1)],[(24,1),(17,3),(24,3),(3,0),(3,1),(10,1),(10,0)]]

private def colTable : List (List (ℕ × ℕ)) := [[(25,3),(25,6),(25,0),(7,0),(7,4),(7,1),(14,1),(14,4),(14,7),(22,7),(19,2),(22,0),(14,0),(14,2),(7,3),(13,1)],[(14,3),(21,4),(21,0),(13,0),(13,3),(21,3),(28,3),(28,0),(21,5),(13,2),(28,4),(28,1),(28,5),(28,2),(13,6),(14,6)],[(28,6),(21,6),(22,6),(19,5),(25,5),(13,7),(28,7),(25,2),(26,5),(26,2),(11,8),(11,2),(19,0),(26,0),(26,1),(19,3)],[(26,3),(19,4),(25,1),(11,6),(19,6),(11,0),(26,6)]]

private def rows (i : Fin 55) : Set.powersetCard (Fin 5) 2 × Fin (MatrixShape.dim .symmetric 3 3) :=
  let x := (rowTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private def cols (i : Fin 55) : Set.powersetCard (Fin 5) 3 × Fin (3 * 3) :=
  let x := (colTable.getD (i.val / 16) []).getD (i.val % 16) (0, 0)
  (maskSubset (by decide) x.1, finMod (by decide) x.2)

private noncomputable abbrev entry (i j : Fin 55) : ℤ := (NaturalFlattening.koszulDegreeFirst 2).toFun projected (rows i) (cols j)

private theorem unit : ∀ i, entry i i = 1 ∨ entry i i = -1 := by
  decide +kernel

private def dirTable : List Bool := [true,true,true,false,false,false,false,false,false,false,false,false,false,true,false,false,false,false,false,false,false,false,false,false,false,false,false,false,false,true,true,false,false,false,false,false,false,false,false,true,false,true,false,false,false,false,true,false,true,false,true,false,false,false,true]

private abbrev GoodDir (i : Fin 55) : Prop :=
  if dirTable.getD i.val true = true then ∀ j, i < j → entry i j = 0 else ∀ j, i < j → entry j i = 0

private theorem good0 : ∀ i : Fin 55, 0 ≤ i.val → i.val < 27 → GoodDir i := by
  decide +kernel

private theorem good1 : ∀ i : Fin 55, 27 ≤ i.val → i.val < 54 → GoodDir i := by
  decide +kernel

private theorem good2 : ∀ i : Fin 55, 54 ≤ i.val → i.val < 55 → GoodDir i := by
  decide +kernel

private theorem goodDir (i : Fin 55) : GoodDir i :=
  if h : i.val < 27 then good0 i (by omega) h else if h : i.val < 54 then good1 i (by omega) h else good2 i (by omega) (by omega)

private theorem good (i : Fin 55) :
    (∀ j, i < j → entry i j = 0) ∨ (∀ j, i < j → entry j i = 0) := by
  have h := goodDir i
  unfold GoodDir at h
  split at h
  · exact Or.inl h
  · exact Or.inr h

/-- Over every field, the product of two symmetric `3 × 3` matrices has border rank at least 10. -/
theorem borderRank_ge (F : Type) [Field F] :
    10 ≤ borderRank (structuredProduct (R := F) .symmetric .symmetric 3 3 3) := by
  have h := NaturalFlattening.le_borderRank_of_mapFirst_sparse_pivots
    (NaturalFlattening.koszulDegreeFirst 2) F (structuredProduct (R := ℤ) .symmetric .symmetric 3 3 3) projection rows cols
    (by rw [projected_eq]; exact unit) (by rw [projected_eq]; exact good)
  rw [structuredProduct_cast] at h
  change 55 ≤ (5 - 1).choose 2 * _ at h
  have hc : (5 - 1).choose 2 = 6 := by decide
  rw [hc] at h
  omega

end Cert

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    10 ≤ OpenTanuki.bilinearRank (Catalogue.productOfTwoDiagonalPlusSkewMatrices R 3) := by
  have h2 := two_eq_zero R hcard
  rw [bilinearRank_eq (Pi.basisFun R _) (Pi.basisFun R _) (Pi.basisFun R _),
    bilinearTensor_productOfTwoDiagonalPlusSkewMatrices]
  rw [canon_right h2 .diagSkew 3 (MatrixShape.dim_diagSkew 3),
    canon_left h2 .symmetric 3 (MatrixShape.dim_symmetric 3)]
  rw [tensorRank_cast (MatrixShape.dim_symmetric 3) (MatrixShape.dim_symmetric 3)]
  exact le_trans (by decide) ((Cert.borderRank_ge R).trans (borderRank_le_tensorRank _))

end StructuredMatrixProducts.R013558