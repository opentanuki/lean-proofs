import Catalogue.Maps.ProductOfTwoDiagonalPlusSkewMatrices
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.StructuredMatrixProducts
import OpenTanuki.Catalogue.StructuredMatMul
import Mathlib.FieldTheory.Finite.Basic

/-! Over a field with two elements `-1 = 1`, so a diagonal-plus-skew matrix with given coordinates
is the symmetric matrix with the same coordinates, and the coordinate tensor of the product of two
diagonal-plus-skew `5 × 5` matrices is that of the product of two symmetric matrices. An integer
decomposition of that tensor with `59` terms bounds its tensor rank from above over every
commutative ring. -/

namespace StructuredMatrixProducts.R013572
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

/-- The structured product over a ring at given indices is the cast of the integer one. -/
theorem sp_apply_cast {F : Type} [CommRing F] (s t : MatrixShape) (n m p : ℕ) (a : Fin (s.dim n m))
    (b : Fin (t.dim m p)) (o : Fin (n * p)) :
    structuredProduct (R := F) s t n m p a b o = ((structuredProduct (R := ℤ) s t n m p a b o : ℤ) : F) := by
  simp [structuredProduct]

/-- A reindexed structured product that agrees with an integer tensor is its cast. -/
theorem sp_eq_int {F : Type} [CommRing F] (s t : MatrixShape) (n m p : ℕ) {N₁ N₂ : ℕ}
    (h₁ : s.dim n m = N₁) (h₂ : t.dim m p = N₂) (T : Tensor N₁ N₂ (n * p) ℤ)
    (h : ∀ a b o, structuredProduct (R := ℤ) s t n m p (Fin.cast h₁.symm a) (Fin.cast h₂.symm b) o =
      T a b o) :
    (fun a b o => structuredProduct (R := F) s t n m p (Fin.cast h₁.symm a) (Fin.cast h₂.symm b) o :
      Tensor N₁ N₂ (n * p) F) = fun a b o => (T a b o : F) := by
  funext a b o
  rw [sp_apply_cast, h]

namespace Cert

open OpenTanuki SparseDecomposition

private def part0 : List (Term 15 15 25 ℤ) := [
  ⟨[(0, 1), (1, 1), (2, -1), (3, 1), (4, 1)], [(0, 1), (1, -1), (2, 1), (3, 1), (4, 1)], [(0, 1)]⟩,
  ⟨[(6, 1), (7, -1)], [(2, 2), (3, 1), (5, 1), (6, -1), (7, -1), (8, -1), (10, -1)], [(0, -1), (1, -1), (5, 1), (6, 1)]⟩,
  ⟨[(2, 1), (6, 1)], [(1, 1), (2, -1), (6, 1), (9, -1)], [(0, 1), (1, 1), (10, 1), (11, 1)]⟩,
  ⟨[(4, 1), (8, 1), (11, -1), (13, -1), (14, 1)], [(4, 1), (8, -1), (11, 1), (13, 1), (14, 1)], [(0, 1), (4, -1), (6, 1), (9, 1), (14, -1), (19, -1), (20, -1), (21, -1), (24, -1)]⟩,
  ⟨[(8, 1)], [(1, 1), (4, -1), (5, -1), (6, 1), (7, 1), (8, 2), (11, -1), (13, -1), (14, -1)], [(6, 1), (21, -1)]⟩,
  ⟨[(1, 1), (3, 1), (4, -1), (5, 1), (6, 1), (8, 1), (13, 2)], [(1, 1), (7, -1)], [(0, -1), (1, -1), (5, 1), (6, 1)]⟩,
  ⟨[(4, 1), (6, -1), (7, 1), (13, -1)], [(1, 2), (7, -1), (8, -1)], [(0, -1), (1, -1), (5, 1), (6, 1)]⟩,
  ⟨[(2, 1), (3, 1), (6, 1), (7, 1), (9, -1), (11, 1), (12, 1), (13, -1)], [(10, 1)], [(13, -1), (17, 1)]⟩,
  ⟨[(1, 1), (4, 1), (5, 1), (6, -1), (7, 1), (8, 2), (11, -1), (13, 1), (14, 1)], [(8, 1)], [(6, 1), (9, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, -2), (3, 1), (4, 1), (6, -1), (9, 1), (10, -1), (11, -1)], [(2, 1)], [(0, -1), (2, 1)]⟩,
  ⟨[(4, 1), (13, -1)], [(3, 1), (13, -1)], [(0, 1), (3, -1), (20, -1), (23, 1)]⟩,
  ⟨[(4, 1), (14, -1)], [(8, 1), (14, -1)], [(5, 1), (9, -1), (20, -1), (24, 1)]⟩,
  ⟨[(4, 1)], [(0, 1), (1, -1), (2, 1), (3, 1), (8, 1), (11, -1), (13, -1), (14, -1)], [(0, -1), (20, 1)]⟩,
  ⟨[(2, 1)], [(0, 1), (1, -1), (2, 2), (3, 1), (4, 1), (6, -1), (9, 1), (10, 1), (11, 1)], [(0, 1), (10, 1)]⟩,
  ⟨[(2, 1), (6, 1), (9, -1), (10, -1), (11, 2)], [(2, 1), (6, -1), (9, 1), (11, 1)], [(0, -1), (2, 1), (6, -1), (7, -1), (10, -1), (11, -1), (12, 1), (22, 1)]⟩,
  ⟨[(0, 1), (1, 2), (2, -1), (3, 1), (4, 1), (5, 1), (6, -1), (7, 1), (8, 1)], [(1, 1)], [(0, 1), (1, 1)]⟩,
  ⟨[(7, 1), (10, 1)], [(6, 1), (10, -1)], [(6, -1), (7, -1), (16, 1), (17, 1)]⟩,
  ⟨[(3, 1), (12, -1)], [(7, 1), (12, -1)], [(0, 1), (1, 1), (6, -1), (8, -1), (15, -1), (18, 1)]⟩,
  ⟨[(2, 1), (6, 1), (9, -1), (10, -1), (11, 1), (13, 1)], [(10, 1), (11, 1)], [(17, 1), (22, 1)]⟩,
  ⟨[(3, 1), (7, 1), (10, 1), (12, 1), (13, -2)], [(3, 1), (7, -1), (12, 1), (13, 1)], [(1, -1), (3, -1), (5, 1), (6, 2), (8, 1), (15, -1), (16, -1), (18, -1), (23, -1)]⟩,
  ⟨[(7, 1), (12, 1)], [(3, 1), (7, -2), (12, 1)], [(0, -1), (1, -2), (3, -1), (5, 1), (6, 3), (8, 2), (16, -1), (18, -1)]⟩,
  ⟨[(3, 1), (13, -1)], [(4, 1), (13, -1)], [(0, 1), (4, -1), (15, -1), (19, 1)]⟩,
  ⟨[(4, 1), (8, 1), (10, 1), (11, -1), (13, -1), (14, 1)], [(11, 1), (13, -1)], [(14, -1), (19, 1)]⟩,
  ⟨[(4, 1), (8, 1), (13, -1), (14, 1)], [(4, 1), (8, -1), (11, 1), (14, 1)], [(0, -1), (4, 1), (6, -1), (9, -1), (14, 1), (20, 1), (21, 1), (24, 1)]⟩,
  ⟨[(3, 1), (4, 1), (7, 1), (8, 1), (10, 1), (11, -1), (12, 1), (13, -2), (14, 1)], [(13, 1)], [(19, 1), (23, 1)]⟩,
  ⟨[(3, 1), (7, 1)], [(1, 1), (3, -1), (7, 1), (12, -1)], [(5, -1), (6, -1), (15, 1), (16, 1)]⟩,
  ⟨[(2, 1), (11, -1)], [(4, 1), (11, 1)], [(0, -1), (4, 1), (10, -1), (14, 1)]⟩,
  ⟨[(1, 1), (3, 1), (5, 1), (6, -1), (7, 2), (8, 1), (10, -1), (12, 1), (13, 1)], [(7, 1)], [(0, -1), (1, -1), (5, 1), (6, 2), (8, 1)]⟩,
  ⟨[(7, 1)], [(1, 1), (3, -1), (5, -1), (6, 1), (7, 2), (8, 1), (10, -1), (12, -1), (13, -1)], [(0, -1), (1, -1), (5, 1), (6, 2), (16, -1)]⟩,
  ⟨[(1, 1)], [(0, 1), (1, -2), (2, 1), (3, 1), (4, 1), (5, 1), (6, -1), (7, -1), (8, -1)], [(0, -1), (5, 1)]⟩,
  ⟨[(1, 1), (2, 1), (5, 1), (7, 1), (8, 1), (9, -1), (10, 1), (11, 1)], [(6, 1)], [(6, 1), (7, 1)]⟩,
  ⟨[(3, 1)], [(0, 1), (1, -1), (2, 1), (4, 1), (7, 1), (10, -1), (12, -1), (13, -1)], [(0, -1), (15, 1)]⟩
]

private def part1 : List (Term 15 15 25 ℤ) := [
  ⟨[(3, 1), (10, -1)], [(2, 1), (10, -1)], [(0, 1), (2, -1), (15, -1), (17, 1)]⟩,
  ⟨[(4, 1), (11, -1)], [(2, 1), (11, -1)], [(0, 1), (2, -1), (20, -1), (22, 1)]⟩,
  ⟨[(4, 1), (8, 1)], [(1, 1), (4, -1), (8, 1), (14, -1)], [(5, -1), (6, -1), (20, 1), (21, 1)]⟩,
  ⟨[(6, 1), (10, 1)], [(7, 1), (10, 1)], [(0, -1), (1, -1), (5, 1), (6, 2), (8, 1), (11, 1), (13, 1)]⟩,
  ⟨[(1, 1), (3, 1), (7, -1), (12, -1)], [(3, 1), (7, -1)], [(1, -1), (3, -1), (6, 1), (8, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, -1), (3, 1), (8, -1), (11, 1), (13, -1), (14, -1)], [(4, 1)], [(0, -1), (4, 1)]⟩,
  ⟨[(2, 1), (6, 1), (9, -1), (10, -1), (11, 1)], [(2, 1), (6, -1), (9, 1), (10, 1), (11, 1)], [(0, 1), (2, -1), (6, 1), (7, 1), (10, 1), (11, 1), (12, -1), (17, -1), (22, -1)]⟩,
  ⟨[(6, 1), (9, 1)], [(2, 1), (9, 1)], [(1, 1), (2, 1), (11, 1), (12, 1)]⟩,
  ⟨[(0, 1), (1, 1), (2, -1), (4, 1), (7, -1), (10, 1), (12, -1), (13, -1)], [(3, 1)], [(0, -1), (3, 1)]⟩,
  ⟨[(6, 1)], [(1, 1), (2, 1), (5, -1), (7, 1), (8, 1), (9, 1), (10, 1), (11, 1)], [(6, -1), (11, -1)]⟩,
  ⟨[(2, 1), (9, -1)], [(2, 2), (6, -1), (9, 1)], [(0, -1), (1, 1), (2, 2), (6, -1), (7, -1), (10, -1), (12, 1)]⟩,
  ⟨[(6, 1), (11, 1)], [(8, 1), (11, 1)], [(6, 1), (9, 1), (11, 1), (14, 1)]⟩,
  ⟨[(3, 1), (7, 1), (10, 1), (12, 1), (13, -1)], [(3, 1), (7, -1), (10, 1), (12, 1), (13, 1)], [(1, 1), (3, 1), (5, -1), (6, -2), (8, -1), (13, 1), (15, 1), (16, 1), (18, 1), (23, 1)]⟩,
  ⟨[(3, 1), (7, 1), (12, 1), (13, -1)], [(3, 1), (7, -1), (10, -1), (12, 1)], [(1, 1), (3, 1), (5, -1), (6, -2), (8, -1), (13, -1), (15, 1), (16, 1), (18, 1)]⟩,
  ⟨[(1, 1), (6, 1), (7, -2)], [(1, 1), (2, -1), (3, -1), (5, -1), (6, 1), (7, 1)], [(0, -1), (1, -1), (5, 1), (6, 1)]⟩,
  ⟨[(1, 1), (4, 1), (8, -1), (14, -1)], [(4, 1), (8, -1)], [(0, 1), (4, -1), (5, -1), (9, 1)]⟩,
  ⟨[(7, 1), (13, 1)], [(8, 1), (13, -1)], [(0, 1), (1, 1), (5, -1), (6, -2), (9, -1), (16, 1), (19, 1)]⟩,
  ⟨[(2, 1), (6, 1), (9, -1), (11, 1)], [(2, 1), (6, -1), (9, 1), (10, -1)], [(0, 1), (2, -1), (6, 1), (7, 1), (10, 1), (11, 1), (12, -1), (17, 1)]⟩,
  ⟨[(2, 1), (10, -1)], [(3, 1), (10, 1)], [(0, -1), (3, 1), (10, -1), (13, 1)]⟩,
  ⟨[(4, 1), (8, 1), (11, -1), (14, 1)], [(4, 1), (8, -1), (13, 1), (14, 1)], [(0, -1), (4, 1), (6, -1), (9, -1), (19, 1), (20, 1), (21, 1), (24, 1)]⟩,
  ⟨[(8, 1), (11, 1)], [(6, 1), (11, -1)], [(6, -1), (7, -1), (21, 1), (22, 1)]⟩,
  ⟨[(8, 1), (14, 1)], [(4, 1), (8, -2), (14, 1)], [(0, 1), (4, -1), (5, -1), (6, 1), (9, 2), (21, -1), (24, -1)]⟩,
  ⟨[(1, 1), (5, 1), (6, -1), (7, 1), (8, 1)], [(1, 1), (5, -1), (6, 1), (7, 1), (8, 1)], [(6, -1)]⟩,
  ⟨[(2, 1), (4, -1), (6, 1), (8, -1), (9, -1), (10, -1), (11, 2), (13, 1), (14, -1)], [(11, 1)], [(14, -1), (22, -1)]⟩,
  ⟨[(8, 1), (13, 1)], [(7, 1), (13, -1)], [(6, -1), (8, -1), (21, 1), (23, 1)]⟩,
  ⟨[(1, 1), (2, 1), (6, -1), (9, -1)], [(2, 1), (6, -1)], [(1, -1), (2, -1), (6, 1), (7, 1)]⟩,
  ⟨[(3, 1), (7, 1), (10, 1), (11, -1), (12, 1), (13, -1)], [(10, 1), (13, 1)], [(13, -1), (23, -1)]⟩
]

/-- The terms of a decomposition of 1 times the product tensor over the integers. -/
def terms : List (Term 15 15 25 ℤ) := part0 ++ part1

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * Tensor.symmetricTimesSymmetric (R := ℤ) 5 i j o) = true := by
  decide +kernel

/-- Over every commutative ring, the product has tensor rank at most 59. -/
theorem rank_le (S : Type*) [CommRing S] : tensorRank (Tensor.symmetricTimesSymmetric (R := S) 5) ≤ 59 := by
  have h := StructuredMatMul.tensorRank_tensor_le_of_check 15 15
    (StructuredMatMul.Shape.symmetric.coeff 5) (StructuredMatMul.Shape.symmetric.coeff 5) 1 terms checked S
    (by simp only [Int.cast_one, isUnit_one])
  exact h

end Cert

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.bilinearBorderRank (Catalogue.productOfTwoDiagonalPlusSkewMatrices R 5) ≤ 59 := by
  have h2 := two_eq_zero R hcard
  rw [bilinearBorderRank_eq (Pi.basisFun R _) (Pi.basisFun R _) (Pi.basisFun R _),
    bilinearTensor_productOfTwoDiagonalPlusSkewMatrices]
  rw [canon_right h2 .diagSkew 5 (MatrixShape.dim_diagSkew 5),
    canon_left h2 .symmetric 5 (MatrixShape.dim_symmetric 5)]
  rw [sp_eq_int .symmetric .symmetric 5 5 5 (MatrixShape.dim_symmetric 5) (MatrixShape.dim_symmetric 5) (Tensor.symmetricTimesSymmetric (R := ℤ) 5)
    (by decide +kernel)]
  exact (borderRank_le_tensorRank _).trans ((StructuredMatMul.tensorRank_le_of_check _ 1 Cert.terms Cert.checked R
    (by simp only [Int.cast_one, isUnit_one])).trans (by decide))

end StructuredMatrixProducts.R013572