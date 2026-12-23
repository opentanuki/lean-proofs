import OpenTanuki.Border.KoszulDegree
import OpenTanuki.Border.Transform
import OpenTanuki.Tensor.SparsePivot

/-! Products of structured matrices given in their independent coordinates. A shape of
`r × c` matrices lists the positions of its coordinates in row-major order, and each
coordinate has a basis matrix with entry `1` at its position and, for symmetric and
skew shapes, entry `1` or `-1` at the transposed position. The coordinate tensor of the
product `X Y` of a matrix `X` of one shape and a matrix `Y` of another, with the product
given by all its entries in row-major order, is `structuredProduct`. Successive unit
pivots in an integer minor of a natural flattening of a coordinate projection bound its
border rank below over every field. -/

namespace OpenTanuki

open Matrix

/-- The shapes of structured matrices with their coordinates. -/
inductive MatrixShape
  /-- All entries. -/
  | dense
  /-- Upper triangular matrices, with the entries on and above the diagonal. -/
  | upper
  /-- Lower triangular matrices, with the entries on and below the diagonal. -/
  | lower
  /-- Symmetric matrices, with the entries on and above the diagonal. -/
  | symmetric
  /-- Skew-symmetric matrices with zero diagonal, with the entries above the diagonal. -/
  | skew
  /-- Sums of a diagonal and a zero-diagonal skew-symmetric matrix, with the entries on and
  above the diagonal. -/
  | diagSkew
  deriving DecidableEq

namespace MatrixShape

/-- Whether the position `(i, j)` is a coordinate of the shape. -/
def IsCoordinate : MatrixShape → ℕ → ℕ → Bool
  | dense, _, _ => true
  | upper, i, j => i ≤ j
  | lower, i, j => j ≤ i
  | symmetric, i, j => i ≤ j
  | skew, i, j => i < j
  | diagSkew, i, j => i ≤ j

/-- The entry at the transposed position of an off-diagonal coordinate. -/
def reflection : MatrixShape → ℤ
  | symmetric => 1
  | skew => -1
  | diagSkew => -1
  | _ => 0

/-- The positions of the coordinates of `r × c` matrices of the shape, in row-major order. -/
def positions (s : MatrixShape) (r c : ℕ) : List (Fin r × Fin c) :=
  ((List.finRange r).flatMap fun i => (List.finRange c).map fun j => (i, j)).filter
    fun x => s.IsCoordinate x.1.val x.2.val

/-- The number of coordinates of `r × c` matrices of the shape. -/
def dim (s : MatrixShape) (r c : ℕ) : ℕ := (s.positions r c).length

/-- The entry `(i, j)` of the basis matrix of the coordinate `a`. -/
def entry (s : MatrixShape) (r c : ℕ) (a : Fin (s.dim r c)) (i : Fin r) (j : Fin c) : ℤ :=
  let x := (s.positions r c).get a
  if i.val = x.1.val ∧ j.val = x.2.val then 1
  else if j.val = x.1.val ∧ i.val = x.2.val then s.reflection else 0

end MatrixShape

variable {R : Type*} [CommRing R]

/-- The coordinate tensor of the product of an `n × m` matrix of shape `s` and an `m × p`
matrix of shape `t`, both in their coordinates, with the `n × p` product in row-major order. -/
def structuredProduct (s t : MatrixShape) (n m p : ℕ) :
    Tensor (s.dim n m) (t.dim m p) (n * p) R := fun a b o =>
  ∑ j : Fin m, (s.entry n m a (finProdFinEquiv.symm o).1 j : R) *
    (t.entry m p b j (finProdFinEquiv.symm o).2 : R)

/-- The structured product over a ring is the cast of the structured product over `ℤ`. -/
theorem structuredProduct_cast (s t : MatrixShape) (n m p : ℕ) :
    (fun a b o => ((structuredProduct s t n m p a b o : ℤ) : R)) = structuredProduct s t n m p := by
  funext a b o
  simp [structuredProduct]

/-- The `d`-element subset of `Fin m` with the bits of `mask` as indicator, or the first `d`
elements when `mask` does not have exactly `d` bits below `m`. -/
def maskSubset {m d : ℕ} (hd : d ≤ m) (mask : ℕ) : Set.powersetCard (Fin m) d :=
  if h : (Finset.univ.filter fun j : Fin m => mask.testBit j.val).card = d then
    ⟨_, Set.powersetCard.mem_iff.mpr h⟩
  else ⟨Finset.univ.map (Fin.castLEEmb hd), by simp [Set.powersetCard.mem_iff]⟩

/-- The element `x mod n` of `Fin n`. -/
def finMod {n : ℕ} (hn : 0 < n) (x : ℕ) : Fin n := ⟨x % n, Nat.mod_lt x hn⟩

namespace NaturalFlattening

variable {m n k m' n' k' : ℕ} {ι κ : Type} [Fintype ι] [Fintype κ] {s q : ℕ}

/-- Successive unit pivots in the integer matrix of a natural flattening bound the border rank
of the tensor with cast coefficients over every field. -/
theorem le_borderRank_of_int_sparse_pivots (Φ : NaturalFlattening.{0} m n k ι κ s)
    (F : Type) [Field F] (T : Tensor m n k ℤ) (rows : Fin q → ι) (cols : Fin q → κ)
    (hunit : ∀ i, Φ.toFun T (rows i) (cols i) = 1 ∨ Φ.toFun T (rows i) (cols i) = -1)
    (hz : ∀ i, (∀ j, i < j → Φ.toFun T (rows i) (cols j) = 0) ∨
      (∀ j, i < j → Φ.toFun T (rows j) (cols i) = 0)) :
    q ≤ s * borderRank (fun i j o => (T i j o : F)) := by
  apply Φ.le_borderRank_of_det_ne_zero _ rows cols
  rw [← Φ.cast_intMatrix, Φ.intMatrix_eq, det_eq_prod_diagonal_of_sparse_pivots]
  · refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    change ((Φ.toFun T (rows i) (cols i) : ℤ) : F) ≠ 0
    rcases hunit i with h | h <;> simp [h]
  · intro i
    exact (hz i).imp (fun hi j hj => by simp [Matrix.submatrix_apply, Matrix.map_apply, hi j hj])
      (fun hi j hj => by simp [Matrix.submatrix_apply, Matrix.map_apply, hi j hj])

/-- Unit pivots for a natural flattening of a projection in the first mode bound the border rank
of the tensor over every field. -/
theorem le_borderRank_of_mapFirst_sparse_pivots (Φ : NaturalFlattening.{0} m' n k ι κ s)
    (F : Type) [Field F] (T : Tensor m n k ℤ) (P : Matrix (Fin m') (Fin m) ℤ)
    (rows : Fin q → ι) (cols : Fin q → κ)
    (hunit : ∀ i, Φ.toFun (T.mapFirst P) (rows i) (cols i) = 1 ∨
      Φ.toFun (T.mapFirst P) (rows i) (cols i) = -1)
    (hz : ∀ i, (∀ j, i < j → Φ.toFun (T.mapFirst P) (rows i) (cols j) = 0) ∨
      (∀ j, i < j → Φ.toFun (T.mapFirst P) (rows j) (cols i) = 0)) :
    q ≤ s * borderRank (fun i j o => (T i j o : F)) := by
  have h := Φ.le_borderRank_of_int_sparse_pivots F _ rows cols hunit hz
  have hcast : (fun i j o => ((T.mapFirst P i j o : ℤ) : F)) =
      Tensor.mapFirst (P.map (Int.castRingHom F)) (fun i j o => (T i j o : F)) := by
    funext i j o
    simp [Tensor.mapFirst]
  rw [hcast] at h
  exact h.trans (Nat.mul_le_mul_left s
    (borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapFirst _)))

/-- Unit pivots for a natural flattening of a projection in the second mode bound the border
rank of the tensor over every field. -/
theorem le_borderRank_of_mapSecond_sparse_pivots (Φ : NaturalFlattening.{0} m n' k ι κ s)
    (F : Type) [Field F] (T : Tensor m n k ℤ) (P : Matrix (Fin n') (Fin n) ℤ)
    (rows : Fin q → ι) (cols : Fin q → κ)
    (hunit : ∀ i, Φ.toFun (T.mapSecond P) (rows i) (cols i) = 1 ∨
      Φ.toFun (T.mapSecond P) (rows i) (cols i) = -1)
    (hz : ∀ i, (∀ j, i < j → Φ.toFun (T.mapSecond P) (rows i) (cols j) = 0) ∨
      (∀ j, i < j → Φ.toFun (T.mapSecond P) (rows j) (cols i) = 0)) :
    q ≤ s * borderRank (fun i j o => (T i j o : F)) := by
  have h := Φ.le_borderRank_of_int_sparse_pivots F _ rows cols hunit hz
  have hcast : (fun i j o => ((T.mapSecond P i j o : ℤ) : F)) =
      Tensor.mapSecond (P.map (Int.castRingHom F)) (fun i j o => (T i j o : F)) := by
    funext i j o
    simp [Tensor.mapSecond]
  rw [hcast] at h
  exact h.trans (Nat.mul_le_mul_left s
    (borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapSecond _)))

/-- Unit pivots for a natural flattening of a projection in the third mode bound the border rank
of the tensor over every field. -/
theorem le_borderRank_of_mapThird_sparse_pivots (Φ : NaturalFlattening.{0} m n k' ι κ s)
    (F : Type) [Field F] (T : Tensor m n k ℤ) (P : Matrix (Fin k') (Fin k) ℤ)
    (rows : Fin q → ι) (cols : Fin q → κ)
    (hunit : ∀ i, Φ.toFun (T.mapThird P) (rows i) (cols i) = 1 ∨
      Φ.toFun (T.mapThird P) (rows i) (cols i) = -1)
    (hz : ∀ i, (∀ j, i < j → Φ.toFun (T.mapThird P) (rows i) (cols j) = 0) ∨
      (∀ j, i < j → Φ.toFun (T.mapThird P) (rows j) (cols i) = 0)) :
    q ≤ s * borderRank (fun i j o => (T i j o : F)) := by
  have h := Φ.le_borderRank_of_int_sparse_pivots F _ rows cols hunit hz
  have hcast : (fun i j o => ((T.mapThird P i j o : ℤ) : F)) =
      Tensor.mapThird (P.map (Int.castRingHom F)) (fun i j o => (T i j o : F)) := by
    funext i j o
    simp [Tensor.mapThird]
  rw [hcast] at h
  exact h.trans (Nat.mul_le_mul_left s
    (borderRank_le_iff.mpr ((borderRankLE_borderRank _).mapThird _)))

end NaturalFlattening

end OpenTanuki
