import Catalogue.MatrixAlgebras
import OpenTanuki.Catalogue.StructuredMatrixProducts
import Mathlib.LinearAlgebra.Matrix.Bilinear

/-! Helpers shared by the definitions of the matrix records.

* `rowMajorPositions r c p` lists the positions of an `r × c` matrix at which a pattern `p` holds,
  in row-major order, and `positionEquiv p` indexes them; `patternCoords`, `patternMatrix`, and
  `patternEquivFun` pass between matrices supported on a pattern and their entries there, which
  gives the bases of algebras of triangular matrices.
* For the library's shapes of structured matrices, `MatrixShape.dim_upper` and its companions count
  the coordinates, `shapeMatrix s r c x` is the matrix of shape `s` with coordinates `x`, and
  `shapeMatrix_upper` and its companions identify it with the matrices `upperOfCoords`,
  `symmetricOfCoords`, `skewOfCoords`, `diagSkewOfCoords`, `lowerOfCoords`, and `denseOfCoords`
  described by their entries; `upperEntries` and `lowerEntries` list the entries on and above or on
  and below the diagonal, and `upperCoord`, `lowerCoord`, and `strictCoord` index them.
  `shapeProduct` is the bilinear map of the library's `structuredProduct`, with the coordinates of
  the factors indexed by the counts.
* `leadingMinor` and `borderedMinor` are the minors of the LU and LDL factorizations, and
  `card_twoBlock_pairs` counts the positions outside the lower left block of a square matrix.
* `matrixBasisOver b n` is the basis `b_k E_ij` of the `n × n` matrices over a module with basis
  `b`, ordered first by `k` and then by rows, and `quotientDeterminant` and `quotientInverse` give
  the determinant and the inverse of the generic matrix over a quotient `R[y]/(g)` in coordinates;
  `quotientInverseAt` is the formula of the inverse at a point, and `quotientInverseAt_eq` computes
  it from a product `XW = c • 1`.
* `eval_diagonalPolynomial_mul` computes the squaring polynomials at the coordinates of an element
  whose square is known.
* `sparseMatVecTensor` is the tensor of the product of a matrix with fixed support and a vector, and
  `bandPositions` lists the positions of a band. -/

namespace Catalogue

open OpenTanuki Finset Module

section Positions

/-- The positions `(i, j)` of an `r × c` matrix at which `p` holds, in row-major order. -/
def rowMajorPositions (r c : ℕ) (p : Fin r × Fin c → Bool) : List (Fin r × Fin c) :=
  ((List.finRange r).flatMap fun i => (List.finRange c).map fun j => (i, j)).filter p

/-- The list of all positions of an `r × c` matrix in row-major order has the position `(i, j)` at
place `c i + j`. -/
theorem rowMajor_eq_ofFn (r c : ℕ) :
    ((List.finRange r).flatMap fun i => (List.finRange c).map fun j => (i, j)) =
      List.ofFn fun a : Fin (r * c) => finProdFinEquiv.symm a := by
  rw [List.ofFn_mul, List.flatMap_def, List.ofFn_eq_map]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  rw [List.ofFn_eq_map]
  refine List.map_congr_left fun j _ => ?_
  refine (finProdFinEquiv.symm_apply_eq.mpr (Fin.ext ?_)).symm
  simp only [finProdFinEquiv_apply_val]
  rw [Nat.mul_comm, Nat.add_comm]

variable {r c : ℕ}

/-- The positions of a pattern are distinct. -/
theorem nodup_rowMajorPositions (p : Fin r × Fin c → Bool) : (rowMajorPositions r c p).Nodup := by
  rw [rowMajorPositions, rowMajor_eq_ofFn]
  exact (List.nodup_ofFn.mpr finProdFinEquiv.symm.injective).filter _

/-- A position is listed exactly when the pattern holds at it. -/
theorem mem_rowMajorPositions (p : Fin r × Fin c → Bool) (x : Fin r × Fin c) :
    x ∈ rowMajorPositions r c p ↔ p x = true := by
  rw [rowMajorPositions, rowMajor_eq_ofFn, List.mem_filter, List.mem_ofFn]
  exact ⟨fun h => h.2, fun h => ⟨⟨finProdFinEquiv x, by simp⟩, h⟩⟩

/-- The number of positions at which `p` holds. -/
theorem length_rowMajorPositions (p : Fin r × Fin c → Bool) :
    (rowMajorPositions r c p).length = (univ.filter fun x => p x = true).card := by
  rw [← List.toFinset_card_of_nodup (nodup_rowMajorPositions p)]
  congr 1
  ext x
  simp [mem_rowMajorPositions]

/-- The positions at which `p` holds, indexed by their place in row-major order. -/
def positionEquiv (p : Fin r × Fin c → Bool) :
    Fin (rowMajorPositions r c p).length ≃ {x : Fin r × Fin c // p x = true} :=
  ((nodup_rowMajorPositions p).getEquiv _).trans
    (Equiv.subtypeEquivRight fun x => mem_rowMajorPositions p x)

@[simp] theorem positionEquiv_apply_coe (p : Fin r × Fin c → Bool) (a) :
    (positionEquiv p a : Fin r × Fin c) = (rowMajorPositions r c p).get a := rfl

/-- The position with the index of a position is that position. -/
theorem get_positionEquiv_symm (p : Fin r × Fin c → Bool) (x : {x : Fin r × Fin c // p x = true}) :
    (rowMajorPositions r c p).get ((positionEquiv p).symm x) = x := by
  rw [← positionEquiv_apply_coe, Equiv.apply_symm_apply]

/-- All positions of a matrix, in row-major order. -/
theorem rowMajorPositions_true (r c : ℕ) :
    rowMajorPositions r c (fun _ => true) =
      List.ofFn fun a : Fin (r * c) => finProdFinEquiv.symm a := by
  rw [rowMajorPositions, List.filter_true, rowMajor_eq_ofFn]

end Positions

section Count

/-- There are `n (n + 1) / 2` pairs `i ≤ j` in `Fin n`. -/
theorem card_le_pairs (n : ℕ) :
    (univ.filter fun x : Fin n × Fin n => x.1 ≤ x.2).card = n * (n + 1) / 2 := by
  have h : (univ.filter fun x : Fin n × Fin n => x.1 ≤ x.2).card = ∑ i ∈ range (n + 1), i := by
    rw [card_filter, Fintype.sum_prod_type_right]
    simp only [← card_filter]
    simp only [Finset.filter_ge_eq_Iic, Fin.card_Iic]
    rw [Fin.sum_univ_eq_sum_range (fun j => j + 1), sum_range_succ', add_zero]
  have h2 := sum_range_id_mul_two (n + 1)
  rw [h, Nat.add_sub_cancel, Nat.mul_comm (n + 1)] at *
  omega

/-- There are `n (n - 1) / 2` pairs `i < j` in `Fin n`. -/
theorem card_lt_pairs (n : ℕ) :
    (univ.filter fun x : Fin n × Fin n => x.1 < x.2).card = n * (n - 1) / 2 := by
  have h : (univ.filter fun x : Fin n × Fin n => x.1 < x.2).card = ∑ i ∈ range n, i := by
    rw [card_filter, Fintype.sum_prod_type_right]
    simp only [← card_filter]
    simp only [Finset.filter_gt_eq_Iio, Fin.card_Iio]
    rw [Fin.sum_univ_eq_sum_range (fun j => j)]
  have h2 := sum_range_id_mul_two n
  rw [h]
  omega

/-- There are `a² + ab + b²` positions `(i, j)` of an `(a + b) × (a + b)` matrix with `i < a` or
`j ≥ a`, the positions outside its lower left `b × a` block. -/
theorem card_twoBlock_pairs (a b : ℕ) :
    (univ.filter fun x : Fin (a + b) × Fin (a + b) => (x.1 : ℕ) < a ∨ a ≤ (x.2 : ℕ)).card =
      a ^ 2 + a * b + b ^ 2 := by
  have h1 := card_filter_add_card_filter_not (s := univ)
    (fun x : Fin (a + b) × Fin (a + b) => (x.1 : ℕ) < a ∨ a ≤ (x.2 : ℕ))
  have hlt : (univ.filter fun i : Fin (a + b) => (i : ℕ) < a).card = a := by
    rw [Fin.card_filter_val_lt]
    omega
  have hge : (univ.filter fun i : Fin (a + b) => ¬((i : ℕ) < a)).card = b := by
    have h := card_filter_add_card_filter_not (s := univ)
      (fun i : Fin (a + b) => (i : ℕ) < a)
    rw [hlt, card_univ, Fintype.card_fin] at h
    omega
  have h2 : (univ.filter fun x : Fin (a + b) × Fin (a + b) =>
      ¬((x.1 : ℕ) < a ∨ a ≤ (x.2 : ℕ))).card = b * a := by
    have hp : (univ.filter fun x : Fin (a + b) × Fin (a + b) =>
        ¬((x.1 : ℕ) < a ∨ a ≤ (x.2 : ℕ))) =
        (univ.filter fun i : Fin (a + b) => ¬((i : ℕ) < a)) ×ˢ
          (univ.filter fun i : Fin (a + b) => (i : ℕ) < a) := by
      ext x
      simp [not_or]
    rw [hp, card_product, hge, hlt]
  rw [h2, card_univ, Fintype.card_prod, Fintype.card_fin] at h1
  have h3 : (a + b) * (a + b) = a ^ 2 + a * b + b ^ 2 + b * a := by ring
  omega

end Count

section Shapes

/-- The positions of the coordinates of a shape are the positions at which it has a coordinate, in
row-major order. -/
theorem MatrixShape.positions_eq (s : MatrixShape) (r c : ℕ) :
    s.positions r c = rowMajorPositions r c (fun x => s.IsCoordinate x.1 x.2) := rfl

/-- The number of coordinates of a shape is the number of positions at which it has one. -/
theorem MatrixShape.dim_eq_card (s : MatrixShape) (r c : ℕ) :
    s.dim r c = (univ.filter fun x : Fin r × Fin c => s.IsCoordinate x.1 x.2 = true).card :=
  length_rowMajorPositions _

/-- A dense `r × c` matrix has `r c` coordinates. -/
theorem MatrixShape.dim_dense (r c : ℕ) : MatrixShape.dense.dim r c = r * c := by
  rw [MatrixShape.dim_eq_card]
  simp [MatrixShape.IsCoordinate]

/-- An upper triangular `n × n` matrix has `n (n + 1) / 2` coordinates. -/
theorem MatrixShape.dim_upper (n : ℕ) : MatrixShape.upper.dim n n = n * (n + 1) / 2 := by
  rw [MatrixShape.dim_eq_card, ← card_le_pairs]
  congr 1

/-- A symmetric `n × n` matrix has `n (n + 1) / 2` coordinates. -/
theorem MatrixShape.dim_symmetric (n : ℕ) : MatrixShape.symmetric.dim n n = n * (n + 1) / 2 :=
  MatrixShape.dim_upper n

/-- A diagonal-plus-skew `n × n` matrix has `n (n + 1) / 2` coordinates. -/
theorem MatrixShape.dim_diagSkew (n : ℕ) : MatrixShape.diagSkew.dim n n = n * (n + 1) / 2 :=
  MatrixShape.dim_upper n

/-- A lower triangular `n × n` matrix has `n (n + 1) / 2` coordinates. -/
theorem MatrixShape.dim_lower (n : ℕ) : MatrixShape.lower.dim n n = n * (n + 1) / 2 := by
  rw [MatrixShape.dim_eq_card, ← card_le_pairs]
  refine Finset.card_equiv (Equiv.prodComm _ _) fun x => ?_
  simp [MatrixShape.IsCoordinate]

/-- A zero-diagonal skew-symmetric `n × n` matrix has `n (n - 1) / 2` coordinates. -/
theorem MatrixShape.dim_skew (n : ℕ) : MatrixShape.skew.dim n n = n * (n - 1) / 2 := by
  rw [MatrixShape.dim_eq_card, ← card_lt_pairs]
  congr 1

variable {A : Type*} [CommRing A]

/-- The `r × c` matrix of shape `s` with coordinates `x`, whose entry `(i, j)` is
`∑ a, e_a(i, j) x_a` for the basis matrices `e_a` of the shape. -/
def shapeMatrix (s : MatrixShape) (r c : ℕ) (x : Fin (s.dim r c) → A) :
    Matrix (Fin r) (Fin c) A :=
  Matrix.of fun i j => ∑ a, (s.entry r c a i j : A) * x a

/-- The bilinear map of `structuredProduct s t n m p` multiplies the matrices of shapes `s` and `t`
with the given coordinates. -/
theorem eval_structuredProduct (s t : MatrixShape) (n m p : ℕ) (x : Fin (s.dim n m) → A)
    (y : Fin (t.dim m p) → A) :
    (structuredProduct s t n m p : Tensor _ _ _ A).eval x y =
      vecOfMatrix (shapeMatrix s n m x * shapeMatrix t m p y) := by
  funext o
  simp only [Tensor.eval, structuredProduct, vecOfMatrix, shapeMatrix, Matrix.mul_apply,
    Matrix.of_apply, sum_mul, mul_sum]
  refine (sum_congr rfl fun a _ => sum_comm).trans ?_
  refine sum_comm.trans (sum_congr rfl fun j _ => sum_comm.trans ?_)
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

/-- A sum over the coordinates of a pattern picks out the coordinate at a position. -/
theorem sum_ite_get_eq {r c : ℕ} (p : Fin r × Fin c → Bool)
    (f : Fin (rowMajorPositions r c p).length → A) (y : Fin r × Fin c) :
    ∑ a, (if (rowMajorPositions r c p).get a = y then f a else 0) =
      if h : p y = true then f ((positionEquiv p).symm ⟨y, h⟩) else 0 := by
  split_ifs with h
  · rw [Fintype.sum_eq_single ((positionEquiv p).symm ⟨y, h⟩)]
    · rw [get_positionEquiv_symm, ite_eq_left_iff.mpr fun h => absurd rfl h]
    · intro a ha
      refine ite_eq_right_iff.mpr fun hy => ?_
      exfalso
      apply ha
      rw [Equiv.eq_symm_apply]
      exact Subtype.ext hy
  · refine Fintype.sum_eq_zero _ fun a => ite_eq_right_iff.mpr fun hy => absurd ?_ h
    rw [← hy, ← positionEquiv_apply_coe]
    exact (positionEquiv p a).2

private theorem entry_aux {n : ℕ} (i j : Fin n) (q : Fin n × Fin n) (e : ℤ) (v : A) :
    ((if i = q.1 ∧ j = q.2 then 1 else if j = q.1 ∧ i = q.2 then e else 0 : ℤ) : A) * v =
      (if q = (i, j) then v else 0) +
        if q = (j, i) then (if i = j then 0 else (e : A) * v) else 0 := by
  obtain ⟨u, w⟩ := q
  simp only [Prod.mk.injEq]
  by_cases h1 : i = u <;> by_cases h2 : j = w <;> by_cases h3 : j = u <;>
    by_cases h4 : i = w <;> simp_all [eq_comm]

/-- The entry `(i, j)` of a square matrix of shape `s`: the coordinate at `(i, j)`, plus the
reflection sign times the coordinate at `(j, i)` off the diagonal. -/
theorem shapeMatrix_apply (s : MatrixShape) (n : ℕ) (x : Fin (s.dim n n) → A) (i j : Fin n) :
    shapeMatrix s n n x i j =
      (if h : s.IsCoordinate i j = true then x ((positionEquiv _).symm ⟨(i, j), h⟩) else 0) +
        if h : s.IsCoordinate j i = true then
          (if i = j then 0 else (s.reflection : A) * x ((positionEquiv _).symm ⟨(j, i), h⟩))
        else 0 := by
  have he (a : Fin (s.dim n n)) : (s.entry n n a i j : A) * x a =
      (if (rowMajorPositions n n (fun x => s.IsCoordinate x.1 x.2)).get a = (i, j) then x a
        else 0) +
      if (rowMajorPositions n n (fun x => s.IsCoordinate x.1 x.2)).get a = (j, i) then
        (if i = j then 0 else (s.reflection : A) * x a) else 0 := by
    simp only [MatrixShape.entry, Fin.val_inj]
    exact entry_aux _ _ _ _ _
  simp only [shapeMatrix, Matrix.of_apply, he, sum_add_distrib]
  exact congrArg₂ (· + ·) (sum_ite_get_eq _ _ _)
    (sum_ite_get_eq _ (fun a => if i = j then 0 else (s.reflection : A) * x a) _)

end Shapes

section Coordinates

variable {A : Type*} [CommRing A]

/-- The index of the position `(i, j)`, `i ≤ j`, among the positions on and above the diagonal of an
`n × n` matrix in row-major order. -/
def upperCoord (n : ℕ) (i j : Fin n) (h : i ≤ j) : Fin (n * (n + 1) / 2) :=
  Fin.cast (MatrixShape.dim_upper n)
    ((positionEquiv fun x : Fin n × Fin n => MatrixShape.upper.IsCoordinate x.1 x.2).symm
      ⟨(i, j), by simpa [MatrixShape.IsCoordinate] using h⟩)

/-- The index of the position `(i, j)`, `j ≤ i`, among the positions on and below the diagonal of an
`n × n` matrix in row-major order. -/
def lowerCoord (n : ℕ) (i j : Fin n) (h : j ≤ i) : Fin (n * (n + 1) / 2) :=
  Fin.cast (MatrixShape.dim_lower n)
    ((positionEquiv fun x : Fin n × Fin n => MatrixShape.lower.IsCoordinate x.1 x.2).symm
      ⟨(i, j), by simpa [MatrixShape.IsCoordinate] using h⟩)

/-- The index of the position `(i, j)`, `i < j`, among the positions above the diagonal of an
`n × n` matrix in row-major order. -/
def strictCoord (n : ℕ) (i j : Fin n) (h : i < j) : Fin (n * (n - 1) / 2) :=
  Fin.cast (MatrixShape.dim_skew n)
    ((positionEquiv fun x : Fin n × Fin n => MatrixShape.skew.IsCoordinate x.1 x.2).symm
      ⟨(i, j), by simpa [MatrixShape.IsCoordinate] using h⟩)

/-- The `r × c` matrix with the entries `x` in row-major order. -/
def denseOfCoords (r c : ℕ) (x : Fin (r * c) → A) : Matrix (Fin r) (Fin c) A :=
  Matrix.of fun i j => x (finProdFinEquiv (i, j))

omit [CommRing A] in
/-- `denseOfCoords` undoes `vecOfMatrix`. -/
theorem denseOfCoords_vecOfMatrix (r c : ℕ) (M : Matrix (Fin r) (Fin c) A) :
    denseOfCoords r c (vecOfMatrix M) = M := by
  ext i j
  simp [denseOfCoords, vecOfMatrix]

omit [CommRing A] in
/-- `vecOfMatrix` undoes `denseOfCoords`. -/
theorem vecOfMatrix_denseOfCoords (r c : ℕ) (x : Fin (r * c) → A) :
    vecOfMatrix (denseOfCoords r c x) = x := by
  funext o
  simp only [denseOfCoords, vecOfMatrix, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

omit [CommRing A] in
/-- A vector is determined by the matrix with its entries in row-major order. -/
theorem denseOfCoords_injective (r c : ℕ) :
    Function.Injective (denseOfCoords r c : (Fin (r * c) → A) → Matrix (Fin r) (Fin c) A) :=
  fun x y h => by rw [← vecOfMatrix_denseOfCoords r c x, h, vecOfMatrix_denseOfCoords]

/-- `denseOfCoords r c` as a linear map. -/
def denseOfCoordsₗ (R : Type*) [CommRing R] (r c : ℕ) :
    (Fin (r * c) → R) →ₗ[R] Matrix (Fin r) (Fin c) R where
  toFun := denseOfCoords r c
  map_add' x y := by
    ext i j
    simp [denseOfCoords]
  map_smul' t x := by
    ext i j
    simp [denseOfCoords]

/-- `vecOfMatrix` as a linear map, listing the entries of an `r × c` matrix in row-major order. -/
def vecOfMatrixₗ (R : Type*) [CommRing R] (r c : ℕ) :
    Matrix (Fin r) (Fin c) R →ₗ[R] (Fin (r * c) → R) where
  toFun := vecOfMatrix
  map_add' M N := by
    funext o
    simp [vecOfMatrix]
  map_smul' t M := by
    funext o
    simp [vecOfMatrix]

/-- The upper triangular `n × n` matrix with the entries `x` on and above the diagonal in row-major
order. -/
def upperOfCoords (n : ℕ) (x : Fin (n * (n + 1) / 2) → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => if h : i ≤ j then x (upperCoord n i j h) else 0

/-- The lower triangular `n × n` matrix with the entries `x` on and below the diagonal in row-major
order. -/
def lowerOfCoords (n : ℕ) (x : Fin (n * (n + 1) / 2) → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => if h : j ≤ i then x (lowerCoord n i j h) else 0

/-- The symmetric `n × n` matrix with the entries `x` on and above the diagonal in row-major order.
-/
def symmetricOfCoords (n : ℕ) (x : Fin (n * (n + 1) / 2) → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => if h : i ≤ j then x (upperCoord n i j h) else
    x (upperCoord n j i (le_of_not_ge h))

/-- The skew-symmetric `n × n` matrix with zero diagonal and the entries `x` above the diagonal in
row-major order. -/
def skewOfCoords (n : ℕ) (x : Fin (n * (n - 1) / 2) → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => if h : i < j then x (strictCoord n i j h) else
    if h' : j < i then -x (strictCoord n j i h') else 0

/-- The sum of a diagonal and a zero-diagonal skew-symmetric `n × n` matrix with the entries `x` on
and above the diagonal in row-major order. -/
def diagSkewOfCoords (n : ℕ) (x : Fin (n * (n + 1) / 2) → A) : Matrix (Fin n) (Fin n) A :=
  Matrix.of fun i j => if h : i ≤ j then x (upperCoord n i j h) else
    -x (upperCoord n j i (le_of_not_ge h))

/-- The entries of an `n × n` matrix on and above the diagonal, in row-major order. -/
def upperEntries (n : ℕ) (M : Matrix (Fin n) (Fin n) A) : Fin (n * (n + 1) / 2) → A :=
  fun o => M ((MatrixShape.upper.positions n n).get (Fin.cast (MatrixShape.dim_upper n).symm o)).1
    ((MatrixShape.upper.positions n n).get (Fin.cast (MatrixShape.dim_upper n).symm o)).2

/-- The entries of an `n × n` matrix on and below the diagonal, in row-major order. -/
def lowerEntries (n : ℕ) (M : Matrix (Fin n) (Fin n) A) : Fin (n * (n + 1) / 2) → A :=
  fun o => M ((MatrixShape.lower.positions n n).get (Fin.cast (MatrixShape.dim_lower n).symm o)).1
    ((MatrixShape.lower.positions n n).get (Fin.cast (MatrixShape.dim_lower n).symm o)).2

/-- The leading principal minor `Δ_k`, the determinant of the upper left `k × k` submatrix of an
`n × n` matrix, for `k ≤ n`; `Δ_0 = 1`. -/
def leadingMinor {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (k : ℕ) (hk : k ≤ n) : A :=
  (M.submatrix (Fin.castLE hk) (Fin.castLE hk)).det

/-- For `k < n`, the determinant of the `(k + 1) × (k + 1)` submatrix of an `n × n` matrix `M` in
the rows `0, …, k - 1, r` and the columns `0, …, k - 1, c`, counted from `0`. -/
def borderedMinor {n : ℕ} (M : Matrix (Fin n) (Fin n) A) (k : ℕ) (r c : Fin n) : A :=
  (M.submatrix (fun t : Fin (k + 1) => if h : (t : ℕ) < k ∧ (t : ℕ) < n then ⟨t, h.2⟩ else r)
    (fun t : Fin (k + 1) => if h : (t : ℕ) < k ∧ (t : ℕ) < n then ⟨t, h.2⟩ else c)).det

omit [CommRing A] in
/-- The entry listed by `upperEntries` at the index of `(i, j)` is the entry `(i, j)`. -/
theorem upperEntries_upperCoord (n : ℕ) (M : Matrix (Fin n) (Fin n) A) (i j : Fin n)
    (h : i ≤ j) : upperEntries n M (upperCoord n i j h) = M i j := by
  have hg := get_positionEquiv_symm
    (fun x : Fin n × Fin n => MatrixShape.upper.IsCoordinate x.1 x.2)
    ⟨(i, j), by simpa [MatrixShape.IsCoordinate] using h⟩
  exact congrArg (fun q : Fin n × Fin n => M q.1 q.2) hg

omit [CommRing A] in
/-- The entry listed by `lowerEntries` at the index of `(i, j)` is the entry `(i, j)`. -/
theorem lowerEntries_lowerCoord (n : ℕ) (M : Matrix (Fin n) (Fin n) A) (i j : Fin n)
    (h : j ≤ i) : lowerEntries n M (lowerCoord n i j h) = M i j := by
  have hg := get_positionEquiv_symm
    (fun x : Fin n × Fin n => MatrixShape.lower.IsCoordinate x.1 x.2)
    ⟨(i, j), by simpa [MatrixShape.IsCoordinate] using h⟩
  exact congrArg (fun q : Fin n × Fin n => M q.1 q.2) hg

/-- Applying a ring homomorphism to the entries of `denseOfCoords r c x` applies it to `x`. -/
theorem denseOfCoords_map {B : Type*} [CommRing B] (f : A →+* B) (r c : ℕ) (x : Fin (r * c) → A) :
    (denseOfCoords r c x).map f = denseOfCoords r c (f ∘ x) := by
  ext i j
  simp [denseOfCoords]

/-- Applying a ring homomorphism to the entries of `upperOfCoords n x` applies it to `x`. -/
theorem upperOfCoords_map {B : Type*} [CommRing B] (f : A →+* B) (n : ℕ)
    (x : Fin (n * (n + 1) / 2) → A) : (upperOfCoords n x).map f = upperOfCoords n (f ∘ x) := by
  ext i j
  simp only [upperOfCoords, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- Applying a ring homomorphism to the entries of `lowerOfCoords n x` applies it to `x`. -/
theorem lowerOfCoords_map {B : Type*} [CommRing B] (f : A →+* B) (n : ℕ)
    (x : Fin (n * (n + 1) / 2) → A) : (lowerOfCoords n x).map f = lowerOfCoords n (f ∘ x) := by
  ext i j
  simp only [lowerOfCoords, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- Applying a ring homomorphism to the entries of `symmetricOfCoords n x` applies it to `x`. -/
theorem symmetricOfCoords_map {B : Type*} [CommRing B] (f : A →+* B) (n : ℕ)
    (x : Fin (n * (n + 1) / 2) → A) :
    (symmetricOfCoords n x).map f = symmetricOfCoords n (f ∘ x) := by
  ext i j
  simp only [symmetricOfCoords, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- Applying a ring homomorphism to the entries of `skewOfCoords n x` applies it to `x`. -/
theorem skewOfCoords_map {B : Type*} [CommRing B] (f : A →+* B) (n : ℕ)
    (x : Fin (n * (n - 1) / 2) → A) : (skewOfCoords n x).map f = skewOfCoords n (f ∘ x) := by
  ext i j
  simp only [skewOfCoords, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- Applying a ring homomorphism to the entries of `diagSkewOfCoords n x` applies it to `x`. -/
theorem diagSkewOfCoords_map {B : Type*} [CommRing B] (f : A →+* B) (n : ℕ)
    (x : Fin (n * (n + 1) / 2) → A) :
    (diagSkewOfCoords n x).map f = diagSkewOfCoords n (f ∘ x) := by
  ext i j
  simp only [diagSkewOfCoords, Matrix.map_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- A dense matrix with coordinates `x` has the entries `x` in row-major order. -/
theorem shapeMatrix_dense (r c : ℕ) (x : Fin (r * c) → A) :
    shapeMatrix .dense r c (x ∘ Fin.cast (MatrixShape.dim_dense r c)) = denseOfCoords r c x := by
  ext i j
  have he (a : Fin (MatrixShape.dense.dim r c)) : (MatrixShape.dense.entry r c a i j : A) *
      (x ∘ Fin.cast (MatrixShape.dim_dense r c)) a =
      if (MatrixShape.dense.positions r c).get a = (i, j) then
        x (Fin.cast (MatrixShape.dim_dense r c) a) else 0 := by
    simp only [MatrixShape.entry, MatrixShape.reflection, Fin.val_inj, Function.comp_apply]
    rcases (MatrixShape.dense.positions r c).get a with ⟨u, v⟩
    by_cases h1 : i = u <;> by_cases h2 : j = v <;> simp [h1, h2, eq_comm]
  have key : finProdFinEquiv.symm (Fin.cast (MatrixShape.dim_dense r c)
      ((positionEquiv fun x : Fin r × Fin c => MatrixShape.dense.IsCoordinate x.1 x.2).symm
        ⟨(i, j), rfl⟩)) = (i, j) := by
    have hg := get_positionEquiv_symm
      (fun x : Fin r × Fin c => MatrixShape.dense.IsCoordinate x.1 x.2) ⟨(i, j), rfl⟩
    have hl : rowMajorPositions r c
        (fun x : Fin r × Fin c => MatrixShape.dense.IsCoordinate x.1 x.2) =
        List.ofFn (fun a : Fin (r * c) => finProdFinEquiv.symm a) := rowMajorPositions_true r c
    rw [List.get_eq_getElem, List.getElem_of_eq hl, List.getElem_ofFn] at hg
    exact hg
  simp only [shapeMatrix, Matrix.of_apply, he, denseOfCoords]
  refine (sum_ite_get_eq (fun x : Fin r × Fin c => MatrixShape.dense.IsCoordinate x.1 x.2)
    (fun a => x (Fin.cast (MatrixShape.dim_dense r c) a)) (i, j)).trans ?_
  show x (Fin.cast _ ((positionEquiv _).symm ⟨(i, j), rfl⟩)) = _
  conv_rhs => rw [← key, Equiv.apply_symm_apply]
  rfl

/-- An upper triangular matrix with coordinates `x` has the entries `x` on and above the diagonal in
row-major order. -/
theorem shapeMatrix_upper (n : ℕ) (x : Fin (n * (n + 1) / 2) → A) :
    shapeMatrix .upper n n (x ∘ Fin.cast (MatrixShape.dim_upper n)) = upperOfCoords n x := by
  ext i j
  rw [shapeMatrix_apply]
  simp only [MatrixShape.IsCoordinate, MatrixShape.reflection, Int.cast_zero, zero_mul, ite_self,
    dite_eq_ite, add_zero, upperOfCoords, upperCoord, Matrix.of_apply]
  by_cases h : i ≤ j
  · have h' : decide ((i : ℕ) ≤ j) = true := by simpa using h
    simp only [h, h', ↓reduceDIte]
    rfl
  · have h' : decide ((i : ℕ) ≤ j) = false := by simpa using h
    simp only [h, h', ↓reduceDIte, Bool.false_eq_true]

/-- A lower triangular matrix with coordinates `x` has the entries `x` on and below the diagonal in
row-major order. -/
theorem shapeMatrix_lower (n : ℕ) (x : Fin (n * (n + 1) / 2) → A) :
    shapeMatrix .lower n n (x ∘ Fin.cast (MatrixShape.dim_lower n)) = lowerOfCoords n x := by
  ext i j
  rw [shapeMatrix_apply]
  simp only [MatrixShape.IsCoordinate, MatrixShape.reflection, Int.cast_zero, zero_mul, ite_self,
    dite_eq_ite, add_zero, lowerOfCoords, lowerCoord, Matrix.of_apply]
  by_cases h : j ≤ i
  · have h' : decide ((j : ℕ) ≤ i) = true := by simpa using h
    simp only [h, h', ↓reduceDIte]
    rfl
  · have h' : decide ((j : ℕ) ≤ i) = false := by simpa using h
    simp only [h, h', ↓reduceDIte, Bool.false_eq_true]

/-- A symmetric matrix with coordinates `x` has the entries `x` on and above the diagonal in
row-major order and their reflections below it. -/
theorem shapeMatrix_symmetric (n : ℕ) (x : Fin (n * (n + 1) / 2) → A) :
    shapeMatrix .symmetric n n (x ∘ Fin.cast (MatrixShape.dim_symmetric n)) =
      symmetricOfCoords n x := by
  ext i j
  rw [shapeMatrix_apply]
  simp only [MatrixShape.IsCoordinate, MatrixShape.reflection, Int.cast_one, one_mul,
    symmetricOfCoords, upperCoord, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · have h1 : decide ((i : ℕ) ≤ j) = true := by simpa using h.le
    have h2 : decide ((j : ℕ) ≤ i) = false := by simpa using h
    simp only [h1, h2, h.le, ↓reduceDIte, Bool.false_eq_true, add_zero]
    rfl
  · simp only [le_refl, decide_true, ↓reduceDIte, ↓reduceIte, add_zero]
    rfl
  · have h1 : decide ((i : ℕ) ≤ j) = false := by simpa using h
    have h2 : decide ((j : ℕ) ≤ i) = true := by simpa using h.le
    simp only [h1, h2, not_le.mpr h, h.ne', ↓reduceDIte, ↓reduceIte, Bool.false_eq_true,
      zero_add]
    rfl

/-- A zero-diagonal skew-symmetric matrix with coordinates `x` has the entries `x` above the
diagonal in row-major order and their negatives below it. -/
theorem shapeMatrix_skew (n : ℕ) (x : Fin (n * (n - 1) / 2) → A) :
    shapeMatrix .skew n n (x ∘ Fin.cast (MatrixShape.dim_skew n)) = skewOfCoords n x := by
  ext i j
  rw [shapeMatrix_apply]
  simp only [MatrixShape.IsCoordinate, MatrixShape.reflection, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, neg_mul, one_mul, skewOfCoords, strictCoord, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · have h1 : decide ((i : ℕ) < j) = true := by simpa using h
    have h2 : decide ((j : ℕ) < i) = false := by simpa using h.le
    simp only [h1, h2, h, ↓reduceDIte, Bool.false_eq_true, add_zero]
    rfl
  · simp only [lt_irrefl, decide_false, Bool.false_eq_true, ↓reduceDIte, add_zero]
  · have h1 : decide ((i : ℕ) < j) = false := by simpa using h.le
    have h2 : decide ((j : ℕ) < i) = true := by simpa using h
    simp only [h1, h2, h, not_lt.mpr h.le, h.ne', ↓reduceDIte, ↓reduceIte, Bool.false_eq_true,
      zero_add]
    rfl

/-- A diagonal-plus-skew matrix with coordinates `x` has the entries `x` on and above the diagonal
in row-major order and the negatives of those above it below it. -/
theorem shapeMatrix_diagSkew (n : ℕ) (x : Fin (n * (n + 1) / 2) → A) :
    shapeMatrix .diagSkew n n (x ∘ Fin.cast (MatrixShape.dim_diagSkew n)) =
      diagSkewOfCoords n x := by
  ext i j
  rw [shapeMatrix_apply]
  simp only [MatrixShape.IsCoordinate, MatrixShape.reflection, Int.reduceNeg, Int.cast_neg,
    Int.cast_one, neg_mul, one_mul, diagSkewOfCoords, upperCoord, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · have h1 : decide ((i : ℕ) ≤ j) = true := by simpa using h.le
    have h2 : decide ((j : ℕ) ≤ i) = false := by simpa using h
    simp only [h1, h2, h.le, ↓reduceDIte, Bool.false_eq_true, add_zero]
    rfl
  · simp only [le_refl, decide_true, ↓reduceDIte, ↓reduceIte, add_zero]
    rfl
  · have h1 : decide ((i : ℕ) ≤ j) = false := by simpa using h
    have h2 : decide ((j : ℕ) ≤ i) = true := by simpa using h.le
    simp only [h1, h2, not_le.mpr h, h.ne', ↓reduceDIte, ↓reduceIte, Bool.false_eq_true,
      zero_add]
    rfl

end Coordinates

section ShapeProduct

variable (R : Type*) [CommRing R]

/-- The product of an `n × m` matrix of shape `s` and an `m × p` matrix of shape `t`, with the
coordinates of the factors indexed by `Fin d₁` and `Fin d₂` through the counts `h₁` and `h₂` and the
product given by all its entries in row-major order: the bilinear map of the library's
`structuredProduct s t n m p`. -/
def shapeProduct (s t : MatrixShape) (n m p : ℕ) {d₁ d₂ : ℕ} (h₁ : s.dim n m = d₁)
    (h₂ : t.dim m p = d₂) : (Fin d₁ → R) →ₗ[R] (Fin d₂ → R) →ₗ[R] (Fin (n * p) → R) :=
  (tensorBilin (structuredProduct s t n m p)).compl₁₂ (LinearMap.funLeft R R (Fin.cast h₁))
    (LinearMap.funLeft R R (Fin.cast h₂))

variable {R}

/-- `shapeProduct` multiplies the matrices of the two shapes with the given coordinates. -/
theorem shapeProduct_apply (s t : MatrixShape) (n m p : ℕ) {d₁ d₂ : ℕ} (h₁ : s.dim n m = d₁)
    (h₂ : t.dim m p = d₂) (x : Fin d₁ → R) (y : Fin d₂ → R) :
    shapeProduct R s t n m p h₁ h₂ x y =
      vecOfMatrix (shapeMatrix s n m (x ∘ Fin.cast h₁) * shapeMatrix t m p (y ∘ Fin.cast h₂)) :=
  eval_structuredProduct s t n m p _ _

/-- The coordinate tensor of `shapeProduct` is the library's `structuredProduct`, with its first two
modes indexed through the counts. -/
theorem bilinearTensor_shapeProduct (s t : MatrixShape) (n m p : ℕ) {d₁ d₂ : ℕ}
    (h₁ : s.dim n m = d₁) (h₂ : t.dim m p = d₂) :
    bilinearTensor (Pi.basisFun R (Fin d₁)) (Pi.basisFun R (Fin d₂))
        (Pi.basisFun R (Fin (n * p))) (shapeProduct R s t n m p h₁ h₂) =
      fun a b o => structuredProduct s t n m p (Fin.cast h₁.symm a) (Fin.cast h₂.symm b) o := by
  subst h₁ h₂
  funext a b o
  simp only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr, shapeProduct,
    LinearMap.compl₁₂_apply, Fin.cast_eq_self, tensorBilin_apply]
  exact Tensor.eval_single _ _ _ _

end ShapeProduct

section Pattern

variable {R : Type*} [CommRing R] {r c : ℕ}

/-- The entries of a matrix at the positions where `p` holds, in row-major order. -/
def patternCoords (p : Fin r × Fin c → Bool) {A : Type*} (M : Matrix (Fin r) (Fin c) A) :
    Fin (rowMajorPositions r c p).length → A :=
  fun a => M ((rowMajorPositions r c p).get a).1 ((rowMajorPositions r c p).get a).2

/-- The matrix with the entries `x` at the positions where `p` holds, in row-major order, and zero
elsewhere. -/
def patternMatrix (p : Fin r × Fin c → Bool) {A : Type*} [Zero A]
    (x : Fin (rowMajorPositions r c p).length → A) : Matrix (Fin r) (Fin c) A :=
  Matrix.of fun i j => if h : p (i, j) = true then x ((positionEquiv p).symm ⟨(i, j), h⟩) else 0

/-- The entries of `patternMatrix p x` at the positions of `p` are `x`. -/
theorem patternCoords_patternMatrix (p : Fin r × Fin c → Bool) {A : Type*} [Zero A]
    (x : Fin (rowMajorPositions r c p).length → A) : patternCoords p (patternMatrix p x) = x := by
  funext a
  have hm : p ((rowMajorPositions r c p).get a) = true := (positionEquiv p a).2
  simp only [patternCoords, patternMatrix, Matrix.of_apply, Prod.mk.eta, hm, ↓reduceDIte]
  congr 1
  rw [Equiv.symm_apply_eq]
  exact Subtype.ext rfl

/-- A matrix that vanishes outside the positions of `p` is determined by its entries there. -/
theorem patternMatrix_patternCoords (p : Fin r × Fin c → Bool) {A : Type*} [Zero A]
    (M : Matrix (Fin r) (Fin c) A) (hM : ∀ i j, p (i, j) = false → M i j = 0) :
    patternMatrix p (patternCoords p M) = M := by
  ext i j
  simp only [patternMatrix, Matrix.of_apply, patternCoords]
  split_ifs with h
  · rw [get_positionEquiv_symm]
  · exact (hM i j (by simpa using h)).symm

/-- The matrix with the entry `1` at the coordinate of a position `x` of `p` and `0` elsewhere is
the matrix unit at `x`. -/
theorem patternMatrix_single (p : Fin r × Fin c → Bool) (x : Fin r × Fin c) (hx : p x = true) :
    patternMatrix p (Pi.single ((positionEquiv p).symm ⟨x, hx⟩) (1 : R)) =
      Matrix.single x.1 x.2 1 := by
  ext i j
  simp only [patternMatrix, Matrix.of_apply, Matrix.single_apply]
  split_ifs with h h' h'
  · obtain ⟨rfl, rfl⟩ := h'
    simp
  · rw [Pi.single_apply]
    refine ite_eq_right_iff.mpr fun he => absurd ?_ h'
    have := congrArg Subtype.val ((positionEquiv p).symm.injective he)
    simp only [Prod.ext_iff] at this
    exact ⟨this.1.symm, this.2.symm⟩
  · exact absurd (h'.1 ▸ h'.2 ▸ hx) h
  · rfl

/-- The linear equivalence between a module `M` of `r × c` matrices that vanish outside the
positions where `p` holds, embedded by `ι`, and their entries at these positions in row-major order.
-/
def patternEquivFun (p : Fin r × Fin c → Bool) {M : Type*} [AddCommGroup M] [Module R M]
    (ι : M →ₗ[R] Matrix (Fin r) (Fin c) R) (hι : Function.Injective ι)
    (hsupp : ∀ x i j, p (i, j) = false → ι x i j = 0)
    (mk : (Fin (rowMajorPositions r c p).length → R) → M)
    (hmk : ∀ y, ι (mk y) = patternMatrix p y) :
    M ≃ₗ[R] (Fin (rowMajorPositions r c p).length → R) where
  toFun x := patternCoords p (ι x)
  invFun := mk
  map_add' x y := by
    funext a
    simp [patternCoords]
  map_smul' t x := by
    funext a
    simp [patternCoords]
  left_inv x := hι (by rw [hmk, patternMatrix_patternCoords p _ (hsupp x)])
  right_inv y := by
    simp only
    rw [hmk, patternCoords_patternMatrix]

end Pattern

section MatrixOver

open Polynomial

variable {R : Type*} [CommRing R]

/-- The basis `b_k E_ij` of the `n × n` matrices over an `R`-module `B` with basis
`b_0, …, b_(d-1)`, ordered first by `k` and then by rows: the element with index `n² k + n i + j` is
the matrix with `b_k` in row `i` and column `j` and zero elsewhere. -/
noncomputable def matrixBasisOver {B : Type*} [AddCommGroup B] [Module R B] {d : ℕ}
    (b : Basis (Fin d) R B) (n : ℕ) : Basis (Fin (d * (n * n))) R (Matrix (Fin n) (Fin n) B) :=
  Basis.ofEquivFun
    { toFun := fun M o =>
        b.repr (M (finProdFinEquiv.symm (finProdFinEquiv.symm o).2).1
          (finProdFinEquiv.symm (finProdFinEquiv.symm o).2).2) (finProdFinEquiv.symm o).1
      invFun := fun v => Matrix.of fun i j =>
        b.equivFun.symm fun k => v (finProdFinEquiv (k, finProdFinEquiv (i, j)))
      map_add' := fun M N => by
        funext o
        simp
      map_smul' := fun t M => by
        funext o
        simp
      left_inv := fun M => by
        ext i j
        simp only [Equiv.symm_apply_apply, Matrix.of_apply]
        rw [← b.equivFun_apply, LinearEquiv.symm_apply_apply]
      right_inv := fun v => by
        funext o
        obtain ⟨⟨k, ij⟩, rfl⟩ := finProdFinEquiv.surjective o
        obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective ij
        simp only [Equiv.symm_apply_apply, Matrix.of_apply]
        rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply] }

/-- The coordinate of index `n² k + n i + j` of a matrix is the `k`-th coordinate of its entry
`(i, j)`. -/
theorem matrixBasisOver_repr {B : Type*} [AddCommGroup B] [Module R B] {d : ℕ}
    (b : Basis (Fin d) R B) (n : ℕ) (M : Matrix (Fin n) (Fin n) B) (k : Fin d) (i j : Fin n) :
    (matrixBasisOver b n).repr M (finProdFinEquiv (k, finProdFinEquiv (i, j))) =
      b.repr (M i j) k := by
  simp [matrixBasisOver, -finProdFinEquiv_symm_apply]

/-- The basis element of index `n² k + n i + j` is `b_k E_ij`. -/
theorem matrixBasisOver_apply {B : Type*} [AddCommGroup B] [Module R B] {d : ℕ}
    (b : Basis (Fin d) R B) (n : ℕ) (k : Fin d) (i j : Fin n) :
    matrixBasisOver b n (finProdFinEquiv (k, finProdFinEquiv (i, j))) =
      Matrix.single i j (b k) := by
  ext i' j'
  simp only [matrixBasisOver, Basis.coe_ofEquivFun, LinearEquiv.coe_symm_mk', Matrix.of_apply,
    Matrix.single_apply]
  by_cases h : i = i' ∧ j = j'
  · obtain ⟨rfl, rfl⟩ := h
    simp [Pi.single_apply, Basis.equivFun_symm_apply]
  · simp only [h, ite_false]
    have hz : (fun k' : Fin d => (Pi.single (finProdFinEquiv (k, finProdFinEquiv (i, j))) (1 : R) :
        Fin (d * (n * n)) → R) (finProdFinEquiv (k', finProdFinEquiv (i', j')))) = 0 := by
      funext k'
      simp only [Pi.single_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq, Pi.zero_apply]
      exact ite_eq_right_iff.mpr fun hk => absurd ⟨hk.2.1.symm, hk.2.2.symm⟩ h
    rw [hz, map_zero]

/-- The matrix with the coordinates `v` in the basis `b_k E_ij` has the entry `(i, j)` with the
coordinates `v (n² k + n i + j)` in the basis `b`. -/
theorem matrixBasisOver_equivFun_symm {B : Type*} [AddCommGroup B] [Module R B] {d : ℕ}
    (b : Basis (Fin d) R B) (n : ℕ) (v : Fin (d * (n * n)) → R) :
    (matrixBasisOver b n).equivFun.symm v =
      Matrix.of fun i j =>
        b.equivFun.symm fun k => v (finProdFinEquiv (k, finProdFinEquiv (i, j))) :=
  rfl

/-- The basis `1, y, …, y^(d-1)` of `S[y]/(g)` for the image over an `R`-algebra `S` of a polynomial
`g` over `R` that is monic of degree `d`. -/
noncomputable def mapQuotientBasis (S : Type*) [CommRing S] [Algebra R S] (g : R[X]) (d : ℕ)
    (hdeg : g.degree ≤ d) (hcoeff : g.coeff d = 1) :
    Basis (Fin d) S (AdjoinRoot (g.map (algebraMap R S))) :=
  monicQuotientBasis _ d (Polynomial.degree_map_le.trans hdeg)
    (by rw [Polynomial.coeff_map, hcoeff, map_one])

/-- The `n × n` matrix over `S[y]/(g)` whose entry `(i, j)` is `∑ k, v (n² k + n i + j) y^k`. -/
noncomputable def quotientMatrixOfCoords {S : Type*} [CommRing S] (g : S[X]) (d n : ℕ)
    (v : Fin (d * (n * n)) → S) : Matrix (Fin n) (Fin n) (AdjoinRoot g) :=
  Matrix.of fun i j =>
    ∑ k : Fin d, v (finProdFinEquiv (k, finProdFinEquiv (i, j))) • AdjoinRoot.root g ^ (k : ℕ)

/-- The coordinates in the basis `1, y, …, y^(d-1)` of the determinant of the `n × n` matrix over
`R[y]/(g)` whose entry `(i, j)` has the coordinates `x (n² k + n i + j)`, as polynomials in these
coordinates, for `g` monic of degree `d`. -/
noncomputable def quotientDeterminant (R : Type*) [CommRing R] (g : R[X]) (d n : ℕ)
    (hdeg : g.degree ≤ d) (hcoeff : g.coeff d = 1) : Fin d → MvPolynomial (Fin (d * (n * n))) R :=
  fun k => (mapQuotientBasis (MvPolynomial (Fin (d * (n * n))) R) g d hdeg hcoeff).repr
    (quotientMatrixOfCoords _ d n MvPolynomial.X).det k

/-- The entry `(i, j)` of the matrix with the coordinates `v` is the element of `S[y]/(g)` with the
coordinates `v (n² k + n i + j)` in the basis `1, y, …, y^(d-1)`. -/
theorem quotientMatrixOfCoords_apply {S : Type*} [CommRing S] (g : S[X]) (d n : ℕ)
    (hdeg : g.degree ≤ d) (hcoeff : g.coeff d = 1) (v : Fin (d * (n * n)) → S) (i j : Fin n) :
    quotientMatrixOfCoords g d n v i j = (monicQuotientBasis g d hdeg hcoeff).equivFun.symm
      fun k => v (finProdFinEquiv (k, finProdFinEquiv (i, j))) := by
  simp [quotientMatrixOfCoords, Basis.equivFun_symm_apply, monicQuotientBasis_apply]

/-- The matrix with the coordinates `v` is the element of the basis `y^k E_ij` with the coordinates
`v`. -/
theorem quotientMatrixOfCoords_eq {S : Type*} [CommRing S] (g : S[X]) (d n : ℕ)
    (hdeg : g.degree ≤ d) (hcoeff : g.coeff d = 1) (v : Fin (d * (n * n)) → S) :
    quotientMatrixOfCoords g d n v =
      (matrixBasisOver (monicQuotientBasis g d hdeg hcoeff) n).equivFun.symm v := by
  ext i j
  rw [matrixBasisOver_equivFun_symm, Matrix.of_apply,
    quotientMatrixOfCoords_apply g d n hdeg hcoeff]

/-- The coordinates of `Ring.inverse(det X) adj(X)` for the `n × n` matrix `X` over `K[y]/(g)` with
the coordinates `v (n² k + n i + j)` in the basis `1, y, …, y^(d-1)`, for `g` monic of degree `d`
over a commutative ring `K`, in the same order. When `det X` is a unit this is the inverse of
`X`. -/
noncomputable def quotientInverseAt {K : Type*} [CommRing K] (g : K[X]) (d n : ℕ)
    (hdeg : g.degree ≤ d) (hcoeff : g.coeff d = 1) (v : Fin (d * (n * n)) → K) :
    Fin (d * (n * n)) → K :=
  let X := quotientMatrixOfCoords g d n v
  fun o => (monicQuotientBasis g d hdeg hcoeff).repr
    ((Ring.inverse X.det • X.adjugate) (finProdFinEquiv.symm (finProdFinEquiv.symm o).2).1
      (finProdFinEquiv.symm (finProdFinEquiv.symm o).2).2) (finProdFinEquiv.symm o).1

/-- If the matrices with the coordinates `v` and `w` have the product `c • 1` for a nonzero `c` in
the field `K`, then the inverse of the first has the coordinates `c⁻¹ • w`. -/
theorem quotientInverseAt_eq {K : Type*} [Field K] (g : K[X]) (d n : ℕ) (hdeg : g.degree ≤ d)
    (hcoeff : g.coeff d = 1) (v w : Fin (d * (n * n)) → K) (c : K) (hc : c ≠ 0)
    (h : quotientMatrixOfCoords g d n v * quotientMatrixOfCoords g d n w = c • 1) :
    quotientInverseAt g d n hdeg hcoeff v = c⁻¹ • w := by
  have hinv : (quotientMatrixOfCoords g d n v)⁻¹ = c⁻¹ • quotientMatrixOfCoords g d n w := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.mul_smul, h, smul_smul, inv_mul_cancel₀ hc, one_smul]
  funext o
  obtain ⟨⟨k, ij⟩, rfl⟩ := finProdFinEquiv.surjective o
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective ij
  simp only [quotientInverseAt, Equiv.symm_apply_apply]
  rw [← Matrix.inv_def, hinv, Matrix.smul_apply, map_smul, Finsupp.smul_apply,
    quotientMatrixOfCoords_apply g d n hdeg hcoeff, Basis.equivFun_symm_apply, Basis.repr_sum_self,
    Pi.smul_apply]

/-- The coordinates of the inverse `X⁻¹ := det(X)⁻¹ adj(X)` of the `n × n` matrix `X` over
`F[y]/(g)` whose entry `(i, j)` has the coordinates `x (n² k + n i + j)` in the basis
`1, y, …, y^(d-1)`, as rational functions of these coordinates over a field `F`, for `g` monic of
degree `d`: the formula `quotientInverseAt` at the variables, with the inverse of `det(X)` taken in
`F(x)[y]/(g)` with `Ring.inverse`. -/
noncomputable def quotientInverse (F : Type*) [Field F] (g : F[X]) (d n : ℕ)
    (hdeg : g.degree ≤ d) (hcoeff : g.coeff d = 1) :
    Fin (d * (n * n)) → StraightLine.Division.RatFun (d * (n * n)) F :=
  quotientInverseAt (g.map (algebraMap F (StraightLine.Division.RatFun (d * (n * n)) F))) d n
    (Polynomial.degree_map_le.trans hdeg) (by rw [Polynomial.coeff_map, hcoeff, map_one])
    (StraightLine.Division.vars (d * (n * n)) F)

end MatrixOver

section Squaring

variable {R : Type*} [CommRing R]

/-- The coordinates of `b.equivFun.symm c` in the basis `b` are `c`. -/
theorem basis_repr_equivFun_symm {M : Type*} [AddCommGroup M] [Module R M] {m : ℕ}
    (b : Basis (Fin m) R M) (c : Fin m → R) : ⇑(b.repr (b.equivFun.symm c)) = c := by
  rw [Basis.equivFun_symm_apply, Basis.repr_sum_self]

/-- If the element with the coordinates `c` in the basis `b` of an algebra squares to the element
with the coordinates `z`, then the squaring polynomials `diagonalPolynomial b b (LinearMap.mul R A)`
take the values `z` at `c`. -/
theorem eval_diagonalPolynomial_mul {A : Type*} [NonUnitalNonAssocRing A] [Module R A]
    [SMulCommClass R A A] [IsScalarTower R A A] {m : ℕ} (b : Basis (Fin m) R A) (c z : Fin m → R)
    (h : b.equivFun.symm c * b.equivFun.symm c = b.equivFun.symm z) :
    (fun o => MvPolynomial.eval c (diagonalPolynomial b b (LinearMap.mul R A) o)) = z := by
  funext o
  have h' := eval_diagonalPolynomial b b (LinearMap.mul R A) (b.equivFun.symm c) o
  rwa [basis_repr_equivFun_symm, LinearMap.mul_apply', h, basis_repr_equivFun_symm] at h'

end Squaring

section Sparse

variable (R : Type*) [CommRing R]

/-- The tensor of the product of an `m × n` matrix that vanishes outside the positions `S a`, whose
coordinate `a` is its entry at `S a`, with a vector of length `n`. -/
def sparseMatVecTensor {N m n : ℕ} (S : Fin N → Fin m × Fin n) : Tensor N n m R :=
  fun a b o => if S a = (o, b) then 1 else 0

variable {R}

/-- The product of a sparse matrix with a vector: entry `o` sums the products `x_a v_j` over the
coordinates `a` at positions `(o, j)`. -/
theorem eval_sparseMatVecTensor {N m n : ℕ} (S : Fin N → Fin m × Fin n) (x : Fin N → R)
    (v : Fin n → R) (o : Fin m) :
    (sparseMatVecTensor R S).eval x v o = ∑ a, if (S a).1 = o then x a * v (S a).2 else 0 := by
  simp only [Tensor.eval, sparseMatVecTensor]
  refine sum_congr rfl fun a _ => ?_
  rcases S a with ⟨u, w⟩
  by_cases h : u = o
  · subst h
    simp [mul_comm]
  · simp [h]

/-- The positions `(i, j)` of an `n × n` matrix with `i - p ≤ j ≤ i + q`, the band with lower
bandwidth `p` and upper bandwidth `q`, in row-major order. -/
def bandPositions (n p q : ℕ) : List (Fin n × Fin n) :=
  rowMajorPositions n n fun x => decide ((x.1 : ℕ) ≤ x.2 + p ∧ (x.2 : ℕ) ≤ x.1 + q)

end Sparse

end Catalogue
