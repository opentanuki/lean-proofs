import OpenTanuki.Standard.MatrixMultiplication
import OpenTanuki.Border.Basic
import Mathlib.Algebra.Field.ZMod

/-! Products of structured square matrices, each given by its independent entries. An upper
triangular, symmetric, or diagonal-plus-skew matrix is given by its entries on and above the
diagonal in row-major order, a lower triangular matrix by its entries on and below the diagonal in
row-major order, a zero-diagonal skew-symmetric matrix by its entries above the diagonal in
row-major order, and a dense matrix by all its entries in row-major order. The product is given by
all its entries in row-major order. Each entry of a structured matrix is an integer combination of
its coordinates, and the tensor of the product has integer coefficients cast into the base ring.
A decomposition over the integers of a multiple `D` of such a tensor, verified by the sparse
checker, bounds its tensor rank over every commutative ring in which `D` is a unit. -/

namespace OpenTanuki

variable {R : Type*} [CommRing R]

namespace StructuredMatMul

/-- The row-major position of the entry `(i, j)` with `i ≤ j` among the entries on and above the
diagonal of an `n × n` matrix. -/
def upperIndex (n i j : ℕ) : ℕ := i * (2 * n - i - 1) / 2 + j

/-- The row-major position of the entry `(i, j)` with `j ≤ i` among the entries on and below the
diagonal of a square matrix. -/
def lowerIndex (i j : ℕ) : ℕ := i * (i + 1) / 2 + j

/-- The row-major position of the entry `(i, j)` with `i < j` among the entries above the
diagonal of an `n × n` matrix. -/
def strictIndex (n i j : ℕ) : ℕ := i * (2 * n - i - 1) / 2 + j - i - 1

/-- The kinds of structured square matrices. -/
inductive Shape
  | upper
  | lower
  | symmetric
  | skew
  | diagSkew

/-- The coefficient of the coordinate `t` in the entry `(i, j)` of a structured `n × n` matrix:
an upper or lower triangular matrix, a symmetric matrix, a zero-diagonal skew-symmetric matrix,
or the sum of a diagonal matrix and a zero-diagonal skew-symmetric matrix. -/
def Shape.coeff : Shape → (n : ℕ) → ℕ → Fin n → Fin n → ℤ
  | .upper, n, t, i, j => if i ≤ j ∧ t = upperIndex n i j then 1 else 0
  | .lower, _, t, i, j => if j ≤ i ∧ t = lowerIndex i j then 1 else 0
  | .symmetric, n, t, i, j => if t = upperIndex n (min i j) (max i j) then 1 else 0
  | .skew, n, t, i, j =>
    if i < j ∧ t = strictIndex n i j then 1 else if j < i ∧ t = strictIndex n j i then -1 else 0
  | .diagSkew, n, t, i, j =>
    if i ≤ j ∧ t = upperIndex n i j then 1 else if j < i ∧ t = upperIndex n j i then -1 else 0

/-- The coefficient of the coordinate `t` in the entry `(i, j)` of a dense `n × p` matrix whose
entries are listed in row-major order. -/
def denseCoeff (n p : ℕ) (t : ℕ) (i : Fin n) (j : Fin p) : ℤ := if t = i * p + j then 1 else 0

/-- The matrix whose entries are the given integer combinations of the coordinates `x`. -/
def toMatrix {d n p : ℕ} (A : ℕ → Fin n → Fin p → ℤ) (x : Fin d → R) :
    Matrix (Fin n) (Fin p) R :=
  fun i j => ∑ t : Fin d, (A (t : ℕ) i j : R) * x t

/-- The tensor of the product of an `n × n` and an `n × p` matrix whose entries are integer
combinations of `a` and `b` coordinates, with the product listed in row-major order. -/
def tensor (a b : ℕ) {n p : ℕ} (A : ℕ → Fin n → Fin n → ℤ) (B : ℕ → Fin n → Fin p → ℤ) :
    Tensor a b (n * p) R :=
  fun t t' o => (((List.finRange n).map fun j =>
    A t (finProdFinEquiv.symm o).1 j * B t' j (finProdFinEquiv.symm o).2).sum : ℤ)

/-- The bilinear map of `tensor` is the product of the two coordinate matrices. -/
theorem eval_tensor (a b : ℕ) {n p : ℕ} (A : ℕ → Fin n → Fin n → ℤ) (B : ℕ → Fin n → Fin p → ℤ)
    (x : Fin a → R) (y : Fin b → R) :
    (tensor (R := R) a b A B).eval x y = vecOfMatrix (toMatrix A x * toMatrix B y) := by
  funext o
  simp only [Tensor.eval, tensor, vecOfMatrix, toMatrix, Matrix.mul_apply, ← Fin.sum_univ_def,
    Int.cast_sum, Int.cast_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  refine (Finset.sum_congr rfl fun _ _ => Finset.sum_comm).trans ?_
  refine Finset.sum_comm.trans ?_
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ring

private theorem sum_flatMap {α M : Type*} [AddMonoid M] (xs : List α) (f : α → List M) :
    (xs.flatMap f).sum = (xs.map fun x => (f x).sum).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.flatMap_cons, List.sum_append, List.map_cons, List.sum_cons, ih]

/-- All entries of each first-mode slice of a tensor, listed with their positions. -/
def denseSlices {m n k : ℕ} (T : Tensor m n k R) (i : Fin m) : SparseDecomposition.Slice n k R :=
  (List.finRange n).flatMap fun j => (List.finRange k).map fun o => ((j, o), T i j o)

/-- The dense slices of a tensor give back the tensor. -/
theorem toTensor_denseSlices {m n k : ℕ} (T : Tensor m n k R) :
    SparseDecomposition.toTensor (denseSlices T) = T := by
  funext i j o
  simp only [SparseDecomposition.toTensor, SparseDecomposition.coefficient, denseSlices,
    List.map_flatMap, sum_flatMap, List.map_map, Function.comp_def, Prod.mk.injEq,
    ← Fin.sum_univ_def, ite_and]
  rw [Finset.sum_eq_single j]
  · simp
  · intro j' _ hj
    simp [hj]
  · simp

/-- A verified sparse decomposition over the integers of `D` times a tensor with integer
coefficients bounds the tensor rank of that tensor over every commutative ring in which `D` is a
unit. -/
theorem tensorRank_le_of_check {m n k : ℕ} (T : Tensor m n k ℤ) (D : ℤ)
    (terms : List (SparseDecomposition.Term m n k ℤ))
    (h : SparseDecomposition.check terms (denseSlices fun i j o => D * T i j o) = true)
    (S : Type*) [CommRing S] (hD : IsUnit (D : S)) :
    tensorRank (fun i j o => (T i j o : S)) ≤ terms.length := by
  have d := ((SparseDecomposition.ofCheck terms _ h).map (Int.castRingHom S)).smul
    (hD.unit⁻¹ : Sˣ).val
  rw [toTensor_denseSlices] at d
  have hT : ((hD.unit⁻¹ : Sˣ).val • fun i j o => (Int.castRingHom S) (D * T i j o)) =
      fun i j o => (T i j o : S) := by
    funext i j o
    simp only [Pi.smul_apply, smul_eq_mul, eq_intCast, Int.cast_mul, ← mul_assoc]
    rw [show ((hD.unit⁻¹ : Sˣ) : S) * (D : S) = 1 from hD.val_inv_mul, one_mul]
  exact tensorRank_le (hT ▸ d)

/-- The structured product tensor over a commutative ring is the cast of the integer tensor. -/
theorem tensor_eq_cast (a b : ℕ) {n p : ℕ} (A : ℕ → Fin n → Fin n → ℤ)
    (B : ℕ → Fin n → Fin p → ℤ) :
    tensor (R := R) a b A B = fun i j o => ((tensor (R := ℤ) a b A B i j o : ℤ) : R) := by
  funext i j o
  simp only [tensor, Int.cast_id]

/-- A verified sparse decomposition over the integers of `D` times a structured product tensor
bounds its tensor rank over every commutative ring in which `D` is a unit. -/
theorem tensorRank_tensor_le_of_check (a b : ℕ) {n p : ℕ} (A : ℕ → Fin n → Fin n → ℤ)
    (B : ℕ → Fin n → Fin p → ℤ) (D : ℤ)
    (terms : List (SparseDecomposition.Term a b (n * p) ℤ))
    (h : SparseDecomposition.check terms
      (denseSlices fun i j o => D * tensor (R := ℤ) a b A B i j o) = true)
    (S : Type*) [CommRing S] (hD : IsUnit (D : S)) :
    tensorRank (tensor (R := S) a b A B) ≤ terms.length := by
  rw [tensor_eq_cast]
  exact tensorRank_le_of_check _ D terms h S hD

end StructuredMatMul

namespace Tensor

open StructuredMatMul

/-- The product of an upper triangular `n × n` matrix and a dense `n × p` matrix. -/
def upperTimesDense (n p : ℕ) : Tensor (n * (n + 1) / 2) (n * p) (n * p) R :=
  tensor _ _ (Shape.upper.coeff n) (denseCoeff n p)

/-- The product of a symmetric `n × n` matrix and a dense `n × p` matrix. -/
def symmetricTimesDense (n p : ℕ) : Tensor (n * (n + 1) / 2) (n * p) (n * p) R :=
  tensor _ _ (Shape.symmetric.coeff n) (denseCoeff n p)

/-- The product of a zero-diagonal skew-symmetric `n × n` matrix and a dense `n × p` matrix. -/
def skewTimesDense (n p : ℕ) : Tensor (n * (n - 1) / 2) (n * p) (n * p) R :=
  tensor _ _ (Shape.skew.coeff n) (denseCoeff n p)

/-- The product of a diagonal-plus-skew `n × n` matrix and a dense `n × p` matrix. -/
def diagSkewTimesDense (n p : ℕ) : Tensor (n * (n + 1) / 2) (n * p) (n * p) R :=
  tensor _ _ (Shape.diagSkew.coeff n) (denseCoeff n p)

/-- The product of an upper triangular and a lower triangular `n × n` matrix. -/
def upperTimesLower (n : ℕ) : Tensor (n * (n + 1) / 2) (n * (n + 1) / 2) (n * n) R :=
  tensor _ _ (Shape.upper.coeff n) (Shape.lower.coeff n)

/-- The product of an upper triangular and a symmetric `n × n` matrix. -/
def upperTimesSymmetric (n : ℕ) : Tensor (n * (n + 1) / 2) (n * (n + 1) / 2) (n * n) R :=
  tensor _ _ (Shape.upper.coeff n) (Shape.symmetric.coeff n)

/-- The product of an upper triangular and a zero-diagonal skew-symmetric `n × n` matrix. -/
def upperTimesSkew (n : ℕ) : Tensor (n * (n + 1) / 2) (n * (n - 1) / 2) (n * n) R :=
  tensor _ _ (Shape.upper.coeff n) (Shape.skew.coeff n)

/-- The product of an upper triangular and a diagonal-plus-skew `n × n` matrix. -/
def upperTimesDiagSkew (n : ℕ) : Tensor (n * (n + 1) / 2) (n * (n + 1) / 2) (n * n) R :=
  tensor _ _ (Shape.upper.coeff n) (Shape.diagSkew.coeff n)

/-- The product of two symmetric `n × n` matrices. -/
def symmetricTimesSymmetric (n : ℕ) : Tensor (n * (n + 1) / 2) (n * (n + 1) / 2) (n * n) R :=
  tensor _ _ (Shape.symmetric.coeff n) (Shape.symmetric.coeff n)

/-- The product of a symmetric and a zero-diagonal skew-symmetric `n × n` matrix. -/
def symmetricTimesSkew (n : ℕ) : Tensor (n * (n + 1) / 2) (n * (n - 1) / 2) (n * n) R :=
  tensor _ _ (Shape.symmetric.coeff n) (Shape.skew.coeff n)

/-- The product of a symmetric and a diagonal-plus-skew `n × n` matrix. -/
def symmetricTimesDiagSkew (n : ℕ) : Tensor (n * (n + 1) / 2) (n * (n + 1) / 2) (n * n) R :=
  tensor _ _ (Shape.symmetric.coeff n) (Shape.diagSkew.coeff n)

/-- The product of two zero-diagonal skew-symmetric `n × n` matrices. -/
def skewTimesSkew (n : ℕ) : Tensor (n * (n - 1) / 2) (n * (n - 1) / 2) (n * n) R :=
  tensor _ _ (Shape.skew.coeff n) (Shape.skew.coeff n)

/-- The product of two diagonal-plus-skew `n × n` matrices. -/
def diagSkewTimesDiagSkew (n : ℕ) : Tensor (n * (n + 1) / 2) (n * (n + 1) / 2) (n * n) R :=
  tensor _ _ (Shape.diagSkew.coeff n) (Shape.diagSkew.coeff n)

end Tensor

end OpenTanuki
