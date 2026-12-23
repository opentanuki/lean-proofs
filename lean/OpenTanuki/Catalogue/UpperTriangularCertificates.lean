import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Border.Flattening

/-! Multiplication of upper triangular `n × n` matrices, each given by its entries on and above
the diagonal in row-major order, with the product given in the same coordinates. Its tensor has
integer coefficients cast into the base ring. A square submatrix of the first flattening of the
integer tensor that equals the identity matrix bounds the border rank from below over every
field. -/

namespace OpenTanuki

open StructuredMatMul

variable {R : Type*} [CommRing R]

namespace Tensor

/-- The multiplication of upper triangular `n × n` matrices in the coordinates given by their
entries on and above the diagonal in row-major order. -/
def upperTriangularMul (n : ℕ) :
    Tensor (n * (n + 1) / 2) (n * (n + 1) / 2) (n * (n + 1) / 2) R :=
  fun t t' o => (((List.finRange n).flatMap fun i => (List.finRange n).flatMap fun k =>
    (List.finRange n).map fun j =>
      Shape.upper.coeff n o i k * Shape.upper.coeff n t i j * Shape.upper.coeff n t' j k).sum : ℤ)

/-- The upper triangular multiplication tensor over a commutative ring is the cast of the
integer tensor. -/
theorem upperTriangularMul_eq_cast (n : ℕ) :
    upperTriangularMul (R := R) n = fun i j o => ((upperTriangularMul (R := ℤ) n i j o : ℤ) : R) := by
  funext i j o
  simp only [upperTriangularMul, Int.cast_id]

/-- A square submatrix of the first flattening of the integer tensor equal to the identity
bounds the border rank of upper triangular multiplication from below over every field. -/
theorem le_borderRank_upperTriangularMul {F : Type} [Field F] (n : ℕ)
    (cols : Fin (n * (n + 1) / 2) → Fin (n * (n + 1) / 2) × Fin (n * (n + 1) / 2))
    (h : (Tensor.flatFirst (upperTriangularMul (R := ℤ) n)).submatrix id cols = 1) :
    n * (n + 1) / 2 ≤ borderRank (upperTriangularMul (R := F) n) := by
  have key := NaturalFlattening.flatFirst.le_borderRank_of_int_mul_eq_smul_one (F := F)
    (upperTriangularMul (R := ℤ) n) id cols 1 (d := 1)
    (by rw [NaturalFlattening.intMatrix_eq, Matrix.mul_one, one_smul]; exact h)
    (by simp only [Int.cast_one, ne_eq, one_ne_zero, not_false_eq_true])
  rw [one_mul] at key
  rwa [upperTriangularMul_eq_cast]

end Tensor

end OpenTanuki
