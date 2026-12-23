import OpenTanuki.Catalogue.StructuredMatMul
import OpenTanuki.Border.Flattening

/-! Multiplication in the algebra with basis `e_1, …, e_d` and integer structure constants `c`,
so that `e_i e_j = ∑_k c i j k e_k`, with the constants cast into the base ring. A decomposition
over the integers of a multiple of the tensor, accepted by the sparse checker, bounds its tensor
rank over every commutative ring in which the multiple is a unit. A square submatrix of a natural
flattening of the integer tensor with a scaled integer right inverse bounds its border rank from
below over every field in which the scale is nonzero. -/

namespace OpenTanuki

variable {R : Type*} [CommRing R]

namespace Tensor

/-- The multiplication of the algebra with basis `e_1, …, e_d` and structure constants `c`, in
which `e_i e_j = ∑_k c i j k e_k`. -/
def structureConstants {d : ℕ} (c : Fin d → Fin d → Fin d → ℤ) : Tensor d d d R :=
  fun i j k => (c i j k : R)

/-- A decomposition over the integers of `D` times the tensor, accepted by the sparse checker,
bounds the tensor rank of multiplication with integer structure constants over every commutative
ring in which `D` is a unit. -/
theorem tensorRank_structureConstants_le_of_check {d : ℕ} (c : Fin d → Fin d → Fin d → ℤ) (D : ℤ)
    (terms : List (SparseDecomposition.Term d d d ℤ))
    (h : SparseDecomposition.check terms
      (StructuredMatMul.denseSlices fun i j o => D * structureConstants (R := ℤ) c i j o) = true)
    (S : Type*) [CommRing S] (hD : IsUnit (D : S)) :
    tensorRank (structureConstants (R := S) c) ≤ terms.length := by
  have hT : structureConstants (R := S) c =
      fun i j o => ((structureConstants (R := ℤ) c i j o : ℤ) : S) := by
    funext i j o
    simp only [structureConstants, Int.cast_id]
  rw [hT]
  exact StructuredMatMul.tensorRank_le_of_check _ D terms h S hD

/-- A square submatrix of a natural flattening of the integer tensor with a scaled integer right
inverse bounds the border rank of multiplication with integer structure constants from below. -/
theorem le_borderRank_structureConstants {F : Type} [Field F] {d q s : ℕ} {ι κ : Type}
    [Fintype ι] [Fintype κ] (c : Fin d → Fin d → Fin d → ℤ) (Φ : NaturalFlattening.{0} d d d ι κ s)
    (rows : Fin q → ι) (cols : Fin q → κ) (B : Matrix (Fin q) (Fin q) ℤ) (D : ℤ)
    (h : (Φ.toFun (structureConstants (R := ℤ) c)).submatrix rows cols * B = D • 1)
    (hD : (D : F) ≠ 0) :
    q ≤ s * borderRank (structureConstants (R := F) c) := by
  have key := Φ.le_borderRank_of_int_mul_eq_smul_one (F := F)
    (structureConstants (R := ℤ) c) rows cols B (by rw [NaturalFlattening.intMatrix_eq]; exact h) hD
  have hT : structureConstants (R := F) c =
      fun i j o => ((structureConstants (R := ℤ) c i j o : ℤ) : F) := by
    funext i j o
    simp only [structureConstants, Int.cast_id]
  rwa [hT]

end Tensor

end OpenTanuki
