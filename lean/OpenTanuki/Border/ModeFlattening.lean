import OpenTanuki.Border.SliceFlattening
import OpenTanuki.Tensor.IntRank
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-! Assigning a family of matrices to each of the three modes defines a flattening.
On pure tensors its matrix is the Kronecker product of the three vector slices.
The product of their rank bounds gives a bound for the natural flattening. -/

namespace OpenTanuki

open Matrix
open scoped Kronecker

variable {m n k : ℕ} {ι₁ κ₁ ι₂ κ₂ ι₃ κ₃ : Type}

namespace Tensor

variable {R : Type*} [CommRing R]

/-- Apply the coefficient matrices of three slice families to the three modes. -/
def modeFlattening (A : Fin m → Matrix ι₁ κ₁ R) (B : Fin n → Matrix ι₂ κ₂ R)
    (C : Fin k → Matrix ι₃ κ₃ R) (T : Tensor m n k R) : Matrix (ι₁ × ι₂ × ι₃) (κ₁ × κ₂ × κ₃) R :=
  fun u v => ∑ i, ∑ j, ∑ l, A i u.1 v.1 * B j u.2.1 v.2.1 * C l u.2.2 v.2.2 * T i j l

/-- On a pure tensor, a mode flattening is the Kronecker product of the three slice matrices. -/
theorem modeFlattening_pure (A : Fin m → Matrix ι₁ κ₁ R) (B : Fin n → Matrix ι₂ κ₂ R)
    (C : Fin k → Matrix ι₃ κ₃ R) (a : Vec m R) (b : Vec n R) (c : Vec k R) :
    modeFlattening A B C (Tensor.pure a b c) =
      (sliceMatrix A a ⊗ₖ (sliceMatrix B b ⊗ₖ sliceMatrix C c)) := by
  funext u v
  change modeFlattening A B C (Tensor.pure a b c) u v =
    sliceMatrix A a u.1 v.1 * (sliceMatrix B b u.2.1 v.2.1 * sliceMatrix C c u.2.2 v.2.2)
  simp only [modeFlattening, sliceMatrix, Tensor.pure]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [Finset.mul_sum]
  exact Finset.sum_congr rfl fun l _ => by ring

end Tensor

variable [Fintype ι₁] [Fintype κ₁] [Fintype ι₂] [Fintype κ₂] [Fintype ι₃] [Fintype κ₃]

private theorem rank_kronecker_le {F : Type*} [Field F] (A : Matrix ι₁ κ₁ F) (B : Matrix ι₂ κ₂ F) :
    (A ⊗ₖ B).rank ≤ A.rank * B.rank := by
  obtain ⟨L, R, hA⟩ := exists_matrix_rank_factorization A
  obtain ⟨M, S, hB⟩ := exists_matrix_rank_factorization B
  calc
    _ = ((L ⊗ₖ M) * (R ⊗ₖ S)).rank := by rw [← Matrix.mul_kronecker_mul, hA, hB]
    _ ≤ Fintype.card (Fin A.rank × Fin B.rank) :=
      (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_card_width _)
    _ = _ := by simp

/-- The pure rank bound for a mode flattening is the product of the slice bounds. -/
theorem modeFlattening_method {F : Type*} [Field F] (A : Fin m → Matrix ι₁ κ₁ F)
    (B : Fin n → Matrix ι₂ κ₂ F) (C : Fin k → Matrix ι₃ κ₃ F) (s₁ s₂ s₃ : ℕ)
    (hA : ∀ a, (Tensor.sliceMatrix A a).rank ≤ s₁)
    (hB : ∀ b, (Tensor.sliceMatrix B b).rank ≤ s₂) (hC : ∀ c, (Tensor.sliceMatrix C c).rank ≤ s₃) :
    FlatteningMethod (Tensor.modeFlattening A B C) (s₁ * (s₂ * s₃)) := by
  refine ⟨?_, ?_, fun a b c => ?_⟩
  · funext u v
    simp [Tensor.modeFlattening]
  · intro T S
    funext u v
    simp [Tensor.modeFlattening, mul_add, Finset.sum_add_distrib]
  · rw [Tensor.modeFlattening_pure]
    exact (rank_kronecker_le _ _).trans
      (Nat.mul_le_mul (hA a) ((rank_kronecker_le _ _).trans (Nat.mul_le_mul (hB b) (hC c))))

namespace NaturalFlattening

universe u

/-- Three integer slice families with uniform bounds define a natural flattening. -/
def ofModeSlices (A : Fin m → Matrix ι₁ κ₁ ℤ) (B : Fin n → Matrix ι₂ κ₂ ℤ) (C : Fin k → Matrix ι₃ κ₃ ℤ)
    (s₁ s₂ s₃ : ℕ)
    (hA : ∀ (F : Type u) [Field F] (a : Vec m F),
      (Tensor.sliceMatrix (fun i => (A i).map (Int.castRingHom F)) a).rank ≤ s₁)
    (hB : ∀ (F : Type u) [Field F] (b : Vec n F),
      (Tensor.sliceMatrix (fun j => (B j).map (Int.castRingHom F)) b).rank ≤ s₂)
    (hC : ∀ (F : Type u) [Field F] (c : Vec k F),
      (Tensor.sliceMatrix (fun l => (C l).map (Int.castRingHom F)) c).rank ≤ s₃) :
    NaturalFlattening.{u} m n k (ι₁ × ι₂ × ι₃) (κ₁ × κ₂ × κ₃) (s₁ * (s₂ * s₃)) where
  toFun := fun {R} _ => Tensor.modeFlattening (fun i => (A i).map (Int.castRingHom R))
    (fun j => (B j).map (Int.castRingHom R)) (fun l => (C l).map (Int.castRingHom R))
  map_ringHom f T := by
    funext u v
    simp [Tensor.modeFlattening, Matrix.map_apply, map_sum, map_mul]
  method := by
    intro F _
    exact modeFlattening_method _ _ _ _ _ _ (hA F) (hB F) (hC F)

end NaturalFlattening

end OpenTanuki
