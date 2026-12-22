import OpenTanuki.Algebra.Product
import OpenTanuki.Standard.MatrixMultiplication
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-! A finite-dimensional semisimple algebra splits into matrix algebras over division
algebras. Its rank is at least that of each block and at most the sum of their ranks.
Over an algebraically closed field these blocks are ordinary matrix multiplication tensors. -/

universe u

namespace OpenTanuki

open Module

/-- The rank of a square matrix algebra is the rank of the corresponding matrix multiplication tensor. -/
theorem algebraRank_matrix_eq (R : Type*) [CommRing R] [StrongRankCondition R] (n : ℕ) :
    algebraRank R (Matrix (Fin n) (Fin n) R) =
      tensorRank (Tensor.matMul n n n : Tensor _ _ _ R) := by
  rw [algebraRank_eq ((Matrix.stdBasis R (Fin n) (Fin n)).reindex finProdFinEquiv)]
  congr 1
  funext x y z
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective x
  obtain ⟨⟨b', c⟩, rfl⟩ := finProdFinEquiv.surjective y
  obtain ⟨⟨a', c'⟩, rfl⟩ := finProdFinEquiv.surjective z
  simp only [structureTensor_apply, Basis.repr_reindex_apply, Basis.reindex_apply,
    Equiv.symm_apply_apply, Matrix.stdBasis_eq_single, Tensor.matMul_apply]
  have hrepr (M : Matrix (Fin n) (Fin n) R) :
      (Matrix.stdBasis R (Fin n) (Fin n)).repr M (a', c') = M a' c' := by
    simp [Matrix.stdBasis, Pi.basis_repr]
  rw [hrepr]
  by_cases h : b = b'
  · subst b'
    rw [Matrix.single_mul_single_same]
    simp [Matrix.single]
  · simp [Matrix.single_mul_single_of_ne _ _ _ _ h, h]

variable (F : Type*) [Field F] (A : Type u) [Ring A] [Algebra F A] [Module.Finite F A]
  [IsSemisimpleRing A]

/-- Wedderburn blocks over finite-dimensional division algebras give lower and upper rank bounds. -/
theorem algebraRank_wedderburn :
    ∃ (t : ℕ) (D : Fin t → Type u) (d : Fin t → ℕ) (_ : ∀ i, DivisionRing (D i))
      (_ : ∀ i, Algebra F (D i)) (_ : ∀ i, Module.Finite F (D i)),
      (∀ i, NeZero (d i)) ∧
      Nonempty (A ≃ₐ[F] (∀ i, Matrix (Fin (d i)) (Fin (d i)) (D i))) ∧
      (∀ i, algebraRank F (Matrix (Fin (d i)) (Fin (d i)) (D i)) ≤ algebraRank F A) ∧
      algebraRank F A ≤ ∑ i, algebraRank F (Matrix (Fin (d i)) (Fin (d i)) (D i)) := by
  obtain ⟨t, D, d, hdiv, halg, hfinite, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite F A
  exact ⟨t, D, d, hdiv, halg, hfinite, hd, ⟨e⟩, algebraRank_pi_bounds_of_algEquiv e⟩

/-- Over an algebraically closed field the Wedderburn rank bounds use ordinary matrix multiplication. -/
theorem algebraRank_wedderburn_isAlgClosed [IsAlgClosed F] :
    ∃ (t : ℕ) (d : Fin t → ℕ), (∀ i, NeZero (d i)) ∧
      Nonempty (A ≃ₐ[F] (∀ i, Matrix (Fin (d i)) (Fin (d i)) F)) ∧
      (∀ i, tensorRank (Tensor.matMul (d i) (d i) (d i) : Tensor _ _ _ F) ≤ algebraRank F A) ∧
      algebraRank F A ≤ ∑ i, tensorRank (Tensor.matMul (d i) (d i) (d i) : Tensor _ _ _ F) := by
  obtain ⟨t, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed F A
  exact ⟨t, d, hd, ⟨e⟩, by simpa only [algebraRank_matrix_eq] using algebraRank_pi_bounds_of_algEquiv e⟩

end OpenTanuki
