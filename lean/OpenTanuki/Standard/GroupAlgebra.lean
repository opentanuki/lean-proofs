import OpenTanuki.Algebra.Wedderburn
import OpenTanuki.Standard.Convolution
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.Finiteness.Finsupp

/-! The standard basis of a group algebra gives its convolution tensor. For a finite
group over an algebraically closed field in which the group order is nonzero, the
Fourier equivalence identifies the group algebra with a product of matrix algebras.
The ranks of the matrix multiplication tensors bound the group algebra rank. -/

namespace OpenTanuki

open Module

/-- The group multiplication tensor is the structure tensor in the relabeled monoid basis. -/
theorem structureTensor_monoidAlgebra (R : Type*) [CommRing R] {G : Type*} [Monoid G]
    [DecidableEq G] {n : ℕ} (e : G ≃ Fin n) :
    structureTensor ((MonoidAlgebra.basis G R).reindex e) = Tensor.groupAlgebra e := by
  funext i j o
  simp only [structureTensor_apply, Basis.repr_reindex_apply, Basis.reindex_apply,
    MonoidAlgebra.basis_apply, MonoidAlgebra.single_mul_single, one_mul]
  change Finsupp.single (e.symm i * e.symm j) (1 : R) (e.symm o) = _
  simp only [Finsupp.single_apply, Tensor.groupAlgebra, Tensor.twistedGroup]

/-- The rank of the group multiplication tensor is the rank of the monoid algebra. -/
theorem algebraRank_monoidAlgebra_eq (R : Type*) [CommRing R] [StrongRankCondition R]
    {G : Type*} [Monoid G] [Finite G] [DecidableEq G] {n : ℕ} (e : G ≃ Fin n) :
    algebraRank R (MonoidAlgebra R G) = tensorRank (Tensor.groupAlgebra e : Tensor n n n R) := by
  rw [algebraRank_eq ((MonoidAlgebra.basis G R).reindex e), structureTensor_monoidAlgebra]

/-- The Fourier equivalence over an algebraically closed field evaluates at matrix representations
and bounds group algebra rank through the corresponding matrix multiplication tensors. -/
theorem exists_monoidAlgebra_fourier (F : Type*) [Field F] [IsAlgClosed F] (G : Type*)
    [Group G] [Fintype G] [NeZero (Nat.card G : F)] :
    ∃ (t : ℕ) (d : Fin t → ℕ) (e : MonoidAlgebra F G ≃ₐ[F] (∀ i, Matrix (Fin (d i)) (Fin (d i)) F))
      (ρ : ∀ i, G →* Matrix (Fin (d i)) (Fin (d i)) F),
      (∀ i, NeZero (d i)) ∧ (Fintype.card G = ∑ i, d i ^ 2) ∧
      (∀ x i, e x i = ∑ g, x.coeff g • ρ i g) ∧
      (∀ i, tensorRank (Tensor.matMul (d i) (d i) (d i) : Tensor _ _ _ F) ≤
        algebraRank F (MonoidAlgebra F G)) ∧
      algebraRank F (MonoidAlgebra F G) ≤
        ∑ i, tensorRank (Tensor.matMul (d i) (d i) (d i) : Tensor _ _ _ F) := by
  obtain ⟨t, d, hd, ⟨e⟩, hrank⟩ := algebraRank_wedderburn_isAlgClosed F (MonoidAlgebra F G)
  let M (i : Fin t) := Matrix (Fin (d i)) (Fin (d i)) F
  let φ (i : Fin t) : MonoidAlgebra F G →ₐ[F] M i := (Pi.evalAlgHom F M i).comp e.toAlgHom
  let ρ (i : Fin t) := (MonoidAlgebra.lift F (M i) G).symm (φ i)
  refine ⟨t, d, e, ρ, hd, ?_, ?_, hrank⟩
  · rw [← Module.finrank_eq_card_basis (MonoidAlgebra.basis G F),
      e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
    simp [Module.finrank_matrix, pow_two]
  · intro x i
    have h := MonoidAlgebra.lift_apply (ρ i) x
    change (MonoidAlgebra.lift F (M i) G) ((MonoidAlgebra.lift F (M i) G).symm (φ i)) x = _ at h
    rw [Equiv.apply_symm_apply] at h
    exact h.trans (Finsupp.sum_fintype _ _ fun _ => zero_smul _ _)

end OpenTanuki
