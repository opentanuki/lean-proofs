import OpenTanuki.Border.Transform
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-! Extending coefficients along a field extension preserves the equations defining
border rank. Invertible changes of basis in the three modes give equivalent tensors. -/

namespace OpenTanuki

open MvPolynomial TensorProduct AlgebraTensorModule

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable {m n k r : ℕ}

private theorem genericDecomposition_map (i : TensorCoordinate m n k) :
    map (algebraMap K L) (genericDecomposition K m n k r i) =
      genericDecomposition L m n k r i := by
  simp only [genericDecomposition, map_sum, map_mul, map_X]

private theorem bindGeneric_map (f : MvPolynomial (TensorCoordinate m n k) K) :
    bind₁ (genericDecomposition L m n k r) (map (algebraMap K L) f) =
      map (algebraMap K L) (bind₁ (genericDecomposition K m n k r) f) := by
  simp only [map_bind₁, genericDecomposition_map]

private theorem evalTensor_map (T : Tensor m n k K)
    (f : MvPolynomial (TensorCoordinate m n k) K) :
    eval (tensorCoordinates (fun i j o => algebraMap K L (T i j o))) (map (algebraMap K L) f) =
      algebraMap K L (eval (tensorCoordinates T) f) := by
  rw [eval_map, eval₂_comp]
  rfl

private theorem bindGeneric_lTensor
    (p : L ⊗[K] MvPolynomial (TensorCoordinate m n k) K) :
    algebraTensorAlgEquiv K L
        (lTensor L L (bind₁ (genericDecomposition K m n k r)).toLinearMap p) =
      bind₁ (genericDecomposition L m n k r) (algebraTensorAlgEquiv K L p) := by
  induction p using TensorProduct.inductionOn with
  | tmul a f =>
    simp only [lTensor_tmul, algebraTensorAlgEquiv_tmul, AlgHom.toLinearMap_apply, map_smul,
      bindGeneric_map]
  | add p q hp hq => simp only [map_add, hp, hq]

/-- A tensor satisfies the secant equations over its coefficient field exactly when it satisfies
them after extending coefficients to another field. -/
theorem borderRankLE_map_iff (T : Tensor m n k K) :
    BorderRankLE (fun i j o => algebraMap K L (T i j o)) r ↔ BorderRankLE T r := by
  constructor
  · intro h f hf
    apply (algebraMap K L).injective
    rw [map_zero, ← evalTensor_map]
    exact h _ (by rw [bindGeneric_map, hf, map_zero])
  · intro h f hf
    let φ := (bind₁ (genericDecomposition K m n k r)).toLinearMap
    let p := (algebraTensorAlgEquiv (σ := TensorCoordinate m n k) K L).symm f
    have hp : algebraTensorAlgEquiv K L p = f := AlgEquiv.apply_symm_apply _ _
    have hz : p ∈ LinearMap.ker (lTensor L L φ) := by
      apply LinearMap.mem_ker.mpr
      apply (algebraTensorAlgEquiv (σ := DecompositionVariable m n k r) K L).injective
      rw [bindGeneric_lTensor, hp, hf, map_zero]
    rw [Module.Flat.ker_lTensor_eq L L φ] at hz
    obtain ⟨q, hq⟩ := LinearMap.mem_range.mp hz
    rw [← hp, ← hq]
    clear hq hp hz
    change aeval _ _ = 0
    induction q using TensorProduct.inductionOn with
    | tmul a f =>
      change aeval (tensorCoordinates (fun i j o => algebraMap K L (T i j o)))
        (algebraTensorAlgEquiv K L (lTensor L L (LinearMap.ker φ).subtype (a ⊗ₜ f))) = 0
      have hf' : bind₁ (genericDecomposition K m n k r) f.val = 0 :=
        LinearMap.mem_ker.mp f.property
      simp only [lTensor_tmul, algebraTensorAlgEquiv_tmul, Submodule.subtype_apply, map_smul,
        aeval_eq_eval, evalTensor_map, h f.val hf', map_zero, smul_zero]
    | add p q hp hq => simp only [map_add, hp, hq, add_zero]

/-- Extending the coefficient field preserves border rank. -/
theorem borderRank_map (T : Tensor m n k K) :
    borderRank (fun i j o => algebraMap K L (T i j o)) = borderRank T := by
  apply le_antisymm
  · exact borderRank_le_iff.mpr ((borderRankLE_map_iff (L := L) T).mpr (borderRankLE_borderRank T))
  · exact borderRank_le_iff.mpr ((borderRankLE_map_iff (L := L) T).mp (borderRankLE_borderRank _))

/-- Changes of coordinates by invertible matrices in the three modes give equivalent tensors. -/
theorem Tensor.transform_equivalent {R : Type*} [CommRing R] (T : Tensor m n k R)
    (P : (Matrix (Fin m) (Fin m) R)ˣ) (Q : (Matrix (Fin n) (Fin n) R)ˣ)
    (S : (Matrix (Fin k) (Fin k) R)ˣ) :
    Equivalent (T.transform P.val Q.val S.val) T := by
  refine ⟨⟨P.val, Q.val, S.val, rfl⟩, ⟨(P⁻¹).val, (Q⁻¹).val, (S⁻¹).val, ?_⟩⟩
  simp only [Tensor.transform_transform, Units.inv_mul, Tensor.transform_one]

end OpenTanuki
