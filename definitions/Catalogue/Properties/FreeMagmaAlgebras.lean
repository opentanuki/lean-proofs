import Catalogue.FreeMagmaAlgebras
import Catalogue.Properties.FreeMagmas

/-! The properties of the free magma algebras `R{X_k}` that the record O000631 asserts, for
`k ≥ 1` and a nonzero ring `R`. Both follow from the free magma through the transfer theorems of
the magma algebra: over a nontrivial ring, `R[M]` is associative or commutative exactly when `M`
is (`MagmaAlgebra.isAssociative_iff`, `MagmaAlgebra.isCommutative_iff`). The algebra is not unital
(`not_isUnital`): no product of two words is a letter. -/

namespace Catalogue.FreeMagmaAlgebras

open OpenTanuki Structures Properties

/-- For `k ≥ 1` and a nonzero ring `R`, the free magma algebra `R{X_k}` is not associative:
`([x_1][x_1])[x_1] ≠ [x_1]([x_1][x_1])`. -/
theorem not_isAssociative {k : ℕ} (hk : 0 < k) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsAssociative (FreeMagmaAlgebras k R) := fun h =>
  FreeMagmas.not_isAssociative hk ((MagmaAlgebra.isAssociative_iff R).1 h)

/-- For `k ≥ 1` and a nonzero ring `R`, the free magma algebra `R{X_k}` is not commutative: the
products of `[x_1]` and `[x_1][x_1]` in the two orders differ. -/
theorem not_isCommutative {k : ℕ} (hk : 0 < k) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (FreeMagmaAlgebras k R) := fun h =>
  FreeMagmas.not_isCommutative hk ((MagmaAlgebra.isCommutative_iff R).1 h)

/-- For `k ≥ 1` and a nonzero ring `R`, the free magma algebra `R{X_k}` is not unital: for every
`u`, the coefficient of `[x_1]` in `u[x_1]` is `0`, since no product of two words is the letter
`x_1`. -/
theorem not_isUnital {k : ℕ} (hk : 0 < k) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ Properties.IsUnital (FreeMagmaAlgebras k R) := by
  rintro ⟨u, hu⟩
  have h := congrArg (fun v : FreeMagmaAlgebras k R => v.coeff (FreeMagma.of ⟨0, hk⟩))
    (hu (MonoidAlgebra.single (FreeMagma.of ⟨0, hk⟩) 1)).1
  rw [MonoidAlgebra.coeff_mul_single_of_forall_mul_ne] at h
  · simp at h
  · intro a ha
    simp only [← FreeMagma.mul_eq] at ha
    cases ha

end Catalogue.FreeMagmaAlgebras
