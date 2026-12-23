import Catalogue.MatrixAlgebras
import Mathlib.GroupTheory.Perm.Fin

/-! The polarization of the `3 × 3` permanent: M000111 (Polarization of the 3×3 permanent), a
bilinear map on `3 × 3` matrices given by their entries in row-major order. With rows and columns
counted from `0`, the condition `σ(3) = i` of the record reads `σ 2 = i`. The map is symmetric,
`permanent3Polarization_comm`. -/

namespace Catalogue

/-- The symmetric bilinear map `π_3` on `3 × 3` matrices over `R` with
`z_ij := ∑_{σ, τ ∈ S_3, σ(3) = i, τ(3) = j} x_{σ(1)τ(1)} y_{σ(2)τ(2)}`, all matrices given by their
entries in row-major order. -/
def permanent3Polarization (R : Type*) [CommRing R] :
    (Fin (3 * 3) → R) →ₗ[R] (Fin (3 * 3) → R) →ₗ[R] (Fin (3 * 3) → R) :=
  LinearMap.mk₂ R
    (fun x y o =>
      ∑ σ ∈ Finset.univ.filter fun σ : Equiv.Perm (Fin 3) => σ 2 = (finProdFinEquiv.symm o).1,
        ∑ τ ∈ Finset.univ.filter fun τ : Equiv.Perm (Fin 3) => τ 2 = (finProdFinEquiv.symm o).2,
          x (finProdFinEquiv (σ 0, τ 0)) * y (finProdFinEquiv (σ 1, τ 1)))
    (fun x x' y => by
      funext o
      simp [add_mul, Finset.sum_add_distrib])
    (fun c x y => by
      funext o
      simp [Finset.mul_sum, mul_assoc])
    (fun x y y' => by
      funext o
      simp [mul_add, Finset.sum_add_distrib])
    (fun c x y => by
      funext o
      simp [Finset.mul_sum, mul_left_comm])

/-- The map is symmetric: replacing `σ` and `τ` by `σ ∘ (1 2)` and `τ ∘ (1 2)` exchanges the two
factors of each term, so exchanging the inputs does not change the output. -/
theorem permanent3Polarization_comm (R : Type*) [CommRing R] (x y : Fin (3 * 3) → R) :
    permanent3Polarization R x y = permanent3Polarization R y x := by
  funext o
  simp only [permanent3Polarization, LinearMap.mk₂_apply, Finset.sum_filter]
  refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (0 : Fin 3) 1)) _ _ fun σ => ?_
  have hσ : (σ * Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) 2 = σ 2 := by
    simp [Equiv.swap_apply_of_ne_of_ne]
  simp only [Equiv.coe_mulRight, hσ]
  split_ifs
  · refine Fintype.sum_equiv (Equiv.mulRight (Equiv.swap (0 : Fin 3) 1)) _ _ fun τ => ?_
    have hτ : (τ * Equiv.swap (0 : Fin 3) 1 : Equiv.Perm (Fin 3)) 2 = τ 2 := by
      simp [Equiv.swap_apply_of_ne_of_ne]
    simp only [Equiv.coe_mulRight, hτ]
    split_ifs
    · simp [mul_comm]
    · rfl
  · rfl

end Catalogue
