import Catalogue.MinusTypeOrthogonalGroupsOverFiniteFields
import Catalogue.Properties.Support.GroupFamilies

/-! The properties of the minus-type orthogonal groups `O^-_{2n}(q)` that the record O000736 asserts
and that are proved here: the group is not abelian. In Lean `O^-_{2n}(K)` is the isometry group of
the form `x_1 y_1 + ⋯ + x_{n-1} y_{n-1} + z_1^2 + z_1 z_2 + a z_2^2` on the coordinates indexed by
`(Fin (n - 1) ⊕ Fin (n - 1)) ⊕ Fin 2`, where `X^2 + X + a` has no root in `K`, so that `a ≠ 0`.

On the anisotropic plane of `z_1, z_2` the form is the norm `N(z_1 - z_2 ω)` of the field
`K(ω)` with `ω^2 + ω + a = 0`. The conjugation `ω ↦ -1 - ω` gives the isometry `σ` with
`(z_1, z_2) ↦ (z_1 + z_2, -z_2)`, and the multiplication by the element `ω̄ / ω` of norm one gives the
isometry `μ` with `(z_1, z_2) ↦ ((a⁻¹ - 1) z_1 + z_2, -a⁻¹ z_1 - z_2)`. Acting on these two
coordinates and fixing the others, `σ` and `μ` do not commute. -/

namespace Catalogue.MinusTypeOrthogonalGroupsOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies Matrix

variable (n : ℕ) (K : Type) [Field K] (a : K)

/-- The matrix `diag(1, M)` that acts by `M` on the coordinates `z_1, z_2` and fixes the others. -/
def onPlane (M : Matrix (Fin 2) (Fin 2) K) :
    Matrix ((Fin (n - 1) ⊕ Fin (n - 1)) ⊕ Fin 2) ((Fin (n - 1) ⊕ Fin (n - 1)) ⊕ Fin 2) K :=
  fromBlocks 1 0 0 M

/-- The matrices `diag(1, M)` multiply as the matrices `M` do. -/
theorem onPlane_mul (M N : Matrix (Fin 2) (Fin 2) K) :
    onPlane n K M * onPlane n K N = onPlane n K (M * N) := by
  simp [onPlane, fromBlocks_multiply]

/-- A matrix of the plane that preserves `z_1^2 + z_1 z_2 + a z_2^2` gives an isometry of the form of
`O^-_{2n}(K)`. -/
theorem onPlane_isometry (M : Matrix (Fin 2) (Fin 2) K)
    (hM : ∀ z : Fin 2 → K, (M *ᵥ z) 0 ^ 2 + (M *ᵥ z) 0 * (M *ᵥ z) 1 + a * (M *ᵥ z) 1 ^ 2 =
      z 0 ^ 2 + z 0 * z 1 + a * z 1 ^ 2)
    (v : (Fin (n - 1) ⊕ Fin (n - 1)) ⊕ Fin 2 → K) :
    MinusTypeOrthogonalGroups.form n K a (onPlane n K M *ᵥ v) =
      MinusTypeOrthogonalGroups.form n K a v := by
  have hv : v = Sum.elim (v ∘ Sum.inl) (v ∘ Sum.inr) := by ext (i | i) <;> rfl
  have h := hM (v ∘ Sum.inr)
  rw [onPlane, hv, fromBlocks_mulVec]
  simp only [MinusTypeOrthogonalGroups.form, Matrix.zero_mulVec, add_zero, zero_add,
    Matrix.one_mulVec, Sum.elim_inl, Sum.elim_inr, Sum.elim_comp_inl, Sum.elim_comp_inr,
    Function.comp_apply] at h ⊢
  rw [add_assoc, add_assoc, add_assoc, add_assoc, ← add_assoc ((M *ᵥ _) 0 ^ 2), h]
  ring

/-- The conjugation `σ` of the plane: `(z_1, z_2) ↦ (z_1 + z_2, -z_2)`. -/
def sigmaMat : Matrix (Fin 2) (Fin 2) K := !![1, 1; 0, -1]

/-- The multiplication `μ` by an element of norm one: `(z_1, z_2) ↦ ((a⁻¹ - 1) z_1 + z_2, -a⁻¹ z_1 - z_2)`. -/
def muMat : Matrix (Fin 2) (Fin 2) K := !![a⁻¹ - 1, 1; -a⁻¹, -1]

/-- The inverse of `μ`. -/
def muInv : Matrix (Fin 2) (Fin 2) K := !![-1, -1; a⁻¹, a⁻¹ - 1]

/-- The conjugation `σ` is an involution. -/
theorem sigmaMat_mul_self : sigmaMat K * sigmaMat K = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [sigmaMat, Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrices of `μ` and `μ⁻¹` are inverse. -/
theorem muMat_mul_muInv : muMat K a * muInv K a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [muMat, muInv, Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrices of `μ⁻¹` and `μ` are inverse. -/
theorem muInv_mul_muMat : muInv K a * muMat K a = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [muMat, muInv, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Let `X^2 + X + a` have no root in `K`. Then `a ≠ 0`, since `0` would be a root. -/
theorem ne_zero_of_noRoot (ha : ∀ x : K, x ^ 2 + x + a ≠ 0) : a ≠ 0 := fun h =>
  ha 0 (by simp [h])

/-- The conjugation `σ` as an element of `O^-_{2n}(K)`. -/
def sigma : MinusTypeOrthogonalGroupsOverFiniteFields n K a :=
  ⟨⟨onPlane n K (sigmaMat K), onPlane n K (sigmaMat K),
      by rw [onPlane_mul, sigmaMat_mul_self]; simp [onPlane, fromBlocks_one],
      by rw [onPlane_mul, sigmaMat_mul_self]; simp [onPlane, fromBlocks_one]⟩,
    onPlane_isometry n K a _ fun z => by
      simp [sigmaMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring⟩

/-- The multiplication `μ` as an element of `O^-_{2n}(K)`, for `a ≠ 0`. -/
def mu (ha : a ≠ 0) : MinusTypeOrthogonalGroupsOverFiniteFields n K a :=
  ⟨⟨onPlane n K (muMat K a), onPlane n K (muInv K a),
      by rw [onPlane_mul, muMat_mul_muInv]; simp [onPlane, fromBlocks_one],
      by rw [onPlane_mul, muInv_mul_muMat]; simp [onPlane, fromBlocks_one]⟩,
    onPlane_isometry n K a _ fun z => by
      simp only [muMat, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
        Matrix.cons_val_fin_one]
      field_simp
      ring⟩

/-- For `a ≠ 0` the isometries `σ` and `μ` do not commute: the entries of `σμ` and `μσ` at the
coordinates `z_1, z_1` are `-1` and `a⁻¹ - 1`. -/
theorem sigma_mul_mu_ne (ha : a ≠ 0) : sigma n K a * mu n K a ha ≠ mu n K a ha * sigma n K a :=
  fun h => by
  have h1 := congrArg (fun g : MinusTypeOrthogonalGroupsOverFiniteFields n K a =>
    (g.val.val : Matrix _ _ K) (Sum.inr 0) (Sum.inr 0)) h
  simp only [Subgroup.coe_mul, Units.val_mul, sigma, mu, onPlane_mul] at h1
  simp [onPlane, sigmaMat, muMat] at h1
  exact ha h1

/-- Let `X^2 + X + a` have no root in `K`. Then `O^-_{2n}(K)` is not abelian: the conjugation and the
multiplication by an element of norm one of the anisotropic plane do not commute. -/
theorem not_isCommutative (ha : ∀ x : K, x ^ 2 + x + a ≠ 0) :
    ¬ IsCommutative (MinusTypeOrthogonalGroupsOverFiniteFields n K a) :=
  not_isCommutative_of_mul_ne (sigma_mul_mu_ne n K a (ne_zero_of_noRoot K a ha))

end Catalogue.MinusTypeOrthogonalGroupsOverFiniteFields
