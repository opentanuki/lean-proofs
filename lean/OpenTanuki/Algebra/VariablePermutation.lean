import OpenTanuki.Algebra.CoordinateDerivations

/-! Renaming the variables of a field of rational functions and of its algebraic closure.

Let `K` be a field and let `e : σ ≃ τ` be a bijection between two sets of variables. Renaming
each variable `z_j` to `z_{e j}` is an isomorphism of polynomial rings `K[z_σ] ≅ K[z_τ]` over `K`.
It maps nonzero polynomials to nonzero polynomials, so it extends to an isomorphism
`K(z_σ) ≅ K(z_τ)` of the fields of rational functions. An isomorphism of fields extends to an
isomorphism of their algebraic closures. This extension is not unique, but every extension fixes
`K` and maps the variable `z_j` to `z_{e j}`.

For `σ = τ` a permutation of the variables therefore gives a field automorphism of the algebraic
closure of `K(z)`. It fixes `K` and permutes the variables as the permutation does.
-/

namespace OpenTanuki

open MvPolynomial

universe u v w

variable (K : Type u) [Field K] {σ : Type v} {τ : Type w}

/-- The isomorphism `K(z_σ) ≅ K(z_τ)` of fields of rational functions over `K` that renames each
variable `z_j` to `z_{e j}`, for a bijection `e : σ ≃ τ`. -/
noncomputable def ratFuncRename (e : σ ≃ τ) :
    FractionRing (MvPolynomial σ K) ≃ₐ[K] FractionRing (MvPolynomial τ K) :=
  IsFractionRing.algEquivOfAlgEquiv (renameEquiv K e)

/-- Renaming the variables of a rational function that is a polynomial `f` gives the polynomial
`f` with each variable `z_j` replaced by `z_{e j}`. -/
@[simp] theorem ratFuncRename_algebraMap (e : σ ≃ τ) (f : MvPolynomial σ K) :
    ratFuncRename K e (algebraMap _ _ f) = algebraMap _ _ (rename e f) := by
  simp [ratFuncRename]

/-- The isomorphism of the algebraic closures of `K(z_σ)` and `K(z_τ)` over `K` that maps each
variable `z_j` to `z_{e j}`, for a bijection `e : σ ≃ τ`. It extends the renaming isomorphism of
the fields of rational functions. -/
noncomputable def closureRename (e : σ ≃ τ) : RatFuncClosure K σ ≃ₐ[K] RatFuncClosure K τ :=
  AlgEquiv.ofRingEquiv
    (f := IsAlgClosure.equivOfEquiv (RatFuncClosure K σ) (RatFuncClosure K τ)
      (ratFuncRename K e).toRingEquiv) fun c => by
    rw [IsScalarTower.algebraMap_apply K (FractionRing (MvPolynomial σ K)) (RatFuncClosure K σ),
      IsAlgClosure.equivOfEquiv_algebraMap,
      IsScalarTower.algebraMap_apply K (FractionRing (MvPolynomial τ K)) (RatFuncClosure K τ)]
    congr 1
    exact (ratFuncRename K e).commutes c

/-- The isomorphism `closureRename K e` extends the renaming of rational functions. -/
theorem closureRename_algebraMap (e : σ ≃ τ) (f : FractionRing (MvPolynomial σ K)) :
    closureRename K e (algebraMap _ _ f) = algebraMap _ _ (ratFuncRename K e f) :=
  IsAlgClosure.equivOfEquiv_algebraMap _ _ _ f

/-- The isomorphism `closureRename K e` maps the variable `z_j` to `z_{e j}`. -/
@[simp] theorem closureRename_closureVar (e : σ ≃ τ) (j : σ) :
    closureRename K e (closureVar K σ j) = closureVar K τ (e j) := by
  rw [closureVar, closureRename_algebraMap, ratFuncRename_algebraMap, rename_X]
  rfl

/-- The inverse of `closureRename K e` maps the variable `z_k` to `z_{e⁻¹ k}`. -/
@[simp] theorem closureRename_symm_closureVar (e : σ ≃ τ) (k : τ) :
    (closureRename K e).symm (closureVar K τ k) = closureVar K σ (e.symm k) := by
  rw [AlgEquiv.symm_apply_eq, closureRename_closureVar, Equiv.apply_symm_apply]

end OpenTanuki
