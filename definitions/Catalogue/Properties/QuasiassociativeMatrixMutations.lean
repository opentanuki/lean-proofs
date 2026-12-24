import Catalogue.QuasiassociativeMatrixMutations
import Catalogue.Properties.Support.Nonassociative

/-! The properties of the mutations `M_n(F)^(λ)` of the full matrix algebras, with the product
`X ·_λ Y := λ XY + (1 - λ) YX`, that the record O000234 asserts, for every `n`, every field `F`,
and every `λ ∈ F`.

* `M_n(F)^(λ)` is unital (`isUnital`), with the identity matrix as identity.
* `M_n(F)^(λ)` is flexible (`isFlexible`): both `(X ·_λ Y) ·_λ X` and `X ·_λ (Y ·_λ X)` expand to
  `(λ^2 + (1 - λ)^2) XYX + λ(1 - λ)(YX^2 + X^2Y)`. -/

namespace Catalogue.QuasiassociativeMatrixMutations

open Properties

/-- For every `n`, every field `F`, and every `λ ∈ F`, the mutation `M_n(F)^(λ)` is unital, with
the identity matrix as identity. -/
theorem isUnital (n : ℕ) (F : Type*) [Field F] (lam : F) :
    Properties.IsUnital (QuasiassociativeMatrixMutations n F lam) :=
  ⟨⟨identity n F lam, fun x => ⟨identity_mul n F lam x, mul_identity n F lam x⟩⟩⟩

/-- For every `n`, every field `F`, and every `λ ∈ F`, the mutation `M_n(F)^(λ)` is flexible:
`(X ·_λ Y) ·_λ X = X ·_λ (Y ·_λ X)`. -/
theorem isFlexible (n : ℕ) (F : Type*) [Field F] (lam : F) :
    IsFlexible (QuasiassociativeMatrixMutations n F lam) := fun x y => by
  apply denseOfCoords_injective n n
  simp only [toMatrix_mul, smul_mul_assoc, mul_smul_comm, add_mul, mul_add, smul_add, smul_smul,
    mul_assoc]
  module

end Catalogue.QuasiassociativeMatrixMutations
