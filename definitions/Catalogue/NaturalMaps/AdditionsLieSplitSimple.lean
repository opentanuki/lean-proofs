import Catalogue.Support.NaturalMaps
import Catalogue.SplitSimpleLieAlgebras
import Catalogue.TruncatedCurrentLieAlgebras

/-! Lean definitions of the addition maps of the split simple and truncated current Lie algebras: M003460 (Split simple Lie algebra addition), M003461 (Truncated current Lie algebra addition). Each map is the polynomial
map `(x, y) ↦ x + y` in the coordinates of the basis of its algebra. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Polynomial Finset
open SplitSimpleLieAlgebras

/-- Split simple Lie algebra addition (M003460), `(x, y) ↦ x + y` in the split simple Lie algebras (O000202):
output coordinate `k` is `x_k + y_k` in the basis `SplitSimpleLieAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def splitSimpleLieAlgebraAddition (Φ : CartanType) (F : Type*) [Field F] [CharZero F] :
    Fin (dim Φ) → MvPolynomial (Fin ((dim Φ) + (dim Φ))) F :=
  basisAddition (SplitSimpleLieAlgebras.basis Φ F)

/-- Truncated current Lie algebra addition (M003461), `(x, y) ↦ x + y` in the truncated current Lie algebras of split simple type (O000203):
output coordinate `k` is `x_k + y_k` in the basis `TruncatedCurrentLieAlgebras.basis`, in the variables of `x`
followed by those of `y`. -/
noncomputable def truncatedCurrentLieAlgebraAddition (Φ : CartanType) (ℓ : ℕ) (F : Type*) [Field F] [CharZero F] :
    Fin (ℓ * dim Φ) → MvPolynomial (Fin ((ℓ * dim Φ) + (ℓ * dim Φ))) F :=
  basisAddition (TruncatedCurrentLieAlgebras.basis Φ ℓ F)

end Catalogue
