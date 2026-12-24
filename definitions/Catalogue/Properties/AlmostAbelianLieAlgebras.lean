import Catalogue.AlmostAbelianLieAlgebras
import Catalogue.Properties.Support.Lie

/-! The properties of the almost-abelian Lie algebras `F ⋉_D F^{d-1}` that the record O000206
asserts, for every `d`, every field `F`, and every `(d - 1) × (d - 1)` matrix `D` over `F`.

* The bracket is a Lie bracket (`isLie`), and it is alternating (`isAnticommutative`). -/

namespace Catalogue

open Properties

namespace AlmostAbelianLieAlgebras

/-- The bracket of `F ⋉_D F^{d-1}` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie (d : ℕ) (F : Type*) [Field F] (D : Matrix (Fin (d - 1)) (Fin (d - 1)) F) :
    IsLie (AlmostAbelianLieAlgebras d F D) :=
  isLie_of_leibniz (mul_self d F D) (leibniz d F D)

/-- The bracket of `F ⋉_D F^{d-1}` is alternating: `[x, x] = 0`. -/
theorem isAnticommutative (d : ℕ) (F : Type*) [Field F] (D : Matrix (Fin (d - 1)) (Fin (d - 1)) F) :
    IsAnticommutative (AlmostAbelianLieAlgebras d F D) :=
  mul_self d F D

end AlmostAbelianLieAlgebras

end Catalogue
