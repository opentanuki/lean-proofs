import Catalogue.GraphLieAlgebras
import Catalogue.Properties.Support.Lie

/-! The properties of the two-step nilpotent Lie algebras `𝔫_G(F)` of graphs that the record
O000208 asserts, for every finite simple graph `G` and every field `F`.

* The bracket is a Lie bracket (`isLie`).
* Every product of basis elements is a combination of the `z_{ij}`, which bracket to zero with
  every basis element, so every product of three elements vanishes (`isNilpotentAlgebra`), and
  `𝔫_G(F)` is a nilpotent Lie algebra (`isNilpotentLie`). -/

namespace Catalogue

open Properties

namespace GraphLieAlgebras

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- The bracket of `𝔫_G(F)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie (F : Type*) [Field F] : IsLie (GraphLieAlgebras G F) :=
  isLie_of_leibniz (mul_self G F) (leibniz G F)

/-- Every product of three elements of `𝔫_G(F)`, in either bracketing, vanishes, so the product is
nilpotent. -/
theorem isNilpotentAlgebra (F : Type*) [Field F] : IsNilpotentAlgebra (GraphLieAlgebras G F) :=
  StructAlg.isNilpotentAlgebra_of_central fun a b c h k l => tensor_central G F a b c h k l

/-- `𝔫_G(F)` is a nilpotent Lie algebra. -/
theorem isNilpotentLie (F : Type*) [Field F] : IsNilpotentLie (GraphLieAlgebras G F) :=
  (isNilpotentAlgebra G F).isNilpotentLie fun _ _ => rfl

end GraphLieAlgebras

end Catalogue
