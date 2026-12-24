import Catalogue.TruncatedPositiveWittAlgebras
import Catalogue.Properties.Support.Lie

/-! The properties of the truncated positive Witt algebras `V_n` that the record O000211 asserts,
for every `n` and every field `F`.

* The bracket is a Lie bracket (`isLie`).
* The bracket of `e_i` and `e_j` is a multiple of `e_{i+j}`, so every product of basis elements
  raises the index and the product is nilpotent (`isNilpotentAlgebra`); hence `V_n` is a nilpotent
  Lie algebra (`isNilpotentLie`). -/

namespace Catalogue

open Properties

namespace TruncatedPositiveWittAlgebras

/-- The bracket of `V_n` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie (n : ℕ) (F : Type*) [Field F] : IsLie (TruncatedPositiveWittAlgebras n F) :=
  isLie_of_leibniz (mul_self n F) (leibniz n F)

/-- The product of `V_n` is nilpotent: the bracket of `e_i` and `e_j` is a multiple of `e_{i+j}`,
so every product of basis elements raises the index. -/
theorem isNilpotentAlgebra (n : ℕ) (F : Type*) [Field F] :
    IsNilpotentAlgebra (TruncatedPositiveWittAlgebras n F) :=
  StructAlg.isNilpotentAlgebra_of_lt fun a b c h => by
    rw [tensor_eq] at h
    split_ifs at h with hc
    · constructor <;> rw [Fin.lt_def] <;> omega
    · exact absurd rfl h

/-- `V_n` is a nilpotent Lie algebra. -/
theorem isNilpotentLie (n : ℕ) (F : Type*) [Field F] :
    IsNilpotentLie (TruncatedPositiveWittAlgebras n F) :=
  (isNilpotentAlgebra n F).isNilpotentLie fun _ _ => rfl

end TruncatedPositiveWittAlgebras

end Catalogue
