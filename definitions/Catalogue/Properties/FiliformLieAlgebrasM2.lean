import Catalogue.FiliformLieAlgebrasM2
import Catalogue.Properties.Support.Lie

/-! The properties of the filiform Lie algebras `𝔪_2(n)` that the record O000209 asserts, for every
`n` and every field `F`.

* The bracket is a Lie bracket (`isLie`).
* The bracket of `e_i` and `e_j` is a multiple of `e_{i+j}`, so every product of basis elements
  raises the index and the product is nilpotent (`isNilpotentAlgebra`); hence `𝔪_2(n)` is a
  nilpotent Lie algebra (`isNilpotentLie`). -/

namespace Catalogue

open Properties

namespace FiliformLieAlgebrasM2

/-- The bracket of `𝔪_2(n)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie (n : ℕ) (F : Type*) [Field F] : IsLie (FiliformLieAlgebrasM2 n F) :=
  isLie_of_leibniz (mul_self n F) (leibniz n F)

/-- The product of `𝔪_2(n)` is nilpotent: the bracket of `e_i` and `e_j` is a multiple of
`e_{i+j}`, so every product of basis elements raises the index. -/
theorem isNilpotentAlgebra (n : ℕ) (F : Type*) [Field F] :
    IsNilpotentAlgebra (FiliformLieAlgebrasM2 n F) :=
  StructAlg.isNilpotentAlgebra_of_lt fun a b c h => by
    rw [tensor_eq] at h
    split_ifs at h with hc
    · constructor <;> rw [Fin.lt_def] <;> omega
    · exact absurd rfl h

/-- `𝔪_2(n)` is a nilpotent Lie algebra. -/
theorem isNilpotentLie (n : ℕ) (F : Type*) [Field F] : IsNilpotentLie (FiliformLieAlgebrasM2 n F) :=
  (isNilpotentAlgebra n F).isNilpotentLie fun _ _ => rfl

end FiliformLieAlgebrasM2

end Catalogue
