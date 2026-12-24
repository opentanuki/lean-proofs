import Catalogue.FiliformLieAlgebrasM1
import Catalogue.Properties.Support.Lie

/-! The properties of the even-dimensional graded filiform Lie algebras `𝔪_1(2k)` that the record
O000210 asserts, for every `k` and every field `F`.

* The bracket is a Lie bracket (`isLie`).
* With the degree `1` for `e_1` and `i - 1` for `e_i` with `i ≥ 2`, the bracket of two basis
  elements is a multiple of the basis element whose degree is the sum of theirs, so every product
  of basis elements raises the index and the product is nilpotent (`isNilpotentAlgebra`); hence
  `𝔪_1(2k)` is a nilpotent Lie algebra (`isNilpotentLie`). -/

namespace Catalogue

open Properties

namespace FiliformLieAlgebrasM1

/-- The bracket of `𝔪_1(2k)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie (k : ℕ) (F : Type*) [Field F] : IsLie (FiliformLieAlgebrasM1 k F) :=
  isLie_of_leibniz (mul_self k F) (leibniz k F)

/-- The product of `𝔪_1(2k)` is nilpotent: every product of basis elements raises the index. -/
theorem isNilpotentAlgebra (k : ℕ) (F : Type*) [Field F] :
    IsNilpotentAlgebra (FiliformLieAlgebrasM1 k F) :=
  StructAlg.isNilpotentAlgebra_of_lt fun a b c h => by
    rw [tensor_eq'] at h
    split_ifs at h with hc
    · have ha := degree_pos a
      have hb := degree_pos b
      have ha' : (a : ℕ) ≤ degree a := by unfold degree; split_ifs <;> omega
      have hb' : (b : ℕ) ≤ degree b := by unfold degree; split_ifs <;> omega
      constructor <;> rw [Fin.lt_def] <;> omega
    · exact absurd rfl h

/-- `𝔪_1(2k)` is a nilpotent Lie algebra. -/
theorem isNilpotentLie (k : ℕ) (F : Type*) [Field F] : IsNilpotentLie (FiliformLieAlgebrasM1 k F) :=
  (isNilpotentAlgebra k F).isNilpotentLie fun _ _ => rfl

end FiliformLieAlgebrasM1

end Catalogue
