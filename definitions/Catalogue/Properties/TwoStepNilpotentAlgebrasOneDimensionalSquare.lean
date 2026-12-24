import Catalogue.TwoStepNilpotentAlgebrasOneDimensionalSquare
import Catalogue.Properties.Support.Nonassociative

/-! The properties of the two-step nilpotent algebras `N(B)` with one-dimensional square that the
record O000256 asserts, for every `d`, every field `F`, and every bilinear form `B`.

* `N(B)` is nilpotent (`isNilpotentAlgebra`): with the weight `1` on `v_1, …, v_{d-1}` and `2` on
  `z`, the products `v_i v_j = B(v_i, v_j) z` do not lower the weight, so every product of three
  elements vanishes.
* `N(B)` is associative (`isAssociative`), since both `(xy)w` and `x(yw)` vanish. -/

namespace Catalogue.TwoStepNilpotentAlgebrasOneDimensionalSquare

open Properties

/-- For every `d`, every field `F`, and every `(d - 1) × (d - 1)` matrix `B` over `F`, the
two-step nilpotent algebra `N(B)` is nilpotent: every product of three elements vanishes. -/
theorem isNilpotentAlgebra (d : ℕ) (F : Type*) [Field F]
    (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F) :
    IsNilpotentAlgebra (TwoStepNilpotentAlgebrasOneDimensionalSquare d F B) :=
  StructAlg.isNilpotentAlgebra_of_weight (fun a => if (a : ℕ) < d - 1 then 1 else 2)
    (fun a => by split_ifs <;> omega)
    (fun a b c h => by
      simp only [tensor] at h
      split_ifs at h with h1
      · simp only [h1.1, h1.2.1, ↓reduceIte, h1.2.2, lt_irrefl]
        omega
      · exact absurd rfl h)
    2 (fun k => by split_ifs <;> omega)

/-- For every `d`, every field `F`, and every `(d - 1) × (d - 1)` matrix `B` over `F`, `N(B)` is
associative: `(xy)w = 0 = x(yw)`. -/
theorem isAssociative (d : ℕ) (F : Type*) [Field F] (B : Matrix (Fin (d - 1)) (Fin (d - 1)) F) :
    IsAssociative (TwoStepNilpotentAlgebrasOneDimensionalSquare d F B) :=
  isAssociative_iff.2 (mul_assoc d F B)

end Catalogue.TwoStepNilpotentAlgebrasOneDimensionalSquare
