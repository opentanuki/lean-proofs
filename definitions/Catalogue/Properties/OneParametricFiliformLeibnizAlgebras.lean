import Catalogue.OneParametricFiliformLeibnizAlgebras
import Catalogue.Properties.Support.Nonassociative

/-! The property of the one-parametric filiform Leibniz algebras `F_n(θ)` that the record O000244
asserts: for `n ≥ 3`, `F_n(θ)` is nilpotent over every field and for every `θ`
(`isNilpotentAlgebra`). With the weight `1` on `e_1` and `i - 1` on `e_i` for `i ≥ 2`, the products
`e_i e_1 = e_{i+1}` and `e_1 e_2 = θ e_n` do not lower the weight, and no weight exceeds `n - 1`. -/

namespace Catalogue.OneParametricFiliformLeibnizAlgebras

open Properties Nonassoc

/-- For every `n ≥ 3`, every field `F`, and every `θ ∈ F`, the filiform Leibniz algebra `F_n(θ)` is
nilpotent: every product of `n` elements vanishes. -/
theorem isNilpotentAlgebra {n : ℕ} (hn : 3 ≤ n) (F : Type*) [Field F] (θ : F) :
    IsNilpotentAlgebra (OneParametricFiliformLeibnizAlgebras n F θ) :=
  StructAlg.isNilpotentAlgebra_of_weight (fun a => if (a : ℕ) = 0 then 1 else (a : ℕ))
    (fun a => by split_ifs <;> omega)
    (fun a b c h => by
      simp only [tensor] at h
      split_ifs at h with h1 h2
      · split_ifs <;> omega
      · split_ifs <;> omega
      · exact absurd rfl h)
    (n - 1) (fun k => by have := k.2; split_ifs <;> omega)

end Catalogue.OneParametricFiliformLeibnizAlgebras
