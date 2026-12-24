import Catalogue.NullFiliformZinbielAlgebras
import Catalogue.Properties.Support.Nonassociative

/-! The properties of the null-filiform Zinbiel algebras `Z^d_1` that the record O000246 asserts.

* `Z^d_1` is nilpotent over every field (`isNilpotentAlgebra`): with the weight `i` on `e_i`, the
  product `e_i e_j = binom(i + j - 1, j) e_{i+j}` adds the weights, so every product of `d + 1`
  elements vanishes.
* `Z^d_1` is not commutative for `d ≥ 3` over every field (`not_isCommutative`), since
  `e_1 e_2 = e_3` while `e_2 e_1 = 2 e_3`. -/

namespace Catalogue.NullFiliformZinbielAlgebras

open Properties Nonassoc

/-- For every `d` and every field `F`, the null-filiform Zinbiel algebra `Z^d_1` is nilpotent: every
product of `d + 1` elements vanishes. -/
theorem isNilpotentAlgebra (d : ℕ) (F : Type*) [Field F] :
    IsNilpotentAlgebra (NullFiliformZinbielAlgebras d F) :=
  StructAlg.isNilpotentAlgebra_of_weight (fun a => (a : ℕ) + 1) (fun _ => by omega)
    (fun a b c h => by
      simp only [tensor] at h
      split_ifs at h with h1
      · omega
      · exact absurd rfl h)
    d (fun k => by have := k.2; omega)

/-- For every `d ≥ 3` and every field `F`, `Z^d_1` is not commutative: `e_1 e_2 = e_3`, while
`e_2 e_1 = 2 e_3`. -/
theorem not_isCommutative {d : ℕ} (hd : 3 ≤ d) (F : Type*) [Field F] :
    ¬IsCommutative (NullFiliformZinbielAlgebras d F) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 3 := ⟨d - 3, by omega⟩
  refine not_isCommutative_of_tensor 0 1 2 fun h => one_ne_zero (α := F) ?_
  simp [tensor] at h
  linear_combination -h

end Catalogue.NullFiliformZinbielAlgebras
