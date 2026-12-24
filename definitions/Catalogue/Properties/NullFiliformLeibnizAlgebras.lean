import Catalogue.NullFiliformLeibnizAlgebras
import Catalogue.Properties.Support.Nonassociative

/-! The properties of the null-filiform Leibniz algebras `NF_n` that the record O000245 asserts.

* `NF_n` is nilpotent over every field (`isNilpotentAlgebra`): with the weight `i` on `e_i`, the
  only products `e_i e_1 = e_{i+1}` add the weights, so every product of `n + 1` elements vanishes.
* `NF_n` is not associative for `n ≥ 3` over every field (`not_isAssociative`), since
  `(e_1 e_1) e_1 = e_3` while `e_1 (e_1 e_1) = e_1 e_2 = 0`. -/

namespace Catalogue.NullFiliformLeibnizAlgebras

open Properties Nonassoc

/-- For every `n` and every field `F`, the null-filiform Leibniz algebra `NF_n` is nilpotent: every
product of `n + 1` elements vanishes. -/
theorem isNilpotentAlgebra (n : ℕ) (F : Type*) [Field F] :
    IsNilpotentAlgebra (NullFiliformLeibnizAlgebras n F) :=
  StructAlg.isNilpotentAlgebra_of_weight (fun a => (a : ℕ) + 1) (fun _ => by omega)
    (fun a b c h => by
      simp only [tensor] at h
      split_ifs at h with h1
      · omega
      · exact absurd rfl h)
    n (fun k => by have := k.2; omega)

/-- For every `n ≥ 3` and every field `F`, `NF_n` is not associative: `(e_1 e_1) e_1 = e_3`, while
`e_1 (e_1 e_1) = e_1 e_2 = 0`. -/
theorem not_isAssociative {n : ℕ} (hn : 3 ≤ n) (F : Type*) [Field F] :
    ¬IsAssociative (NullFiliformLeibnizAlgebras n F) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  refine not_isAssociative_of_tensor 0 0 0 2 ?_
  simp [tensor, Fin.sum_univ_succ]

end Catalogue.NullFiliformLeibnizAlgebras
