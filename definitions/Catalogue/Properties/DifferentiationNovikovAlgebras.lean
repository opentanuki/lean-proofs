import Catalogue.DifferentiationNovikovAlgebras
import Catalogue.Properties.Support.Nonassociative

/-! The property of the differentiation Novikov algebras on `F[x]/(x^p)` that the record O000243
asserts: the algebra is not commutative (`not_isCommutative`), since `1 ∘ x = 1` while
`x ∘ 1 = 0`. -/

namespace Catalogue.DifferentiationNovikovAlgebras

open Properties Nonassoc

/-- For every prime `p` and every field `F` of characteristic `p`, the differentiation Novikov
algebra on `F[x]/(x^p)` is not commutative: `1 ∘ x = 1`, while `x ∘ 1 = 0`. -/
theorem not_isCommutative (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    ¬IsCommutative (DifferentiationNovikovAlgebras p F) := by
  have hp := (Fact.out : p.Prime).two_le
  refine not_isCommutative_of_tensor ⟨0, by omega⟩ ⟨1, by omega⟩ ⟨0, by omega⟩ ?_
  simp [tensor]

end Catalogue.DifferentiationNovikovAlgebras
