import Catalogue.EvolutionAlgebras
import Catalogue.Properties.Support.Nonassociative

/-! The property of the evolution algebras `E(A)` that the record O000252 asserts: `E(A)` is
commutative over every field and for every matrix `A` (`isCommutative`), since `e_i e_j` is
`∑ k, a_ik e_k` for `i = j` and `0` otherwise, which does not depend on the order of the
factors. -/

namespace Catalogue.EvolutionAlgebras

open Properties

/-- For every `d`, every field `F`, and every `d × d` matrix `A` over `F`, the evolution algebra
`E(A)` is commutative. -/
theorem isCommutative (d : ℕ) (F : Type*) [Field F] (A : Matrix (Fin d) (Fin d) F) :
    IsCommutative (EvolutionAlgebras d F A) :=
  StructAlg.isCommutative_iff_tensor.2 fun i j k => by
    simp only [tensor]
    split_ifs with h1 h2 h2
    · rw [h1]
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl

end Catalogue.EvolutionAlgebras
