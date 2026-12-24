import Catalogue.NortonAlgebrasHammingGraphs
import Catalogue.Properties.Support.Nonassociative

/-! The property of the Norton algebras `N(H(n, q), V_i)` that the record O000227 asserts: the
algebra is commutative over every field (`isCommutative`), since `χ_a ⋆ χ_b` depends only on the
letterwise sum `a + b` modulo `q`, which does not depend on the order of `a` and `b`
(`add_comm'`). -/

namespace Catalogue.NortonAlgebrasHammingGraphs

open Properties

/-- The letterwise sum of words modulo `q` is commutative. -/
theorem add_comm' (q : ℕ) (u v : List ℕ) : add q u v = add q v u := by
  unfold add
  rw [List.zipWith_comm]
  congr 1
  funext s t
  rw [Nat.add_comm]

/-- For all `n`, `q`, and `i` and every field `F`, the Norton algebra `N(H(n, q), V_i)` is
commutative. -/
theorem isCommutative (n q i : ℕ) (F : Type*) [Field F] :
    IsCommutative (NortonAlgebrasHammingGraphs n q i F) :=
  StructAlg.isCommutative_iff_tensor.2 fun a b c => by
    simp only [tensor]
    rw [add_comm' q (word n q i a)]

end Catalogue.NortonAlgebrasHammingGraphs
