import Catalogue.NortonAlgebrasBilinearFormsGraphs
import Catalogue.Properties.Support.Nonassociative

/-! The property of the Norton algebras `N(H_q(d, e), V_i)` that the record O000226 asserts: the
algebra is commutative over every field (`isCommutative`), since `ψ_B ⋆ ψ_C` depends only on the
sum `B + C`. -/

namespace Catalogue.NortonAlgebrasBilinearFormsGraphs

open Properties

/-- For all `d`, `e`, `i`, every finite field `K` with `q` elements given by a listing `σ`, and
every field `F`, the Norton algebra `N(H_q(d, e), V_i)` is commutative. -/
theorem isCommutative (d e i q : ℕ) (K : Type*) [Field K] [DecidableEq K] (σ : Fin q ≃ K)
    (F : Type*) [Field F] : IsCommutative (NortonAlgebrasBilinearFormsGraphs d e i q K σ F) :=
  StructAlg.isCommutative_iff_tensor.2 fun a b c => by
    simp only [tensor, add_comm (matrix d e i q σ a)]

end Catalogue.NortonAlgebrasBilinearFormsGraphs
