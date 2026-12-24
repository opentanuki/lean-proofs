import Catalogue.ApolarAlgebras
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the apolar algebras `A_F` that the record O000120 asserts and that are proved
here.

* `A_F` is commutative for every polynomial `F` over every field `K` (`isCommutative`): the
  product of the basis monomials `x^α` and `x^γ` is computed from `(x^{α + γ}) ∘ F`, which is
  symmetric in `α` and `γ`.

The claims that `A_F` is unital, associative, local, and Frobenius rest on the correctness of the
Gaussian elimination that defines its basis and products, which is not proved here. -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal

namespace ApolarAlgebras

/-- `A_F` is commutative for every polynomial `F` over every field `K`: the coordinates of the
product of `x^α` and `x^γ` depend on `α` and `γ` only through `α + γ`. -/
theorem isCommutative (r : ℕ) (K : Type*) [Field K] [DecidableEq K]
    (F : MvPolynomial (Fin r) K) : IsCommutative (ApolarAlgebras r K F) :=
  StructAlg.isCommutative_iff_tensor.2 fun u v w => by
    have hu : (u : ℕ) < (elimination r F.totalDegree (coeffFn r F)).1.length := u.isLt
    have hv : (v : ℕ) < (elimination r F.totalDegree (coeffFn r F)).1.length := v.isLt
    simp only [tensor, entry, table, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem hu, List.getElem?_eq_getElem hv, Option.map_some,
      Option.getD_some, List.zipWith_comm_of_comm Nat.add_comm]

end ApolarAlgebras

end Catalogue
