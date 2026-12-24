import Catalogue.TruncatedDirichletConvolutionAlgebras
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the truncated Dirichlet convolution algebras `D_n(R)` that the record O000115
asserts.

* `D_n(R)` is unital, with identity `e_1` (`isUnital`), associative (`isAssociative`), and
  commutative (`isCommutative`), over every commutative ring `R`.
* For `n ≥ 1`, `D_n(K)` is local over every field `K` (`isLocal`): with the weight `a - 1` on the
  basis element `e_a`, the product `e_a e_b = e_{ab}` does not lower weights, since
  `(a - 1) + (b - 1) ≤ ab - 1`, and `e_1` is the only basis element of weight `0`. -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf

namespace TruncatedDirichletConvolutionAlgebras

/-- `D_n(R)` is unital, with identity `e_1`, over every commutative ring `R`. -/
theorem isUnital (n : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (TruncatedDirichletConvolutionAlgebras n R) :=
  isUnital_ring

/-- `D_n(R)` is associative over every commutative ring `R`. -/
theorem isAssociative (n : ℕ) (R : Type*) [CommRing R] :
    IsAssociative (TruncatedDirichletConvolutionAlgebras n R) :=
  isAssociative_ring

/-- `D_n(R)` is commutative over every commutative ring `R`, since `e_a e_b = e_{ab} = e_b e_a`. -/
theorem isCommutative (n : ℕ) (R : Type*) [CommRing R] :
    IsCommutative (TruncatedDirichletConvolutionAlgebras n R) :=
  StructAlg.isCommutative_iff_tensor.2 fun a b c => by
    simp only [tensor, mul_comm ((a : ℕ) + 1)]

/-- The product `e_a e_b = e_{ab}` does not lower the weight `a - 1` of `e_a`:
`(a - 1) + (b - 1) ≤ ab - 1`. -/
theorem tensor_weight {n : ℕ} {K : Type*} [Field K] (a b c : Fin n) (h : tensor n K a b c ≠ 0) :
    (a : ℕ) + b ≤ c := by
  simp only [tensor, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at h
  nlinarith [Nat.zero_le ((a : ℕ) * b)]

/-- For `n ≥ 1`, `D_n(K)` is local over every field `K`: the span of the `e_a` with `a ≥ 2` is a
nilpotent ideal whose quotient is `K`. -/
theorem isLocal {n : ℕ} (hn : 0 < n) (K : Type*) [Field K] :
    IsLocal (TruncatedDirichletConvolutionAlgebras n K) :=
  isLocal_of_weight_field _ _ _ _ ⟨0, hn⟩ (fun k => by
      show (if (k : ℕ) = 0 then (1 : K) else 0) = _
      simp only [Fin.ext_iff])
    (fun a => (a : ℕ)) (fun k => by simp only [Fin.ext_iff]) tensor_weight

end TruncatedDirichletConvolutionAlgebras

end Catalogue
