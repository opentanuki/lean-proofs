import Catalogue.Support.PolynomialCrypto
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.RingTheory.Polynomial.Content

/-! BCH encoding: M001395 (BCH encoding). -/

namespace Catalogue

/-- The generator polynomial of the BCH code with designed distance `δ` and first root `α^b`: the
least common multiple over `K` of the minimal polynomials of `α^b, α^(b+1), …, α^(b+δ-2)`, for an
element `α` of `L := K[y]/(h)`. -/
noncomputable def bchGenerator (b δ : ℕ) {K : Type*} [Field K] [DecidableEq K]
    (h : Polynomial K) (α : AdjoinRoot h) : Polynomial K :=
  (Finset.range (δ - 1)).lcm fun i => minpoly K (α ^ (b + i))

/-- BCH encoding: the message `u = ∑ i < k, u_i x^i` over the field `K` of symbols goes to the
coefficients `c_j := ∑ i + l = j, u_i 𝔤_l`, `j < n`, of `u𝔤`, where `𝔤` is the generator
polynomial `bchGenerator b δ h α`, of degree `n - k`, for an element `α` of multiplicative order `n`
in `L := K[y]/(h)` with `h` monic irreducible of degree `e`. The record asks for `δ ≥ 2`; the
definition accepts every `δ`, and for `δ ≤ 1` the generator polynomial is `1`. -/
noncomputable def bchEncoding (n e : ℕ) (K : Type*) [Field K] [Fintype K] [DecidableEq K]
    (h : Polynomial K)
    (_hh : h.Monic ∧ Irreducible h ∧ h.natDegree = e) (α : AdjoinRoot h) (_hα : orderOf α = n)
    (b δ k : ℕ) (_hk : k + (bchGenerator b δ h α).natDegree = n) :
    (Fin k → K) →ₗ[K] (Fin n → K) :=
  polyMulEncoding (bchGenerator b δ h α) k n

end Catalogue
