import Mathlib.Algebra.Ring.GeomSum
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-! Lemmas that the generated proofs of circuits with constants in a cyclotomic field `ℚ(ζ_N)` use.
Such a circuit writes its constants as polynomials in a primitive `N`-th root of unity, and its
proof uses the relation `Φ_N = 0` of the cyclotomic polynomial. For a prime power `N`, Mathlib's
`IsPrimitiveRoot.pow` and `IsPrimitiveRoot.geom_sum_eq_zero` give it. For `N = 2m` with `m` an odd
prime, `Φ_N(q) = ∑ i < m, (-q)^i`, which vanishes by `geom_sum_neg_eq_zero`. -/

namespace Circuits.Cyclotomic

/-- Let `q` be a primitive `2m`-th root of unity in a field, for an odd `m > 1`. Then
`∑ i < m, (-q)^i = 0`. -/
theorem geom_sum_neg_eq_zero {F : Type*} [Field F] {q : F} {m : ℕ} (hq : IsPrimitiveRoot q (2 * m))
    (hm : Odd m) (h1 : 1 < m) : ∑ i ∈ Finset.range m, (-q) ^ i = 0 := by
  have hm0 : m ≠ 0 := by omega
  have hsq : (q ^ m) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; exact hq.pow_eq_one
  have hne : q ^ m ≠ 1 := hq.pow_ne_one_of_pos_of_lt hm0 (by omega)
  have h0 : (q ^ m - 1) * (q ^ m + 1) = 0 := by linear_combination hsq
  have hqm : q ^ m = -1 := by
    rcases mul_eq_zero.mp h0 with h | h
    · exact absurd (sub_eq_zero.mp h) hne
    · linear_combination h
  have hpow : (-q) ^ m = 1 := by rw [hm.neg_pow, hqm, neg_neg]
  have hq2 : q ^ 2 ≠ 1 := hq.pow_ne_one_of_pos_of_lt (by norm_num) (by omega)
  have hne1 : -q - 1 ≠ 0 := by
    intro h
    apply hq2
    have hq' : q = -1 := by linear_combination -h
    rw [hq']
    norm_num
  have hmul := geom_sum_mul (-q) m
  rw [hpow, sub_self] at hmul
  exact (mul_eq_zero.mp hmul).resolve_right hne1

end Circuits.Cyclotomic
