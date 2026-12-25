import OpenTanuki.Algebra.NaiveBounds
import Catalogue.FiniteChainRings

/-! Multiplication in the finite chain ring `S[x]/(g)` over the Galois ring
`S = R[y]/(f)`, with `R = ZMod (p^k)`, `f` monic of degree `r`, and `g` monic of degree `e`, has
tensor rank at most `(r e)²` over `R`: expanding both factors in the basis `y^a x^b` of size `r e`
writes the product with one multiplication for each pair of basis elements. -/

namespace FiniteChainRings.R009025

open OpenTanuki Catalogue Module

/-- For a prime `p`, `k ≥ 1`, a polynomial `f` over `ZMod (p^k)` that is monic of degree
`r`, and a polynomial `g` over `ZMod (p^k)[y]/(f)` that is monic of degree `e`, multiplication in
the finite chain ring `S[x]/(g)` has tensor rank at most `(r e)²` over `ZMod (p^k)`. -/
theorem main (p k r e : ℕ) [Fact p.Prime] (hk : 0 < k) (f : Polynomial (ZMod (p ^ k)))
    (g : Polynomial (AdjoinRoot f)) (hfdeg : f.degree ≤ r) (hfcoeff : f.coeff r = 1)
    (hgdeg : g.degree ≤ e) (hgcoeff : g.coeff e = 1) :
    haveI : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt⟩
    haveI := Module.Free.of_basis (FiniteChainRings.basis p k r e f g hfdeg hfcoeff hgdeg hgcoeff)
    haveI := Module.Finite.of_basis (FiniteChainRings.basis p k r e f g hfdeg hfcoeff hgdeg hgcoeff)
    bilinearRank (finiteChainRingMultiplication p k f g) ≤ (r * e) ^ 2 := by
  have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt⟩
  have := Module.Free.of_basis (FiniteChainRings.basis p k r e f g hfdeg hfcoeff hgdeg hgcoeff)
  have := Module.Finite.of_basis (FiniteChainRings.basis p k r e f g hfdeg hfcoeff hgdeg hgcoeff)
  have h := algebraRank_le_finrank_mul_finrank (R := ZMod (p ^ k)) (A := FiniteChainRings p k f g)
  rw [finrank_eq_of_basis (FiniteChainRings.basis p k r e f g hfdeg hfcoeff hgdeg hgcoeff), ← pow_two, mul_comm e r] at h
  exact h

end FiniteChainRings.R009025
