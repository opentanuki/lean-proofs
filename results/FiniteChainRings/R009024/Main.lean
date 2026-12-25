import Catalogue.RankHelpers.ResidueFieldTransfer
import Catalogue.FiniteChainRings

/-! Multiplication in the finite chain ring `S[x]/(g)` over the Galois ring
`S = R[y]/(f)`, with `R = ZMod (p^k)`, `f` monic of degree `r`, and `g` monic of degree `e`, has
tensor rank at least `r e` over `R`. The ring is unital with the basis `y^a x^b` of size `r e`.
The coefficients do not form a field, so the bound comes from reducing them modulo `p`: the
reduction does not raise the rank, and the reduced algebra over the field with `p` elements is
unital of dimension `r e`. -/

namespace FiniteChainRings.R009024

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- For a prime `p`, `k ≥ 1`, a polynomial `f` over `ZMod (p^k)` that is monic of degree
`r`, and a polynomial `g` over `ZMod (p^k)[y]/(f)` that is monic of degree `e`, multiplication in
the finite chain ring `S[x]/(g)` has tensor rank at least `r e` over `ZMod (p^k)`. -/
theorem main (p k r e : ℕ) [Fact p.Prime] (hk : 0 < k) (f : Polynomial (ZMod (p ^ k)))
    (g : Polynomial (AdjoinRoot f)) (hfdeg : f.degree ≤ r) (hfcoeff : f.coeff r = 1)
    (hgdeg : g.degree ≤ e) (hgcoeff : g.coeff e = 1) :
    haveI : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt⟩
    haveI := Module.Free.of_basis (FiniteChainRings.basis p k r e f g hfdeg hfcoeff hgdeg hgcoeff)
    haveI := Module.Finite.of_basis (FiniteChainRings.basis p k r e f g hfdeg hfcoeff hgdeg hgcoeff)
    r * e ≤ bilinearRank (finiteChainRingMultiplication p k f g) := by
  have : Fact (1 < p ^ k) := ⟨Nat.one_lt_pow hk.ne' (Fact.out : p.Prime).one_lt⟩
  have := Module.Free.of_basis (FiniteChainRings.basis p k r e f g hfdeg hfcoeff hgdeg hgcoeff)
  have := Module.Finite.of_basis (FiniteChainRings.basis p k r e f g hfdeg hfcoeff hgdeg hgcoeff)
  rw [mul_comm]
  exact le_algebraRank_of_left_unit (FiniteChainRings.basis p k r e f g hfdeg hfcoeff hgdeg hgcoeff) 1 one_mul

end FiniteChainRings.R009024
