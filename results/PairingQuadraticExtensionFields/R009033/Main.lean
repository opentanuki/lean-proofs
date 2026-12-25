import Catalogue.RankHelpers.QuadraticQuotients
import Catalogue.PairingQuadraticExtensionFields

/-! For a prime `p` and an element `β` of `K = ZMod p`, multiplication in `K[u]/(u^2 - β)`
has tensor rank at most `3` over `K`. Karatsuba's identity
`(a + b u)(c + d u) = a c (1 - u) + b d (u^2 - u) + (a + b)(c + d) u` uses three products of
coordinates, as in every quotient of a polynomial ring by a monic polynomial of degree two. -/

namespace PairingQuadraticExtensionFields.R009033

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- For a prime `p` and an element `β` of `ZMod p`, multiplication in
`ZMod p[u]/(u^2 - β)` has tensor rank at most `3` over `ZMod p`. -/
theorem main (p : ℕ) [Fact p.Prime] (β : ZMod p) :
    haveI := Module.Finite.of_basis (PairingQuadraticExtensionFields.basis p β)
    bilinearRank (fp2Multiplication p β) ≤ 3 := by
  exact algebraRank_adjoinRoot_le_three _ (by compute_degree!) (by simp)

end PairingQuadraticExtensionFields.R009033
