import OpenTanuki.Algebra.NaiveBounds
import Catalogue.PairingSexticExtensionFields

/-! For a prime `p`, an element `β` of `K = ZMod p`, and an element `ξ` of `K[u]/(u^2 - β)`,
multiplication in the sextic tower over `K` has tensor rank at most `36`: expanding both factors in the
basis of size `6` over `K` writes the product with one multiplication for each pair of basis elements. -/

namespace PairingSexticExtensionFields.R009035

open OpenTanuki Catalogue Module

/-- For a prime `p`, an element `β` of `ZMod p`, and an element `ξ` of the quadratic
extension, multiplication in the sextic extension has tensor rank at most `6 · 6 = 36` over
`ZMod p`. -/
theorem main (p : ℕ) [Fact p.Prime] (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    haveI := Module.Finite.of_basis (PairingSexticExtensionFields.basis p β ξ)
    bilinearRank (fp6Multiplication p β ξ) ≤ 36 := by
  have := Module.Finite.of_basis (PairingSexticExtensionFields.basis p β ξ)
  have h := algebraRank_le_finrank_mul_finrank (R := ZMod p) (A := PairingSexticExtensionFields p β ξ)
  rw [finrank_eq_of_basis (PairingSexticExtensionFields.basis p β ξ)] at h
  exact h

end PairingSexticExtensionFields.R009035
