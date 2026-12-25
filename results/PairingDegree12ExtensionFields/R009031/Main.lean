import OpenTanuki.Algebra.NaiveBounds
import Catalogue.PairingDegree12ExtensionFields

/-! For a prime `p`, an element `β` of `K = ZMod p`, and an element `ξ` of `K[u]/(u^2 - β)`,
multiplication in the degree-12 tower over `K` has tensor rank at most `144`: expanding both factors in the
basis of size `12` over `K` writes the product with one multiplication for each pair of basis elements. -/

namespace PairingDegree12ExtensionFields.R009031

open OpenTanuki Catalogue Module

/-- For a prime `p`, an element `β` of `ZMod p`, and an element `ξ` of the quadratic
extension, multiplication in the degree-12 extension has tensor rank at most `12 · 12 = 144` over
`ZMod p`. -/
theorem main (p : ℕ) [Fact p.Prime] (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    haveI := Module.Finite.of_basis (PairingDegree12ExtensionFields.basis p β ξ)
    bilinearRank (fp12Multiplication p β ξ) ≤ 144 := by
  have := Module.Finite.of_basis (PairingDegree12ExtensionFields.basis p β ξ)
  have h := algebraRank_le_finrank_mul_finrank (R := ZMod p) (A := PairingDegree12ExtensionFields p β ξ)
  rw [finrank_eq_of_basis (PairingDegree12ExtensionFields.basis p β ξ)] at h
  exact h

end PairingDegree12ExtensionFields.R009031
