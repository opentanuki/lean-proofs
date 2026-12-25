import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Algebra.LocalRank
import Catalogue.Properties.PairingDegree12ExtensionFields

/-! For a prime `p`, a non-square `β` of `K = ZMod p`, and an element `ξ` of
`K[u]/(u^2 - β)` that is neither a square nor a cube, multiplication in the tower
`K[u]/(u^2 - β)[v]/(v^3 - ξ)[w]/(w^2 - v)` has tensor rank at least `23` over `K`. Under these
conditions the tower is a field of dimension `12` over `K`, and a simple algebra of dimension `n`
has multiplication rank at least `2 n - 1` by the Alder–Strassen bound. -/

namespace PairingDegree12ExtensionFields.R009030

open OpenTanuki Catalogue Module

/-- For a prime `p`, a non-square `β` of `ZMod p`, and an element `ξ` of the quadratic
extension that is neither a square nor a cube, multiplication in the degree-12 extension field has
tensor rank at least `2 · 12 - 1 = 23` over `ZMod p`. -/
theorem main (p : ℕ) [Fact p.Prime] (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β)
    (hβ : ¬IsSquare β) (hξ2 : ¬IsSquare ξ) (hξ3 : ∀ z, z ^ 3 ≠ ξ) :
    haveI := Module.Finite.of_basis (PairingDegree12ExtensionFields.basis p β ξ)
    23 ≤ bilinearRank (fp12Multiplication p β ξ) := by
  have := Module.Finite.of_basis (PairingDegree12ExtensionFields.basis p β ξ)
  have : IsSimpleRing (PairingDegree12ExtensionFields p β ξ) := PairingDegree12ExtensionFields.isSimple p hβ hξ2 hξ3
  have h := algebraRank_alderStrassen_simple (ZMod p) (PairingDegree12ExtensionFields p β ξ)
  rw [finrank_eq_of_basis (PairingDegree12ExtensionFields.basis p β ξ)] at h
  exact h

end PairingDegree12ExtensionFields.R009030
