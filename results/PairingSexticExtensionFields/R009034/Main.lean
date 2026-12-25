import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Algebra.LocalRank
import Catalogue.Properties.PairingSexticExtensionFields

/-! For a prime `p`, a non-square `β` of `K = ZMod p`, and an element `ξ` of
`K[u]/(u^2 - β)` that is not a cube, multiplication in the tower `K[u]/(u^2 - β)[v]/(v^3 - ξ)` has
tensor rank at least `11` over `K`. Under these conditions the tower is a field of dimension `6`
over `K`, and a simple algebra of dimension `n` has multiplication rank at least `2 n - 1` by the
Alder–Strassen bound. -/

namespace PairingSexticExtensionFields.R009034

open OpenTanuki Catalogue Module

/-- For a prime `p`, a non-square `β` of `ZMod p`, and an element `ξ` of the quadratic
extension that is not a cube, multiplication in the sextic extension field has tensor rank at
least `2 · 6 - 1 = 11` over `ZMod p`. -/
theorem main (p : ℕ) [Fact p.Prime] (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β)
    (hβ : ¬IsSquare β) (hξ : ∀ z, z ^ 3 ≠ ξ) :
    haveI := Module.Finite.of_basis (PairingSexticExtensionFields.basis p β ξ)
    11 ≤ bilinearRank (fp6Multiplication p β ξ) := by
  have := Module.Finite.of_basis (PairingSexticExtensionFields.basis p β ξ)
  have : IsSimpleRing (PairingSexticExtensionFields p β ξ) := PairingSexticExtensionFields.isSimple p hβ hξ
  have h := algebraRank_alderStrassen_simple (ZMod p) (PairingSexticExtensionFields p β ξ)
  rw [finrank_eq_of_basis (PairingSexticExtensionFields.basis p β ξ)] at h
  exact h

end PairingSexticExtensionFields.R009034
