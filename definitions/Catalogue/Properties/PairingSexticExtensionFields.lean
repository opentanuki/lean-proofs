import Catalogue.PairingSexticExtensionFields
import Catalogue.Properties.PairingQuadraticExtensionFields

/-! The properties of the sextic pairing fields `F[v]/(v^3 - ξ)` over the quadratic pairing field
`F := K[u]/(u^2 - β)`, `K := ℤ/pℤ`, that the record O000380 asserts.

* For every `p`, `β`, and `ξ`, `F[v]/(v^3 - ξ)` is a commutative ring, so it is unital,
  associative, and commutative (`isUnital`, `isAssociative`, `isCommutative`).
* For a prime `p`, a non-square `β`, and an element `ξ` of the field `F` that is not a cube, the
  polynomial `v^3 - ξ` has no root in `F`, so it is irreducible (`irreducible`), and
  `F[v]/(v^3 - ξ)` is a field (`isField`), hence simple (`isSimple`). -/

namespace Catalogue

open Polynomial Properties

namespace PairingSexticExtensionFields

/-- `F[v]/(v^3 - ξ)` with `F := K[u]/(u^2 - β)` and `K := ℤ/pℤ` is unital for all `p`, `β`, and
`ξ`. -/
theorem isUnital (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    Properties.IsUnital (PairingSexticExtensionFields p β ξ) :=
  isUnital_of_mulOneClass

/-- `F[v]/(v^3 - ξ)` with `F := K[u]/(u^2 - β)` and `K := ℤ/pℤ` is associative for all `p`, `β`,
and `ξ`. -/
theorem isAssociative (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    Properties.IsAssociative (PairingSexticExtensionFields p β ξ) :=
  isAssociative_of_semigroup

/-- `F[v]/(v^3 - ξ)` with `F := K[u]/(u^2 - β)` and `K := ℤ/pℤ` is commutative for all `p`, `β`,
and `ξ`. -/
theorem isCommutative (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    Properties.IsCommutative (PairingSexticExtensionFields p β ξ) :=
  isCommutative_of_commMagma

/-- For a prime `p`, a non-square `β` of `K := ℤ/pℤ`, and an element `ξ` of
`F := K[u]/(u^2 - β)` with `z^3 ≠ ξ` for every `z ∈ F`, the polynomial `v^3 - ξ` is irreducible
over `F`. -/
theorem irreducible (p : ℕ) [Fact p.Prime] {β : ZMod p} (hβ : ¬IsSquare β)
    {ξ : PairingQuadraticExtensionFields p β} (hξ : ∀ z, z ^ 3 ≠ ξ) :
    Irreducible (X ^ 3 - C ξ : (PairingQuadraticExtensionFields p β)[X]) := by
  have := Fact.mk (PairingQuadraticExtensionFields.irreducible p hβ)
  exact X_pow_sub_C_irreducible_of_prime Nat.prime_three hξ

/-- `F[v]/(v^3 - ξ)` with `F := K[u]/(u^2 - β)` and `K := ℤ/pℤ` is a field for every prime `p`,
every non-square `β ∈ K`, and every `ξ ∈ F` that is not a cube. -/
theorem isField (p : ℕ) [Fact p.Prime] {β : ZMod p} (hβ : ¬IsSquare β)
    {ξ : PairingQuadraticExtensionFields p β} (hξ : ∀ z, z ^ 3 ≠ ξ) :
    Properties.IsField (PairingSexticExtensionFields p β ξ) := by
  have := Fact.mk (PairingQuadraticExtensionFields.irreducible p hβ)
  exact isField_adjoinRoot (irreducible p hβ hξ)

/-- `F[v]/(v^3 - ξ)` with `F := K[u]/(u^2 - β)` and `K := ℤ/pℤ` is simple for every prime `p`,
every non-square `β ∈ K`, and every `ξ ∈ F` that is not a cube. -/
theorem isSimple (p : ℕ) [Fact p.Prime] {β : ZMod p} (hβ : ¬IsSquare β)
    {ξ : PairingQuadraticExtensionFields p β} (hξ : ∀ z, z ^ 3 ≠ ξ) :
    Properties.IsSimple (PairingSexticExtensionFields p β ξ) :=
  (isField p hβ hξ).isSimple

end PairingSexticExtensionFields

end Catalogue
