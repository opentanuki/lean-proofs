import Catalogue.PairingQuadraticExtensionFields
import Catalogue.Properties.Support.PolynomialCrypto

/-! The properties of the quadratic pairing fields `K[u]/(u^2 - β)` over the prime field
`K := ℤ/pℤ` that the record O000379 asserts.

* For every `p` and every `β`, `K[u]/(u^2 - β)` is a commutative ring, so it is unital,
  associative, and commutative (`isUnital`, `isAssociative`, `isCommutative`).
* For a prime `p` and a non-square `β`, the polynomial `u^2 - β` has no root, so it is
  irreducible (`irreducible`), and `K[u]/(u^2 - β)` is a field (`isField`), hence simple
  (`isSimple`). -/

namespace Catalogue

open Polynomial Properties

namespace PairingQuadraticExtensionFields

/-- `K[u]/(u^2 - β)` with `K := ℤ/pℤ` is unital for every `p` and every `β ∈ K`. -/
theorem isUnital (p : ℕ) (β : ZMod p) :
    Properties.IsUnital (PairingQuadraticExtensionFields p β) :=
  isUnital_of_mulOneClass

/-- `K[u]/(u^2 - β)` with `K := ℤ/pℤ` is associative for every `p` and every `β ∈ K`. -/
theorem isAssociative (p : ℕ) (β : ZMod p) :
    Properties.IsAssociative (PairingQuadraticExtensionFields p β) :=
  isAssociative_of_semigroup

/-- `K[u]/(u^2 - β)` with `K := ℤ/pℤ` is commutative for every `p` and every `β ∈ K`. -/
theorem isCommutative (p : ℕ) (β : ZMod p) :
    Properties.IsCommutative (PairingQuadraticExtensionFields p β) :=
  isCommutative_of_commMagma

/-- For a prime `p` and a non-square `β` of `K := ℤ/pℤ`, the polynomial `u^2 - β` is irreducible
over `K`. -/
theorem irreducible (p : ℕ) [Fact p.Prime] {β : ZMod p} (hβ : ¬IsSquare β) :
    Irreducible (X ^ 2 - C β : (ZMod p)[X]) :=
  X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b hb => hβ ⟨b, by rw [← hb, sq]⟩

/-- `K[u]/(u^2 - β)` with `K := ℤ/pℤ` is a field for every prime `p` and every non-square
`β ∈ K`. -/
theorem isField (p : ℕ) [Fact p.Prime] {β : ZMod p} (hβ : ¬IsSquare β) :
    Properties.IsField (PairingQuadraticExtensionFields p β) :=
  isField_adjoinRoot (irreducible p hβ)

/-- `K[u]/(u^2 - β)` with `K := ℤ/pℤ` is simple for every prime `p` and every non-square
`β ∈ K`. -/
theorem isSimple (p : ℕ) [Fact p.Prime] {β : ZMod p} (hβ : ¬IsSquare β) :
    Properties.IsSimple (PairingQuadraticExtensionFields p β) :=
  (isField p hβ).isSimple

end PairingQuadraticExtensionFields

end Catalogue
