import Catalogue.PairingDegree12ExtensionFields
import Catalogue.Properties.PairingSexticExtensionFields

/-! The properties of the degree-12 pairing fields `E[w]/(w^2 - v)` over the sextic pairing field
`E := F[v]/(v^3 - ξ)`, `F := K[u]/(u^2 - β)`, `K := ℤ/pℤ`, that the record O000381 asserts.

* For every `p`, `β`, and `ξ`, `E[w]/(w^2 - v)` is a commutative ring, so it is unital,
  associative, and commutative (`isUnital`, `isAssociative`, `isCommutative`).
* For a prime `p` and a non-square `β`, the norm from `E` to `F` of `v` is `ξ` (`norm_root`), so
  a square root `z` of `v` in `E` would make `ξ` the square of the norm of `z`, and `v` is not a
  square in `E` when `ξ` is not a square in `F` (`not_isSquare_root`).
* When `ξ` is moreover not a cube, `E` is a field, the polynomial `w^2 - v` is irreducible over
  `E` (`irreducible`), and `E[w]/(w^2 - v)` is a field (`isField`), hence simple
  (`isSimple`). -/

namespace Catalogue

open Polynomial Properties

namespace PairingDegree12ExtensionFields

/-- `E[w]/(w^2 - v)` with `E := F[v]/(v^3 - ξ)`, `F := K[u]/(u^2 - β)`, and `K := ℤ/pℤ` is unital
for all `p`, `β`, and `ξ`. -/
theorem isUnital (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    Properties.IsUnital (PairingDegree12ExtensionFields p β ξ) :=
  isUnital_of_mulOneClass

/-- `E[w]/(w^2 - v)` with `E := F[v]/(v^3 - ξ)`, `F := K[u]/(u^2 - β)`, and `K := ℤ/pℤ` is
associative for all `p`, `β`, and `ξ`. -/
theorem isAssociative (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    Properties.IsAssociative (PairingDegree12ExtensionFields p β ξ) :=
  isAssociative_of_semigroup

/-- `E[w]/(w^2 - v)` with `E := F[v]/(v^3 - ξ)`, `F := K[u]/(u^2 - β)`, and `K := ℤ/pℤ` is
commutative for all `p`, `β`, and `ξ`. -/
theorem isCommutative (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    Properties.IsCommutative (PairingDegree12ExtensionFields p β ξ) :=
  isCommutative_of_commMagma

/-- For a prime `p`, a non-square `β` of `K := ℤ/pℤ`, and every `ξ ∈ F := K[u]/(u^2 - β)`, the
norm from `E := F[v]/(v^3 - ξ)` to `F` of `v` is `ξ`. -/
theorem norm_root (p : ℕ) [Fact p.Prime] {β : ZMod p} (hβ : ¬IsSquare β)
    (ξ : PairingQuadraticExtensionFields p β) :
    letI := Fact.mk (PairingQuadraticExtensionFields.irreducible p hβ)
    Algebra.norm (PairingQuadraticExtensionFields p β)
      (AdjoinRoot.root (X ^ 3 - C ξ) : PairingSexticExtensionFields p β ξ) = ξ := by
  have := Fact.mk (PairingQuadraticExtensionFields.irreducible p hβ)
  have hmonic : (X ^ 3 - C ξ : (PairingQuadraticExtensionFields p β)[X]).Monic :=
    monic_X_pow_sub_C ξ (by norm_num)
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis' hmonic)
  rw [AdjoinRoot.powerBasis'_gen, AdjoinRoot.powerBasis'_dim,
    AdjoinRoot.minpoly_root hmonic.ne_zero, hmonic.leadingCoeff, inv_one, map_one, mul_one,
    natDegree_X_pow_sub_C] at h
  rw [h]
  simp only [coeff_sub, coeff_X_pow, coeff_C_zero]
  norm_num

/-- For a prime `p`, a non-square `β` of `K := ℤ/pℤ`, and a non-square `ξ` of
`F := K[u]/(u^2 - β)`, `z^2 ≠ v` for every `z ∈ E := F[v]/(v^3 - ξ)`. -/
theorem not_isSquare_root (p : ℕ) [Fact p.Prime] {β : ZMod p} (hβ : ¬IsSquare β)
    {ξ : PairingQuadraticExtensionFields p β} (hξ2 : ¬IsSquare ξ)
    (z : PairingSexticExtensionFields p β ξ) : z ^ 2 ≠ AdjoinRoot.root (X ^ 3 - C ξ) := by
  have := Fact.mk (PairingQuadraticExtensionFields.irreducible p hβ)
  intro hz
  refine hξ2 ⟨Algebra.norm (PairingQuadraticExtensionFields p β) z,
    (norm_root p hβ ξ).symm.trans ?_⟩
  rw [← hz, pow_two z, map_mul]

/-- For a prime `p`, a non-square `β` of `K := ℤ/pℤ`, and an element `ξ` of `F := K[u]/(u^2 - β)`
that is neither a square nor a cube, the polynomial `w^2 - v` is irreducible over
`E := F[v]/(v^3 - ξ)`. -/
theorem irreducible (p : ℕ) [Fact p.Prime] {β : ZMod p} (hβ : ¬IsSquare β)
    {ξ : PairingQuadraticExtensionFields p β} (hξ2 : ¬IsSquare ξ) (hξ3 : ∀ z, z ^ 3 ≠ ξ) :
    Irreducible (X ^ 2 - C (AdjoinRoot.root (X ^ 3 - C ξ)) :
      (PairingSexticExtensionFields p β ξ)[X]) := by
  let := (PairingSexticExtensionFields.isField p hβ hξ3).toField
  exact X_pow_sub_C_irreducible_of_prime Nat.prime_two (not_isSquare_root p hβ hξ2)

/-- `E[w]/(w^2 - v)` with `E := F[v]/(v^3 - ξ)`, `F := K[u]/(u^2 - β)`, and `K := ℤ/pℤ` is a field
for every prime `p`, every non-square `β ∈ K`, and every `ξ ∈ F` that is neither a square nor a
cube. -/
theorem isField (p : ℕ) [Fact p.Prime] {β : ZMod p} (hβ : ¬IsSquare β)
    {ξ : PairingQuadraticExtensionFields p β} (hξ2 : ¬IsSquare ξ) (hξ3 : ∀ z, z ^ 3 ≠ ξ) :
    Properties.IsField (PairingDegree12ExtensionFields p β ξ) := by
  let := (PairingSexticExtensionFields.isField p hβ hξ3).toField
  exact isField_adjoinRoot (irreducible p hβ hξ2 hξ3)

/-- `E[w]/(w^2 - v)` with `E := F[v]/(v^3 - ξ)`, `F := K[u]/(u^2 - β)`, and `K := ℤ/pℤ` is simple
for every prime `p`, every non-square `β ∈ K`, and every `ξ ∈ F` that is neither a square nor a
cube. -/
theorem isSimple (p : ℕ) [Fact p.Prime] {β : ZMod p} (hβ : ¬IsSquare β)
    {ξ : PairingQuadraticExtensionFields p β} (hξ2 : ¬IsSquare ξ) (hξ3 : ∀ z, z ^ 3 ≠ ξ) :
    Properties.IsSimple (PairingDegree12ExtensionFields p β ξ) :=
  (isField p hβ hξ2 hξ3).isSimple

end PairingDegree12ExtensionFields

end Catalogue
