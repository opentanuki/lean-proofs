import Mathlib.Algebra.Field.ZMod
import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box12x12x13
import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box8x11x25
import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box10x10x22
import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box11x11x12Terms41
import OpenTanuki.Additivity.ExplicitPair.JacobianCertificates.Box11x11x12Terms42

/-! Binary Jacobian ranks of generic decompositions.

Let `J(b, h)` be the rank over `𝔽₂` of the Jacobian matrix of the entries of the generic sum of
`h` pure tensors in format `b₀ × b₁ × b₂`, with respect to the coordinates of the factors,
evaluated at the binary point `jacobianPoint`. The following bounds are certified in the kernel:

- `le_rank_jacobian_12_12_13`: 53 terms in format `12 × 12 × 13`, rank at least 1851;
- `le_rank_jacobian_8_11_25`: 53 terms in format `8 × 11 × 25`, rank at least 2200;
- `le_rank_jacobian_10_10_22`: 53 terms in format `10 × 10 × 22`, rank at least 2116;
- `le_rank_jacobian_11_11_12_terms41`: 41 terms in format `11 × 11 × 12`, rank at least 1312;
- `le_rank_jacobian_11_11_12_terms42`: 42 terms in format `11 × 11 × 12`, rank at least 1344.

Each bound `ρ` comes from a certificate: `ρ` selected columns of `J` and a matrix with `ρ` rows whose
product with them is the identity, checked by exclusive or on bit-packed numbers. A nonzero minor
at the binary point is a nonzero minor of the integer Jacobian matrix, so each rank is also a lower
bound for the transcendence degree of the entries of a sum of pure tensors whose factors have
algebraically independent coordinates over a field of characteristic zero. -/

namespace OpenTanuki.Additivity.ExplicitPair

universe v

open OpenTanuki.Additivity.ExplicitPair.JacobianCertificate

/-- Let `K ⊆ L` be fields with `K` of characteristic zero, and let `a`, `b`, `c` be the factors of
53 terms in format `12 × 12 × 13` over `L`, with coordinates algebraically independent over `K`.
Then the entries of `∑ t, a t ⊗ b t ⊗ c t` generate a field of transcendence degree at least 1851
over `K`. -/
theorem le_trdeg_entrySet_12_12_13 {K : Type*} {L : Type v} [Field K]
    [CharZero K] [Field L] [Algebra K L] {a : Fin 53 → Vec 12 L} {b : Fin 53 → Vec 12 L}
    {c : Fin 53 → Vec 13 L} (hx : AlgebraicIndependent K (factorCoords a b c)) :
    ((1851 : ℕ) : Cardinal.{v}) ≤ Algebra.trdeg K
      (IntermediateField.adjoin K (∑ t, Tensor.pure (a t) (b t) (c t)).entrySet) :=
  le_trdeg_entrySet_of_le_rank_jacobian jacobianPoint le_rank_jacobian_12_12_13 hx

/-- Let `K ⊆ L` be fields with `K` of characteristic zero, and let `a`, `b`, `c` be the factors of
53 terms in format `8 × 11 × 25` over `L`, with coordinates algebraically independent over `K`.
Then the entries of `∑ t, a t ⊗ b t ⊗ c t` generate a field of transcendence degree at least 2200
over `K`. -/
theorem le_trdeg_entrySet_8_11_25 {K : Type*} {L : Type v} [Field K]
    [CharZero K] [Field L] [Algebra K L] {a : Fin 53 → Vec 8 L} {b : Fin 53 → Vec 11 L}
    {c : Fin 53 → Vec 25 L} (hx : AlgebraicIndependent K (factorCoords a b c)) :
    ((2200 : ℕ) : Cardinal.{v}) ≤ Algebra.trdeg K
      (IntermediateField.adjoin K (∑ t, Tensor.pure (a t) (b t) (c t)).entrySet) :=
  le_trdeg_entrySet_of_le_rank_jacobian jacobianPoint le_rank_jacobian_8_11_25 hx

/-- Let `K ⊆ L` be fields with `K` of characteristic zero, and let `a`, `b`, `c` be the factors of
53 terms in format `10 × 10 × 22` over `L`, with coordinates algebraically independent over `K`.
Then the entries of `∑ t, a t ⊗ b t ⊗ c t` generate a field of transcendence degree at least 2116
over `K`. -/
theorem le_trdeg_entrySet_10_10_22 {K : Type*} {L : Type v} [Field K]
    [CharZero K] [Field L] [Algebra K L] {a : Fin 53 → Vec 10 L} {b : Fin 53 → Vec 10 L}
    {c : Fin 53 → Vec 22 L} (hx : AlgebraicIndependent K (factorCoords a b c)) :
    ((2116 : ℕ) : Cardinal.{v}) ≤ Algebra.trdeg K
      (IntermediateField.adjoin K (∑ t, Tensor.pure (a t) (b t) (c t)).entrySet) :=
  le_trdeg_entrySet_of_le_rank_jacobian jacobianPoint le_rank_jacobian_10_10_22 hx

/-- Let `K ⊆ L` be fields with `K` of characteristic zero, and let `a`, `b`, `c` be the factors of
41 terms in format `11 × 11 × 12` over `L`, with coordinates algebraically independent over `K`.
Then the entries of `∑ t, a t ⊗ b t ⊗ c t` generate a field of transcendence degree at least 1312
over `K`. -/
theorem le_trdeg_entrySet_11_11_12_terms41 {K : Type*} {L : Type v} [Field K]
    [CharZero K] [Field L] [Algebra K L] {a : Fin 41 → Vec 11 L} {b : Fin 41 → Vec 11 L}
    {c : Fin 41 → Vec 12 L} (hx : AlgebraicIndependent K (factorCoords a b c)) :
    ((1312 : ℕ) : Cardinal.{v}) ≤ Algebra.trdeg K
      (IntermediateField.adjoin K (∑ t, Tensor.pure (a t) (b t) (c t)).entrySet) :=
  le_trdeg_entrySet_of_le_rank_jacobian jacobianPoint le_rank_jacobian_11_11_12_terms41 hx

/-- Let `K ⊆ L` be fields with `K` of characteristic zero, and let `a`, `b`, `c` be the factors of
42 terms in format `11 × 11 × 12` over `L`, with coordinates algebraically independent over `K`.
Then the entries of `∑ t, a t ⊗ b t ⊗ c t` generate a field of transcendence degree at least 1344
over `K`. -/
theorem le_trdeg_entrySet_11_11_12_terms42 {K : Type*} {L : Type v} [Field K]
    [CharZero K] [Field L] [Algebra K L] {a : Fin 42 → Vec 11 L} {b : Fin 42 → Vec 11 L}
    {c : Fin 42 → Vec 12 L} (hx : AlgebraicIndependent K (factorCoords a b c)) :
    ((1344 : ℕ) : Cardinal.{v}) ≤ Algebra.trdeg K
      (IntermediateField.adjoin K (∑ t, Tensor.pure (a t) (b t) (c t)).entrySet) :=
  le_trdeg_entrySet_of_le_rank_jacobian jacobianPoint le_rank_jacobian_11_11_12_terms42 hx

end OpenTanuki.Additivity.ExplicitPair
