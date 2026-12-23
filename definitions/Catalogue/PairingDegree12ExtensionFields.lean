import Catalogue.PairingSexticExtensionFields
import Mathlib.FieldTheory.Finite.Basic

/-! The degree-12 extension fields for pairings and their maps: O000381 (Degree-12 extension fields
for pairings), M001374 (Fp¹² multiplication), M001375 (Fp¹² squaring), M001376 (Fp¹² cyclotomic
squaring), M001377 (Fp¹² inverse), M001378 (Fp¹² Frobenius map), and M001623 (Fp¹² conjugation).

With `F := K[u]/(u^2 - β)` over `K := ZMod p` and `E := F[v]/(v^3 - ξ)` the sextic pairing field,
the algebra is `E[w]/(w^2 - v)`, Mathlib's `AdjoinRoot (X ^ 2 - C v)` over `E`, viewed over `K` with
the basis `1, u, v, uv, v^2, uv^2, w, uw, vw, uvw, v^2w, uv^2w`: the element `u^i v^k w^j` has index
`6j + 2k + i`. The record asks for a prime `p > 3`, a non-square `β`, and an element `ξ` of `F`
that is neither a square nor a cube; the definitions do not use these conditions, except that the
inverse and the Frobenius map are defined over the field `ZMod p` for a prime `p`. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The degree-12 pairing field `E[w]/(w^2 - v)` over the sextic pairing field
`E := F[v]/(v^3 - ξ)`, viewed over `K := ZMod p`, the prime field when `p` is prime. -/
abbrev PairingDegree12ExtensionFields (p : ℕ) (β : ZMod p)
    (ξ : PairingQuadraticExtensionFields p β) : Type :=
  AdjoinRoot (Polynomial.X ^ 2 -
    Polynomial.C (AdjoinRoot.root (Polynomial.X ^ 3 - Polynomial.C ξ) :
      PairingSexticExtensionFields p β ξ))

/-- The basis `1, w` of `E[w]/(w^2 - v)` over `E`. -/
noncomputable def PairingDegree12ExtensionFields.basisOverSextic (p : ℕ) (β : ZMod p)
    (ξ : PairingQuadraticExtensionFields p β) :
    Basis (Fin 2) (PairingSexticExtensionFields p β ξ) (PairingDegree12ExtensionFields p β ξ) :=
  monicQuotientBasis _ 2 (by compute_degree!) (by simp)

/-- The basis `1, u, v, uv, v^2, uv^2, w, uw, vw, uvw, v^2w, uv^2w` of the degree-12 pairing field
over `K := ZMod p`, in which `u^i v^k w^j` has index `6j + 2k + i`. -/
noncomputable def PairingDegree12ExtensionFields.basis (p : ℕ) (β : ZMod p)
    (ξ : PairingQuadraticExtensionFields p β) :
    Basis (Fin 12) (ZMod p) (PairingDegree12ExtensionFields p β ξ) :=
  towerBasis (PairingSexticExtensionFields.basis p β ξ)
    (PairingDegree12ExtensionFields.basisOverSextic p β ξ)

/-- The element of index `6j + e` of the basis over `K` is the element `e` of the basis of the
sextic field times `w^j`. -/
theorem PairingDegree12ExtensionFields.basis_apply (p : ℕ) (β : ZMod p)
    (ξ : PairingQuadraticExtensionFields p β) (e : Fin 6) (j : Fin 2) :
    PairingDegree12ExtensionFields.basis p β ξ (finProdFinEquiv (j, e)) =
      PairingSexticExtensionFields.basis p β ξ e •
        PairingDegree12ExtensionFields.basisOverSextic p β ξ j :=
  towerBasis_apply _ _ e j

/-- The coordinate of index `6j + e` over `K` is coordinate `e` of the coefficient of `w^j`. -/
theorem PairingDegree12ExtensionFields.basis_repr (p : ℕ) (β : ZMod p)
    (ξ : PairingQuadraticExtensionFields p β) (a : PairingDegree12ExtensionFields p β ξ) (e : Fin 6)
    (j : Fin 2) :
    (PairingDegree12ExtensionFields.basis p β ξ).repr a (finProdFinEquiv (j, e)) =
      (PairingSexticExtensionFields.basis p β ξ).repr
        ((PairingDegree12ExtensionFields.basisOverSextic p β ξ).repr a j) e :=
  towerBasis_repr _ _ a e j

/-- `Fp¹²` multiplication, the bilinear map `(a, b) ↦ ab` over `K`, which for `a = g_0 + g_1w`
and `b = h_0 + h_1w` with coefficients in `E` is `(g_0h_0 + vg_1h_1) + (g_0h_1 + g_1h_0)w`. -/
noncomputable def fp12Multiplication (p : ℕ) (β : ZMod p)
    (ξ : PairingQuadraticExtensionFields p β) :
    PairingDegree12ExtensionFields p β ξ →ₗ[ZMod p] PairingDegree12ExtensionFields p β ξ →ₗ[ZMod p]
      PairingDegree12ExtensionFields p β ξ :=
  LinearMap.mul (ZMod p) (PairingDegree12ExtensionFields p β ξ)

/-- `Fp¹²` squaring `a ↦ a^2`: the coordinates of `a^2` in the basis of the field over `K` as
polynomials in the coordinates of `a`. -/
noncomputable def fp12Squaring (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    Fin 12 → MvPolynomial (Fin 12) (ZMod p) :=
  diagonalPolynomial (PairingDegree12ExtensionFields.basis p β ξ)
    (PairingDegree12ExtensionFields.basis p β ξ)
    (LinearMap.mul (ZMod p) (PairingDegree12ExtensionFields p β ξ))

/-- The `Fp¹²` inverse over the field `ZMod p` for a prime `p`, as rational functions of the
coordinates of `a`: the coordinates of the inverse of the generic element, `adj(M_a) e_0 / det(M_a)`
with `M_a` the matrix of multiplication by `a`. It is the record's `(g^2 - vh^2)⁻¹ (g - hw)`, the
unique `b` with `ab = 1`, wherever `a` is invertible. -/
noncomputable def fp12Inverse (p : ℕ) [Fact p.Prime] (β : ZMod p)
    (ξ : PairingQuadraticExtensionFields p β) : Fin 12 → StraightLine.Division.RatFun 12 (ZMod p) :=
  inverseRational (PairingDegree12ExtensionFields.basis p β ξ)

/-- `Fp¹²` conjugation `g + hw ↦ g - hw`, the automorphism of `E[w]/(w^2 - v)` over `E` that sends
`w` to `-w`, as a linear map over `K`; it negates the six coordinates on `w, uw, vw, uvw, v^2w,
uv^2w`, and it is the Frobenius power `a ↦ a^(p^6)` when the field has `p^12` elements. -/
noncomputable def fp12Conjugation (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    PairingDegree12ExtensionFields p β ξ →ₗ[ZMod p] PairingDegree12ExtensionFields p β ξ :=
  ((AdjoinRoot.liftAlgHom _ (Algebra.ofId _ _) (-AdjoinRoot.root _)
    (by
      have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 -
        Polynomial.C (AdjoinRoot.root (Polynomial.X ^ 3 - Polynomial.C ξ) :
          PairingSexticExtensionFields p β ξ))
      simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C] at h
      simpa using h)).restrictScalars (ZMod p)).toLinearMap

/-- The `Fp¹²` Frobenius map `σ(a) := a^p` over the field `K := ZMod p` for a prime `p`, which is
`K`-linear. -/
noncomputable def fp12Frobenius (p : ℕ) [Fact p.Prime] (β : ZMod p)
    (ξ : PairingQuadraticExtensionFields p β) :
    PairingDegree12ExtensionFields p β ξ →ₗ[ZMod p] PairingDegree12ExtensionFields p β ξ :=
  (FiniteField.frobeniusAlgHom (ZMod p) (PairingDegree12ExtensionFields p β ξ)).toLinearMap

/-- `Fp¹²` cyclotomic squaring. Write `a = c_0 + c_1v + c_2v^2 + (d_0 + d_1v + d_2v^2)w` with
`c_k, d_k ∈ F`, whose coordinates are those of index `2k + i` and `6 + 2k + i`, let `s := vw` with
`s^2 = ξ`, and let `A := c_0 + d_1s`, `B := d_0 + c_2s`, `C := c_1 + d_2s`. With
`(x_0 + x_1s)^2 = (x_0^2 + ξx_1^2) + 2x_0x_1s` and the conjugation `t_0 + t_1s ↦ t_0 - t_1s`, the
output is read back from `A' := 3A^2 - 2Ā = c'_0 + d'_1s`, `B' := 3sC^2 + 2B̄ = d'_0 + c'_2s`, and
`C' := 3B^2 - 2C̄ = c'_1 + d'_2s`, so that
`c'_0 = 3(c_0^2 + ξd_1^2) - 2c_0`, `d'_1 = 6c_0d_1 + 2d_1`, `d'_0 = 6ξc_1d_2 + 2d_0`,
`c'_2 = 3(c_1^2 + ξd_2^2) - 2c_2`, `c'_1 = 3(d_0^2 + ξc_2^2) - 2c_1`, and `d'_2 = 6d_0c_2 + 2d_2`,
with the products in `F`. The coordinates of `a'` are given as polynomials in those of `a`. -/
noncomputable def fp12CyclotomicSquaring (p : ℕ) (β : ZMod p)
    (ξ : PairingQuadraticExtensionFields p β) : Fin 12 → MvPolynomial (Fin 12) (ZMod p) :=
  let S := MvPolynomial (Fin 12) (ZMod p)
  let m : (Fin 2 → S) → (Fin 2 → S) → Fin 2 → S :=
    coordMul (PairingQuadraticExtensionFields.basis p β) S
  let x : Fin 2 → S := fun i => C ((PairingQuadraticExtensionFields.basis p β).repr ξ i)
  let c : Fin 3 → Fin 2 → S := fun k i => X ⟨2 * k + i, by omega⟩
  let d : Fin 3 → Fin 2 → S := fun k i => X ⟨6 + 2 * k + i, by omega⟩
  let c' : Fin 3 → Fin 2 → S := ![3 • (m (c 0) (c 0) + m x (m (d 1) (d 1))) - 2 • c 0,
    3 • (m (d 0) (d 0) + m x (m (c 2) (c 2))) - 2 • c 1,
    3 • (m (c 1) (c 1) + m x (m (d 2) (d 2))) - 2 • c 2]
  let d' : Fin 3 → Fin 2 → S := ![6 • m x (m (c 1) (d 2)) + 2 • d 0,
    6 • m (c 0) (d 1) + 2 • d 1, 6 • m (d 0) (c 2) + 2 • d 2]
  fun o => (if (o : ℕ) < 6 then c' ⟨o / 2 % 3, by omega⟩ else d' ⟨o / 2 % 3, by omega⟩)
    ⟨o % 2, by omega⟩

end Catalogue
