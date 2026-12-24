import Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings
import Catalogue.Properties.Support.MatricesSemigroups
import Mathlib.LinearAlgebra.Matrix.Unique
import Mathlib.RingTheory.Nilpotent.Basic
import Mathlib.RingTheory.LocalRing.Basic

/-! The properties of the algebras `M_n(R[t]/(t^d))` of matrices over truncated polynomial rings
that the record O000104 asserts. The coefficient ring `R[t]/(t^d)` is `AdjoinRoot (X ^ d)`, with
`t` its root.

* `M_n(R[t]/(t^d))` is unital and associative over every commutative ring (`isUnital`,
  `isAssociative`), being Mathlib's ring of square matrices over a commutative ring.
* It is commutative for `n ≤ 1` (`isCommutative`), and for `n ≥ 2` and `d ≥ 1` it is not
  commutative over a nontrivial commutative ring, since `E_12 E_21 = E_11` and `E_21 E_12 = E_22`
  (`not_isCommutative`), and not local, since `E_11` is an idempotent other than `0` and `1`
  (`not_isLocal`).
* Over a field `F`, it is not semisimple for `n ≥ 1` and `d ≥ 2` (`not_isSemisimple`): the matrix
  `N := t^{d-1} E_11` is not zero, and `NXN = t^{2d-2} x_11 E_11 = 0`.
* Over a field `F` with `d ≥ 1`, the ring `F[t]/(t^d)` is local, since an element with a nonzero
  constant term is a unit plus a nilpotent element (`isLocalRing_coefficients`), and so is
  `M_1(F[t]/(t^d)) ≅ F[t]/(t^d)` (`isLocal`). -/

namespace Catalogue

open OpenTanuki Properties Polynomial

namespace MatrixAlgebrasOverTruncatedPolynomialRings

/-- For `d ≥ 1` and a nontrivial commutative ring `R`, the ring `R[t]/(t^d)` is nontrivial: `t^d`
does not divide `1`, since every multiple of `t^d` has constant coefficient `0`. -/
theorem nontrivial_coefficients {d : ℕ} (hd : 0 < d) (R : Type*) [CommRing R] [Nontrivial R] :
    Nontrivial (TruncatedCoefficients d R) := by
  refine ⟨⟨1, 0, fun h => ?_⟩⟩
  have hdvd : (X ^ d : R[X]) ∣ 1 := by
    rw [← AdjoinRoot.mk_eq_zero, map_one]
    exact h
  obtain ⟨q, hq⟩ := hdvd
  have h0 := congrArg (fun p : R[X] => p.coeff 0) hq
  simp only [coeff_one_zero, coeff_X_pow_mul', Nat.not_le.2 hd, ↓reduceIte] at h0
  exact one_ne_zero h0

/-- The `d`-th power of `t` vanishes in `R[t]/(t^d)`. -/
theorem root_pow_self (d : ℕ) (R : Type*) [CommRing R] :
    AdjoinRoot.root (X ^ d : R[X]) ^ d = 0 := by
  rw [← AdjoinRoot.mk_X, ← map_pow, AdjoinRoot.mk_self]

/-- For `d ≥ 1` and a field `F`, the ring `F[t]/(t^d)` is local: if the constant term `ε(x)` of
`x` is not zero, then `x` is the unit `ε(x)` plus the nilpotent element `x - ε(x)`, and the
constant terms of `a` and `1 - a` cannot both vanish. -/
theorem isLocalRing_coefficients {d : ℕ} (hd : 0 < d) (F : Type*) [Field F] :
    IsLocalRing (TruncatedCoefficients d F) := by
  have := nontrivial_coefficients hd F
  let ε : TruncatedCoefficients d F →+* F :=
    AdjoinRoot.lift (RingHom.id F) 0 (by simp [eval₂_X_pow, zero_pow hd.ne'])
  have hnil : ∀ x, ε x = 0 → IsNilpotent x := by
    intro x hx
    induction x using AdjoinRoot.induction_on with
    | ih p =>
      have hp : p.coeff 0 = 0 := by
        have : ε (AdjoinRoot.mk _ p) = p.eval₂ (RingHom.id F) 0 := AdjoinRoot.lift_mk _ p
        rw [hx, eval₂_at_zero, RingHom.id_apply] at this
        exact this.symm
      obtain ⟨q, rfl⟩ := X_dvd_iff.2 hp
      exact ⟨d, by rw [map_mul, AdjoinRoot.mk_X, mul_pow, root_pow_self, zero_mul]⟩
  have hunit : ∀ x, ε x ≠ 0 → IsUnit x := by
    intro x hx
    have hc : ε (x - AdjoinRoot.of _ (ε x)) = 0 := by
      rw [map_sub, AdjoinRoot.lift_of, RingHom.id_apply, sub_self]
    have := (hnil _ hc).isUnit_add_left_of_commute ((Ne.isUnit hx).map (AdjoinRoot.of _))
      (Commute.all _ _)
    rwa [add_sub_cancel] at this
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
  by_cases ha : ε a = 0
  · exact Or.inr (hunit _ (by rw [map_sub, map_one, ha, sub_zero]; exact one_ne_zero))
  · exact Or.inl (hunit _ ha)

/-- `M_n(R[t]/(t^d))` is unital, with the identity matrix as its identity. -/
theorem isUnital (n d : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (MatrixAlgebrasOverTruncatedPolynomialRings n d R) :=
  isUnital_of_mulOneClass _

/-- `M_n(R[t]/(t^d))` is associative. -/
theorem isAssociative (n d : ℕ) (R : Type*) [CommRing R] :
    IsAssociative (MatrixAlgebrasOverTruncatedPolynomialRings n d R) :=
  isAssociative_of_semigroup _

/-- `M_n(R[t]/(t^d))` is commutative for `n ≤ 1`. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 1) (d : ℕ) (R : Type*) [CommRing R] :
    IsCommutative (MatrixAlgebrasOverTruncatedPolynomialRings n d R) := by
  have : Subsingleton (Fin n) := Fin.subsingleton_iff_le_one.2 hn
  exact Matrix.isCommutative_of_subsingleton

/-- `M_n(R[t]/(t^d))` is not commutative for `n ≥ 2` and `d ≥ 1` over every nontrivial commutative
ring: the matrix units satisfy `E_12 E_21 = E_11 ≠ E_22 = E_21 E_12`. -/
theorem not_isCommutative {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) (R : Type*) [CommRing R]
    [Nontrivial R] : ¬IsCommutative (MatrixAlgebrasOverTruncatedPolynomialRings n d R) := by
  have := nontrivial_coefficients hd R
  exact Matrix.not_isCommutative (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff])

/-- `M_n(F[t]/(t^d))` is not semisimple for `n ≥ 1` and `d ≥ 2` over every field `F`: the matrix
`N := t^{d-1} E_11` is not zero, and `NXN = t^{d-1} x_11 t^{d-1} E_11 = 0` for every `X`. -/
theorem not_isSemisimple {n d : ℕ} (hn : 0 < n) (hd : 2 ≤ d) (F : Type*) [Field F] :
    ¬IsSemisimple (MatrixAlgebrasOverTruncatedPolynomialRings n d F) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  let t : TruncatedCoefficients (k + 2) F := AdjoinRoot.root (X ^ (k + 2))
  have ht : t ^ (k + 1) ≠ 0 := by
    show AdjoinRoot.root (X ^ (k + 2) : F[X]) ^ (k + 1) ≠ 0
    rw [← AdjoinRoot.mk_X, ← map_pow, Ne, AdjoinRoot.mk_eq_zero,
      _root_.pow_dvd_pow_iff X_ne_zero not_isUnit_X]
    omega
  refine not_isSemisimple_of_mul_mul_eq_zero
    (Matrix.single ⟨0, hn⟩ ⟨0, hn⟩ (t ^ (k + 1))) (fun h => ht ?_) fun X => ?_
  · simpa using congrFun (congrFun h ⟨0, hn⟩) ⟨0, hn⟩
  · rw [Matrix.single_mul_mul_single]
    have h0 : t ^ (k + 1) * X ⟨0, hn⟩ ⟨0, hn⟩ * t ^ (k + 1) =
        t ^ (k + 2) * (t ^ k * X ⟨0, hn⟩ ⟨0, hn⟩) := by ring
    rw [h0, root_pow_self, zero_mul, Matrix.single_zero]

/-- `M_n(F[t]/(t^d))` is local for `n = 1`, that is, for `1 ≤ n ≤ 1`, and `d ≥ 1` over every field
`F`, since `M_1(F[t]/(t^d)) ≅ F[t]/(t^d)`. -/
theorem isLocal {n d : ℕ} (hn₀ : 0 < n) (hn : n ≤ 1) (hd : 0 < d) (F : Type*) [Field F] :
    IsLocal (MatrixAlgebrasOverTruncatedPolynomialRings n d F) := by
  obtain rfl : n = 1 := le_antisymm hn hn₀
  exact (isLocal_congr Matrix.uniqueRingEquiv).2 (isLocalRing_coefficients hd F)

/-- `M_n(R[t]/(t^d))` is not local for `n ≥ 2` and `d ≥ 1` over every nontrivial commutative ring,
since the matrix unit `E_11` is an idempotent other than `0` and `1`. -/
theorem not_isLocal {n d : ℕ} (hn : 2 ≤ n) (hd : 0 < d) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsLocal (MatrixAlgebrasOverTruncatedPolynomialRings n d R) := by
  have := nontrivial_coefficients hd R
  exact not_isLocal_of_isIdempotentElem (Matrix.single ⟨0, by omega⟩ ⟨0, by omega⟩ 1)
    (Matrix.single_mul_single_self _) (Matrix.single_one_ne_zero _ _)
    (Matrix.single_self_ne_one (j := ⟨1, by omega⟩) (by simp [Fin.ext_iff]))

end MatrixAlgebrasOverTruncatedPolynomialRings

end Catalogue
