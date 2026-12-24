import Catalogue.NaturalMaps.FieldNormsTraces
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.Trace.Basic

/-! Checks of the field norms and traces: the norm of the identity is one and its trace is the degree
of the field over its prime field, reduced in the prime field; and one value of each map at another
element, computed independently: at the generator `y` of a field `K[y]/(f)` with `f` monic of degree
`d`, the norm is `(-1)^d f(0)` and the trace is minus the coefficient of `y^(d-1)` in `f` (AES:
`1` and `0`; GHASH: `1` and `0`; binary fields: `f(0)`; `𝔽_p²` over `𝔽_p` for a prime `p`: trace
`0` at `u` and `4` at `2 + 3u`), and at the scalar `2` of the sextic and degree-12 pairing fields
the norm is `2^6`, respectively `2^12`, and the trace is `12`, respectively `24`. -/

namespace Catalogue.Tests.FieldNormsTraces

open Catalogue OpenTanuki MvPolynomial Module Polynomial Finset

section Values

variable {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] {d : ℕ}

/-- The norm polynomial evaluated at the coordinates of `x` is the norm of `x`. -/
theorem aeval_normPolynomial_eq_norm (b : Basis (Fin d) R A) (x : A) :
    aeval (b.repr x) (normPolynomial b 0) = Algebra.norm R x := by
  rw [aeval_normPolynomial, LinearMap.det_toMatrix, Algebra.norm_apply]
  rfl

/-- The trace form at `x` is the trace of `x`. -/
theorem traceForm_eq_trace (b : Basis (Fin d) R A) (x : A) :
    traceForm b x 0 = Algebra.trace R A x := by
  rw [Algebra.trace_eq_matrix_trace b]
  simp [traceForm, Matrix.trace]
  rfl

/-- The norm of the generator of `K[y]/(f)` for a monic `f` of degree `d` is `(-1)^d f(0)`. -/
theorem norm_root {K : Type*} [Field K] {f : K[X]} (hf : f.Monic) :
    Algebra.norm K (AdjoinRoot.root f) = (-1) ^ f.natDegree * f.coeff 0 := by
  have h := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis hf.ne_zero)
  rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic hf] at h
  exact h

/-- The trace of the generator of `K[y]/(f)` for a monic `f` of degree `d ≥ 1` is minus the
coefficient of `y^(d-1)` in `f`. -/
theorem trace_root {K : Type*} [Field K] {f : K[X]} (hf : f.Monic) (hd : 0 < f.natDegree) :
    Algebra.trace K (AdjoinRoot f) (AdjoinRoot.root f) = -f.coeff (f.natDegree - 1) := by
  have _ : Nontrivial (AdjoinRoot f) := AdjoinRoot.nontrivial f
    (by rw [degree_eq_natDegree hf.ne_zero]; exact_mod_cast hd.ne')
  have h := PowerBasis.trace_gen_eq_nextCoeff_minpoly (AdjoinRoot.powerBasis hf.ne_zero)
  rw [AdjoinRoot.minpoly_powerBasis_gen_of_monic hf, nextCoeff_of_natDegree_pos hd] at h
  exact h

end Values

/-- The AES polynomial `y^8 + y^4 + y^3 + y + 1` is monic of degree 8. -/
theorem aes_monic : (Polynomial.X ^ 8 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1 : (ZMod 2)[X]).Monic := by monicity!

theorem aes_natDegree : (Polynomial.X ^ 8 + Polynomial.X ^ 4 + Polynomial.X ^ 3 + Polynomial.X + 1 : (ZMod 2)[X]).natDegree = 8 := by
  compute_degree!

/-- The norm of the generator `y` of the AES field is `(-1)^8 · 1 = 1`. -/
example : aeval (AesField.basis.repr (AdjoinRoot.root _)) (aesFieldNorm 0) = 1 := by
  rw [aesFieldNorm, aeval_normPolynomial_eq_norm, norm_root aes_monic, aes_natDegree]
  simp

/-- The trace of the generator `y` of the AES field is minus the coefficient of `y^7`, `0`. -/
example : aesFieldTrace (AdjoinRoot.root _) 0 = 0 := by
  rw [aesFieldTrace, traceForm_eq_trace, trace_root aes_monic (by rw [aes_natDegree]; norm_num),
    aes_natDegree]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

/-- The GHASH polynomial `y^128 + y^7 + y^2 + y + 1` is monic of degree 128. -/
theorem ghash_monic : (Polynomial.X ^ 128 + Polynomial.X ^ 7 + Polynomial.X ^ 2 + Polynomial.X + 1 :
    (ZMod 2)[X]).Monic := by monicity!

theorem ghash_natDegree : (Polynomial.X ^ 128 + Polynomial.X ^ 7 + Polynomial.X ^ 2 + Polynomial.X + 1 :
    (ZMod 2)[X]).natDegree = 128 := by
  compute_degree!

/-- The norm of the generator `y` of the GHASH field is `(-1)^128 · 1 = 1`. -/
example : aeval (GhashField.basis.repr (AdjoinRoot.root _)) (ghashFieldNorm 0) = 1 := by
  rw [ghashFieldNorm, aeval_normPolynomial_eq_norm, norm_root ghash_monic, ghash_natDegree]
  simp

/-- The trace of the generator `y` of the GHASH field is minus the coefficient of `y^127`, `0`. -/
example : ghashFieldTrace (AdjoinRoot.root _) 0 = 0 := by
  rw [ghashFieldTrace, traceForm_eq_trace,
    trace_root ghash_monic (by rw [ghash_natDegree]; norm_num), ghash_natDegree]
  simp [Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_one]

/-- The norm of the generator of the binary field `𝔽_2[y]/(g)`, `g` of degree `n`, is
`(-1)^n g(0) = g(0)`. -/
example (n : ℕ) (g : Polynomial (ZMod 2)) (hdeg : g.degree ≤ n)
    (hcoeff : g.coeff n = 1) :
    aeval ((BinaryExtensionFields.basis n g hdeg hcoeff).repr (AdjoinRoot.root g))
      (binaryFieldNorm n g hdeg hcoeff 0) = g.coeff 0 := by
  have hg := monic_of_degree_le n hdeg hcoeff
  rw [binaryFieldNorm, aeval_normPolynomial_eq_norm, norm_root hg]
  have h1 : (-1 : ZMod 2) = 1 := by decide
  rw [h1, one_pow, one_mul]

/-- The trace of the generator `u` of `𝔽_p[u]/(u^2 - β)` is `0`, for a prime `p`. -/
example (p : ℕ) [Fact p.Prime] (β : ZMod p) : fp2Trace p β (AdjoinRoot.root _) 0 = 0 := by
  rw [fp2Trace, traceForm_eq_trace,
    trace_root (monic_X_pow_sub_C β two_ne_zero) (by rw [natDegree_X_pow_sub_C]; norm_num),
    natDegree_X_pow_sub_C]
  simp [Polynomial.coeff_X_pow]

/-- The trace of `2 + 3u` in `𝔽_p[u]/(u^2 - β)` is `2 · 2 + 3 · 0 = 4`, for a prime `p`. -/
example (p : ℕ) [Fact p.Prime] (β : ZMod p) :
    fp2Trace p β (algebraMap (ZMod p) _ 2 + 3 • AdjoinRoot.root _) 0 = 4 := by
  rw [fp2Trace, traceForm_eq_trace, map_add, map_nsmul,
    Algebra.trace_algebraMap_of_basis (PairingQuadraticExtensionFields.basis p β),
    trace_root (monic_X_pow_sub_C β two_ne_zero) (by rw [natDegree_X_pow_sub_C]; norm_num),
    natDegree_X_pow_sub_C]
  simp [Polynomial.coeff_X_pow]
  norm_num

/-- The norm of the scalar `2` of the sextic pairing field is `2^6`. -/
example (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    aeval ((PairingSexticExtensionFields.basis p β ξ).repr (algebraMap (ZMod p) _ 2))
      (fp6Norm p β ξ 0) = 2 ^ 6 := by
  rw [fp6Norm, aeval_normPolynomial_eq_norm,
    Algebra.norm_algebraMap_of_basis (PairingSexticExtensionFields.basis p β ξ), Fintype.card_fin]

/-- The trace of the scalar `2` of the sextic pairing field is `6 · 2 = 12`. -/
example (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    fp6Trace p β ξ (algebraMap (ZMod p) _ 2) 0 = 12 := by
  rw [fp6Trace, traceForm_eq_trace,
    Algebra.trace_algebraMap_of_basis (PairingSexticExtensionFields.basis p β ξ), Fintype.card_fin]
  norm_num

/-- The norm of the scalar `2` of the degree-12 pairing field is `2^12`. -/
example (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    aeval ((PairingDegree12ExtensionFields.basis p β ξ).repr (algebraMap (ZMod p) _ 2))
      (fp12Norm p β ξ 0) = 2 ^ 12 := by
  rw [fp12Norm, aeval_normPolynomial_eq_norm,
    Algebra.norm_algebraMap_of_basis (PairingDegree12ExtensionFields.basis p β ξ), Fintype.card_fin]

/-- The trace of the scalar `2` of the degree-12 pairing field is `12 · 2 = 24`. -/
example (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    fp12Trace p β ξ (algebraMap (ZMod p) _ 2) 0 = 24 := by
  rw [fp12Trace, traceForm_eq_trace,
    Algebra.trace_algebraMap_of_basis (PairingDegree12ExtensionFields.basis p β ξ), Fintype.card_fin]
  norm_num

/-- The norm of the identity is one. -/
example  :
    aeval (AesField.basis.repr 1) (aesFieldNorm  0) = 1 := by
  rw [aesFieldNorm, normPolynomial, AlgHom.map_det, AlgHom.mapMatrix_apply, map_mulMatrixPolynomial,
    LinearMap.mulLeft_one, LinearMap.toMatrix_id, Matrix.det_one]

/-- The trace of the identity is the dimension, 8, as an element of the prime field. -/
example  :
    aesFieldTrace  1 0 = (8 : ℕ) := by
  simp [aesFieldTrace, traceForm_apply]

/-- The norm of the identity is one. -/
example  :
    aeval (GhashField.basis.repr 1) (ghashFieldNorm  0) = 1 := by
  rw [ghashFieldNorm, normPolynomial, AlgHom.map_det, AlgHom.mapMatrix_apply, map_mulMatrixPolynomial,
    LinearMap.mulLeft_one, LinearMap.toMatrix_id, Matrix.det_one]

/-- The trace of the identity is the dimension, 128, as an element of the prime field. -/
example  :
    ghashFieldTrace  1 0 = (128 : ℕ) := by
  simp [ghashFieldTrace, traceForm_apply]

/-- The norm of the identity is one. -/
example (n : ℕ) (g : Polynomial (ZMod 2)) (hdeg : g.degree ≤ n) (hcoeff : g.coeff n = 1) :
    aeval ((BinaryExtensionFields.basis n g hdeg hcoeff).repr 1) (binaryFieldNorm n g hdeg hcoeff 0) = 1 := by
  rw [binaryFieldNorm, normPolynomial, AlgHom.map_det, AlgHom.mapMatrix_apply, map_mulMatrixPolynomial,
    LinearMap.mulLeft_one, LinearMap.toMatrix_id, Matrix.det_one]

/-- The trace of the identity is the dimension, 2, as an element of the prime field. -/
example (p : ℕ) (β : ZMod p) :
    fp2Trace p β 1 0 = (2 : ℕ) := by
  simp [fp2Trace, traceForm_apply]

/-- The norm of the identity is one. -/
example (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    aeval ((PairingSexticExtensionFields.basis p β ξ).repr 1) (fp6Norm p β ξ 0) = 1 := by
  rw [fp6Norm, normPolynomial, AlgHom.map_det, AlgHom.mapMatrix_apply, map_mulMatrixPolynomial,
    LinearMap.mulLeft_one, LinearMap.toMatrix_id, Matrix.det_one]

/-- The trace of the identity is the dimension, 6, as an element of the prime field. -/
example (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    fp6Trace p β ξ 1 0 = (6 : ℕ) := by
  simp [fp6Trace, traceForm_apply]

set_option maxHeartbeats 1000000 in
/-- The norm of the identity is one. -/
example (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    aeval ((PairingDegree12ExtensionFields.basis p β ξ).repr 1) (fp12Norm p β ξ 0) = 1 := by
  rw [fp12Norm, normPolynomial, AlgHom.map_det, AlgHom.mapMatrix_apply, map_mulMatrixPolynomial,
    LinearMap.mulLeft_one, LinearMap.toMatrix_id, Matrix.det_one]

/-- The trace of the identity is the dimension, 12, as an element of the prime field. -/
example (p : ℕ) (β : ZMod p) (ξ : PairingQuadraticExtensionFields p β) :
    fp12Trace p β ξ 1 0 = (12 : ℕ) := by
  simp [fp12Trace, traceForm_apply]

end Catalogue.Tests.FieldNormsTraces
