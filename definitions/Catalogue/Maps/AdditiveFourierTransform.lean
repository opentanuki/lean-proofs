import Catalogue.Basic

/-! The additive Fourier transform: M001285 (Additive Fourier transform over GF(2^m)). -/

namespace Catalogue

/-- The point `ω_l := l_0v_0 + l_1v_1 + ⋯ + l_{k-1}v_{k-1}` of the span of `v_0, …, v_{k-1}`, for
the binary digits `l_t` of `l`. -/
def subspacePoint {F : Type*} [Field F] {k : ℕ} (v : Fin k → F) (l : ℕ) : F :=
  ∑ t : Fin k, if l.testBit t then v t else 0

/-- The additive Fourier transform: the values `f̂_l := ∑ i < 2^k, f_i (β + ω_l)^i` of
`f = ∑ i < 2^k, f_i x^i` at the points `β + ω_l` of the shifted span of `v_0, …, v_{k-1}`, for
`l < 2^k`. The record's field is `F = GF(2^m)` and `v_0, …, v_{k-1}` are linearly independent over
`GF(2)`, so that the points are distinct; the definition accepts every field and every `v`. -/
def additiveFourierTransform (k : ℕ) (F : Type*) [Field F] (v : Fin k → F) (β : F) :
    (Fin (2 ^ k) → F) →ₗ[F] (Fin (2 ^ k) → F) :=
  (Matrix.of fun l i : Fin (2 ^ k) => (β + subspacePoint v l) ^ (i : ℕ)).mulVecLin

end Catalogue
