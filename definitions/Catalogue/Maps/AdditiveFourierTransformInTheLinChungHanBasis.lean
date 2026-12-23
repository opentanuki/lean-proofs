import Catalogue.Maps.AdditiveFourierTransform

/-! The additive Fourier transform in the Lin-Chung-Han basis: M001286 (Additive Fourier transform
over GF(2^m) in the Lin-Chung-Han basis). -/

namespace Catalogue

/-- The subspace vanishing polynomial `W_j(x) := ∏ l < 2^j, (x - ω_l)`, evaluated at `x`. -/
def subspaceVanishing {F : Type*} [Field F] {k : ℕ} (v : Fin k → F) (j : ℕ) (x : F) : F :=
  ∏ l ∈ Finset.range (2 ^ j), (x - subspacePoint v l)

/-- The Lin-Chung-Han basis polynomial `X_i(x) := ∏ j < k, (W_j(x) / W_j(v_j))^(i_j)` for the binary
digits `i_j` of `i`, evaluated at `x`. -/
def linChungHanPoly {F : Type*} [Field F] {k : ℕ} (v : Fin k → F) (i : ℕ) (x : F) : F :=
  ∏ j : Fin k, if i.testBit j then subspaceVanishing v j x / subspaceVanishing v j (v j) else 1

/-- The additive Fourier transform in the Lin-Chung-Han basis: the values
`d̂_l := ∑ i < 2^k, d_i X_i(β + ω_l)` of `[d] := ∑ i, d_i X_i` at the points `β + ω_l` of the
shifted span of `v_0, …, v_{k-1}`, for `l < 2^k`. The record's field is `F = GF(2^m)` and the
`v_j` are linearly independent over `GF(2)`, so that `W_j(v_j) ≠ 0`; the definition accepts every
field and every `v`. -/
def additiveFourierTransformInTheLinChungHanBasis (k : ℕ) (F : Type*) [Field F] (v : Fin k → F)
    (β : F) : (Fin (2 ^ k) → F) →ₗ[F] (Fin (2 ^ k) → F) :=
  (Matrix.of fun l i : Fin (2 ^ k) => linChungHanPoly v i (β + subspacePoint v l)).mulVecLin

end Catalogue
