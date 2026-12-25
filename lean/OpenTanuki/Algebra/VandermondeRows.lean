import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-! Rows of a rectangular Vandermonde matrix.

Let `ζ_0, …, ζ_{t-1}` be distinct elements of a field `K` and let `V` be the `t × p` matrix with
entries `V_bg = ζ_b^g`. Row `b` of `V` lists the values at `ζ_b` of the monomials of degree less
than `p`. Any `m ≤ p` rows of `V` are linearly independent. Indeed, their first `m` columns form
the square Vandermonde matrix of `m` distinct nodes, whose determinant is nonzero, and a linear
relation among the rows restricts to a relation among the rows of that square matrix. In
particular, any `p` rows of `V` form a square matrix with nonzero determinant. -/

namespace OpenTanuki

open Matrix

variable {K : Type*} [Field K]

/-- Any `m ≤ p` rows of a Vandermonde matrix with distinct nodes are linearly independent. Let
`ζ` be an injective family of `t` elements of a field `K`, and let `e` be an injective map from
`Fin m` to `Fin t`, with `m ≤ p`. Then the vectors `(ζ_{e a}^g)_{g < p}`, one for each `a`, are
linearly independent. -/
theorem linearIndependent_vandermonde_rows {t p m : ℕ} {ζ : Fin t → K}
    (hζ : Function.Injective ζ) {e : Fin m → Fin t} (he : Function.Injective e) (hm : m ≤ p) :
    LinearIndependent K fun a : Fin m => fun g : Fin p => ζ (e a) ^ (g : ℕ) := by
  have hdet : (Matrix.vandermonde (ζ ∘ e)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr (hζ.comp he)
  have hW := Matrix.linearIndependent_rows_of_det_ne_zero hdet
  let f : (Fin p → K) →ₗ[K] (Fin m → K) := LinearMap.funLeft K K (Fin.castLE hm)
  refine LinearIndependent.of_comp f ?_
  convert hW using 1
  funext a j
  simp [f, LinearMap.funLeft, Matrix.vandermonde_apply]

/-- Any `m ≤ p` rows of a Vandermonde matrix with distinct nodes, indexed by an arbitrary finite
type, are linearly independent. Let `ζ` be an injective family of `t` elements of a field `K`, let
`ι` be a finite type with at most `p` elements, and let `e : ι → Fin t` be injective. Then the
vectors `(ζ_{e a}^g)_{g < p}`, one for each `a`, are linearly independent. -/
theorem linearIndependent_vandermonde_rows_of_card_le {ι : Type*} [Fintype ι] {t p : ℕ}
    {ζ : Fin t → K} (hζ : Function.Injective ζ) {e : ι → Fin t} (he : Function.Injective e)
    (hcard : Fintype.card ι ≤ p) :
    LinearIndependent K fun a : ι => fun g : Fin p => ζ (e a) ^ (g : ℕ) := by
  let σ := Fintype.equivFin ι
  have h := linearIndependent_vandermonde_rows hζ (he.comp σ.symm.injective) hcard
  have h' := h.comp σ σ.injective
  convert h' using 1
  funext a
  simp

/-- Any set of at most `p` rows of a Vandermonde matrix with distinct nodes is linearly
independent. Let `ζ` be an injective family of `t` elements of a field `K` and let `s` be a set of
at most `p` row indices. Then the rows `(ζ_b^g)_{g < p}` for `b ∈ s` are linearly independent. -/
theorem linearIndependent_vandermonde_rows_finset {t p : ℕ} {ζ : Fin t → K}
    (hζ : Function.Injective ζ) (s : Finset (Fin t)) (hs : s.card ≤ p) :
    LinearIndependent K fun b : s => fun g : Fin p => ζ b ^ (g : ℕ) :=
  linearIndependent_vandermonde_rows_of_card_le hζ Subtype.val_injective
    (by rwa [Fintype.card_coe])

/-- Any `p` rows of a `t × p` Vandermonde matrix with distinct nodes form a square matrix with
nonzero determinant. Let `ζ` be an injective family of `t` elements of a field `K` and let
`e : Fin p → Fin t` be injective. Then the `p × p` matrix with entries `ζ_{e a}^g` has nonzero
determinant. -/
theorem det_vandermonde_rows_ne_zero {t p : ℕ} {ζ : Fin t → K} (hζ : Function.Injective ζ)
    {e : Fin p → Fin t} (he : Function.Injective e) :
    ((Matrix.of fun (b : Fin t) (g : Fin p) => ζ b ^ (g : ℕ)).submatrix e id).det ≠ 0 := by
  have : (Matrix.of fun (b : Fin t) (g : Fin p) => ζ b ^ (g : ℕ)).submatrix e id =
      Matrix.vandermonde (ζ ∘ e) := by
    ext a g
    simp [Matrix.vandermonde_apply]
  rw [this]
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (hζ.comp he)

end OpenTanuki
