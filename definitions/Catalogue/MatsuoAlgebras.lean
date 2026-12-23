import Catalogue.Support.JordanNonassociative

/-! The Matsuo algebras and their maps: O000223 (Matsuo algebras of Fischer spaces), M000473
(Multiplication of the Matsuo algebras), M000708 (Matsuo algebra squaring), and M000709 (Matsuo
algebra associator).

The space `Γ` is given by its points `0, …, d - 1` and its lines, each a set of three points, two
distinct points lying on at most one line: a `MatsuoAlgebras.PointLineSpace d`, which need not be a
Fischer space. The Matsuo algebra `M_η(Γ)` is given by its structure constants in the basis of axes
`a_p`, one for each point `p` in the order of the points. The record takes for `Γ` a Fischer space,
a partial linear space with three points on each line whose planes are dual affine planes of order
two or affine planes of order three, and a field `F` of characteristic other than `2`, which the
multiplication record M000473 does not repeat. The definitions take an invertible `2` (`[Invertible
(2 : F)]`), with `η/2 := η ⅟2`, and are stated for every partial linear space with three points on
each line; they agree with the record when `Γ` is a Fischer space. The squaring map takes as
variables the coordinates of its input in this basis. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- A partial linear space with three points on each line, on the points `0, …, d - 1`: a set of
lines, each a set of three points, such that two distinct points lie on at most one line. -/
structure MatsuoAlgebras.PointLineSpace (d : ℕ) where
  /-- The lines, as sets of points. -/
  lines : Finset (Finset (Fin d))
  /-- Every line has three points. -/
  card_line : ∀ l ∈ lines, l.card = 3
  /-- Two distinct points lie on at most one line. -/
  line_unique : ∀ l ∈ lines, ∀ l' ∈ lines, ∀ p q, p ≠ q → p ∈ l → q ∈ l → p ∈ l' → q ∈ l' → l = l'

/-- The structure constants of `M_η(Γ)` in the basis of axes: `a_p a_p := a_p`, and for distinct
points `p` and `q`, `a_p a_q := (η/2)(a_p + a_q - a_r)` when `p` and `q` lie on a line with third
point `r`, and `a_p a_q := 0` when they are not collinear. The coefficient of `a_r` is a sum over
the lines through `p` and `q`, of which there is at most one. -/
def MatsuoAlgebras.tensor {d : ℕ} (Γ : MatsuoAlgebras.PointLineSpace d) (F : Type*) [Field F]
    [Invertible (2 : F)]
    (η : F) : Tensor d d d F :=
  fun p q r =>
    if p = q then (if r = p then 1 else 0)
    else ∑ l ∈ Γ.lines.filter (fun l => p ∈ l ∧ q ∈ l),
      η * ⅟2 * ((if r = p then 1 else 0) + (if r = q then 1 else 0) -
        (if r ∈ l ∧ r ≠ p ∧ r ≠ q then 1 else 0))

/-- The Matsuo algebra `M_η(Γ)` of a partial linear space `Γ` with three points on each line, such
as a Fischer space, over a field `F`, for `η ∈ F`: the commutative algebra with one idempotent axis
`a_p` for each point `p` and the products `a_p a_q := (η/2)(a_p + a_q - a_r)` for collinear
`p ≠ q` with third point `r` and `a_p a_q := 0` for noncollinear `p` and `q`. -/
abbrev MatsuoAlgebras {d : ℕ} (Γ : MatsuoAlgebras.PointLineSpace d) (F : Type*) [Field F]
    [Invertible (2 : F)] (η : F) :
    Type _ :=
  StructAlg F (MatsuoAlgebras.tensor Γ F η)

/-- The basis of axes `a_p` of `M_η(Γ)`, in the order of the points. -/
noncomputable def MatsuoAlgebras.basis {d : ℕ} (Γ : MatsuoAlgebras.PointLineSpace d) (F : Type*)
    [Field F] [Invertible (2 : F)] (η : F) : Basis (Fin d) F (MatsuoAlgebras Γ F η) :=
  StructAlg.basis

/-- The multiplication of `M_η(Γ)`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def matsuoAlgebraMultiplication {d : ℕ} (Γ : MatsuoAlgebras.PointLineSpace d)
    (F : Type*) [Field F] [Invertible (2 : F)] (η : F) :
    MatsuoAlgebras Γ F η →ₗ[F] MatsuoAlgebras Γ F η →ₗ[F] MatsuoAlgebras Γ F η :=
  LinearMap.mul F (MatsuoAlgebras Γ F η)

/-- Squaring in `M_η(Γ)`, `x ↦ x^2 := xx`: the coordinates of `x^2` as polynomials in the
coordinates of `x`. -/
noncomputable def matsuoAlgebraSquaring {d : ℕ} (Γ : MatsuoAlgebras.PointLineSpace d) (F : Type*)
    [Field F] [Invertible (2 : F)] (η : F) : Fin d → MvPolynomial (Fin d) F :=
  diagonalPolynomial (MatsuoAlgebras.basis Γ F η) (MatsuoAlgebras.basis Γ F η)
    (LinearMap.mul F (MatsuoAlgebras Γ F η))

/-- The associator `(x, y, z) := (xy)z - x(yz)` of `M_η(Γ)`, a trilinear map. -/
noncomputable def matsuoAlgebraAssociator {d : ℕ} (Γ : MatsuoAlgebras.PointLineSpace d)
    (F : Type*) [Field F] [Invertible (2 : F)] (η : F) :
    MatsuoAlgebras Γ F η →ₗ[F] MatsuoAlgebras Γ F η →ₗ[F] MatsuoAlgebras Γ F η →ₗ[F]
      MatsuoAlgebras Γ F η :=
  associatorMap F (MatsuoAlgebras Γ F η)

end Catalogue
