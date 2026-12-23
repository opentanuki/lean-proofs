import Catalogue.Support.Combinatorial

/-! The partial cyclic shift monoid algebras and their maps: O000291 (Partial cyclic shift monoid
algebras), M000541 (Multiplication of the partial cyclic shift monoid algebras), M000881 (Partial
cyclic shift monoid algebra squaring), M000882 (Partial cyclic shift monoid algebra commutator), and
M000915 (Partial cyclic shift monoid algebra anti-involution).

A partial bijection `σ` of `{1, …, n}` is written as the word `σ(1) ⋯ σ(n)` with the entry `0` at
the points outside its domain, and the composite is `pmul`. As in the record, the partial cyclic
shifts are ordered lexicographically by their words, where `0` comes first; their number is proved
to be `1 + ∑_{k=1}^{n} k C(n, k)^2` for `n ≤ 3` (`length_elems`), not in general. The algebra is
given by the structure constants `e_σ e_τ := e_{στ}` in this basis, through `listMonoidTensor`. That
composites of partial cyclic shifts are again partial cyclic shifts is not proved here, so the
monoid structure of Mathlib's `MonoidAlgebra` is not used, and no ring or algebra instance is given;
the tests check selected products for `n ≤ 3`. -/

namespace Catalogue

open OpenTanuki Module

namespace PartialCyclicShiftMonoidAlgebras

/-- The condition that a partial map written as a word is a partial cyclic shift: listing its
values in the order of its domain `a_1 < ⋯ < a_k` gives distinct values `v_i = σ(a_i)`, and for
the image `b_1 < ⋯ < b_k` in increasing order there is a `j` with `v_i = b_{(i + j) mod k}` for
all `i`, that is, `v` is the rotation of `b` by `j`. -/
def IsCyclicShift (f : List ℕ) : Bool :=
  let v := f.filter (· != 0)
  decide v.Nodup && (List.range (v.length + 1)).any fun j =>
    v == (v.insertionSort (· ≤ ·)).rotate j

/-- The partial cyclic shifts of `{1, …, n}` as words, in lexicographic order. -/
def elems (n : ℕ) : List (List ℕ) :=
  (words (List.range (n + 1)) n).filter IsCyclicShift

/-- The structure constants `e_σ e_τ := e_{στ}` of `F[PCS_n]` in the basis of partial cyclic
shifts, for the composite `(στ)(x) := σ(τ(x))`. -/
def tensor (n : ℕ) (F : Type*) [Field F] :
    Tensor (elems n).length (elems n).length (elems n).length F :=
  listMonoidTensor (elems n) pmul F

/-- For `n ≤ 3` there are `1 + ∑_{k=1}^{n} k C(n, k)^2` partial cyclic shifts: `1, 2, 7, 31`. -/
theorem length_elems : ∀ n < 4,
    (elems n).length = 1 + ∑ k ∈ Finset.range (n + 1), k * n.choose k ^ 2 := by
  decide

end PartialCyclicShiftMonoidAlgebras

/-- The partial cyclic shift monoid algebra `F[PCS_n]` over a field `F`: the algebra with basis
`e_σ` for the partial cyclic shifts `σ` of `{1, …, n}` and product `e_σ e_τ := e_{στ}`. The record
takes `n ≥ 1`; the definition also accepts `n = 0`. -/
abbrev PartialCyclicShiftMonoidAlgebras (n : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (PartialCyclicShiftMonoidAlgebras.tensor n F)

/-- The basis `e_σ` of `F[PCS_n]`, in the lexicographic order of the words of the partial cyclic
shifts. -/
noncomputable def PartialCyclicShiftMonoidAlgebras.basis (n : ℕ) (F : Type*) [Field F] :
    Basis (Fin (PartialCyclicShiftMonoidAlgebras.elems n).length) F
      (PartialCyclicShiftMonoidAlgebras n F) :=
  StructAlg.basis

/-- Multiplication of the partial cyclic shift monoid algebra, the bilinear map `(x, y) ↦ xy` of
`F[PCS_n]`, whose coordinates are `z_ρ := ∑_{στ = ρ} x_σ y_τ`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
noncomputable def partialCyclicShiftMonoidMultiplication (n : ℕ) (F : Type*) [Field F] :
    PartialCyclicShiftMonoidAlgebras n F →ₗ[F] PartialCyclicShiftMonoidAlgebras n F →ₗ[F]
      PartialCyclicShiftMonoidAlgebras n F :=
  LinearMap.mul F (PartialCyclicShiftMonoidAlgebras n F)

/-- Squaring in `F[PCS_n]`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis `e_σ` as
polynomials in the coordinates of `x`. The record takes `n ≥ 1`; the definition also accepts
`n = 0`. -/
noncomputable def partialCyclicShiftMonoidSquaring (n : ℕ) (F : Type*) [Field F] :
    Fin (PartialCyclicShiftMonoidAlgebras.elems n).length →
      MvPolynomial (Fin (PartialCyclicShiftMonoidAlgebras.elems n).length) F :=
  diagonalPolynomial (PartialCyclicShiftMonoidAlgebras.basis n F)
    (PartialCyclicShiftMonoidAlgebras.basis n F)
    (LinearMap.mul F (PartialCyclicShiftMonoidAlgebras n F))

/-- The commutator of `F[PCS_n]`, the bilinear map `(x, y) ↦ xy - yx`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
noncomputable def partialCyclicShiftMonoidCommutator (n : ℕ) (F : Type*) [Field F] :
    PartialCyclicShiftMonoidAlgebras n F →ₗ[F] PartialCyclicShiftMonoidAlgebras n F →ₗ[F]
      PartialCyclicShiftMonoidAlgebras n F :=
  LinearMap.mul F (PartialCyclicShiftMonoidAlgebras n F) -
    (LinearMap.mul F (PartialCyclicShiftMonoidAlgebras n F)).flip

/-- The anti-involution `x* := ∑_σ x_σ e_{σ⁻¹}` of `F[PCS_n]`: the linear map that sends `e_σ` to
the sum of the basis elements `e_τ` with `τ = σ⁻¹`, the inverse partial bijection computed by
`pinv`. The record takes `n ≥ 1`; the definition also accepts `n = 0`. -/
noncomputable def partialCyclicShiftMonoidAntiInvolution (n : ℕ) (F : Type*) [Field F] :
    PartialCyclicShiftMonoidAlgebras n F →ₗ[F] PartialCyclicShiftMonoidAlgebras n F :=
  basisRelabel (PartialCyclicShiftMonoidAlgebras.basis n F) fun a c =>
    pinv n ((PartialCyclicShiftMonoidAlgebras.elems n).get a) ==
      (PartialCyclicShiftMonoidAlgebras.elems n).get c

end Catalogue
