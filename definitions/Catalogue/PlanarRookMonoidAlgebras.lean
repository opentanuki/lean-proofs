import Catalogue.Support.Combinatorial

/-! The planar rook monoid algebras and their maps: O000289 (Planar rook monoid algebras), M000539
(Multiplication of the planar rook monoid algebras), M000877 (Planar rook monoid algebra squaring),
M000878 (Planar rook monoid algebra commutator), and M000913 (Planar rook monoid algebra
anti-involution).

A partial bijection `σ` of `{1, …, n}` is written as the word `σ(1) ⋯ σ(n)` with the entry `0` at
the points outside its domain, and the planar rook monoid `𝒫_n` is the `ListMonoid` of the words of
the order-preserving partial bijections under composition `pmul`. The algebra `F[𝒫_n]` is Mathlib's
`MonoidAlgebra` of this monoid, with the basis `e_σ` in the lexicographic order of the words
`(σ(1), …, σ(n))`, where an undefined value `0` comes before `1, …, n`, as in the record. The number
of elements is proved to be `C(2n, n)` for `n ≤ 3` (`length_elems`), not in general. -/

namespace Catalogue

open OpenTanuki Module

namespace PlanarRookMonoidAlgebras

/-- The condition that a partial map written as a word is a planar partial bijection:
`σ(x) < σ(y)` whenever `x < y` in the domain, that is, the nonzero entries increase strictly from
left to right. -/
def IsPlanar (f : List ℕ) : Bool :=
  decide ((f.filter (· ≠ 0)).Pairwise (· < ·))

/-- Composites of planar partial bijections are planar. -/
theorem isPlanar_pmul {n : ℕ} (f g : List ℕ) (_ : f.length = n) (_ : ∀ v ∈ f, v ≤ n)
    (_ : g.length = n) (_ : ∀ v ∈ g, v ≤ n) (hf : IsPlanar f = true) (hg : IsPlanar g = true) :
    IsPlanar (pmul f g) = true := by
  simp only [IsPlanar, decide_eq_true_eq] at hf hg ⊢
  exact pairwise_pmul hg fun u v _ _ huv hfu hfv =>
    getD_rel_of_pairwise hf (by omega) hfu hfv

/-- The identity is planar. -/
theorem isPlanar_pid (n : ℕ) : IsPlanar (pid n) = true := by
  simp only [IsPlanar, filter_pid, decide_eq_true_eq]
  exact pid_pairwise_lt n

/-- The planar rook monoid `𝒫_n` of the partial bijections `σ` of `{1, …, n}` with `σ(x) < σ(y)`
whenever `x < y` in the domain, under the composition of the rook monoid: its elements are the
words of length `n` over `0, 1, …, n` whose nonzero entries increase strictly, in lexicographic
order. -/
def monoid (n : ℕ) : ListMonoid (List ℕ) :=
  ListMonoid.partialMaps n IsPlanar (isPlanar_pid n) isPlanar_pmul

/-- For `n ≤ 3` the planar rook monoid has `C(2n, n)` elements: `1, 2, 6, 20`. -/
theorem length_elems : ∀ n < 4, (monoid n).elems.length = (2 * n).choose n := by
  decide

end PlanarRookMonoidAlgebras

/-- The planar rook monoid algebra `F[𝒫_n]` over a field `F`: the algebra with basis `e_σ` for the
planar partial bijections `σ ∈ 𝒫_n` and product `e_σ e_τ := e_{στ}`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
abbrev PlanarRookMonoidAlgebras (n : ℕ) (F : Type*) [Field F] : Type _ :=
  MonoidAlgebra F (PlanarRookMonoidAlgebras.monoid n).Carrier

/-- The basis `e_σ` of `F[𝒫_n]`, in the lexicographic order of the words `(σ(1), …, σ(n))` with
`0` for an undefined value. -/
noncomputable def PlanarRookMonoidAlgebras.basis (n : ℕ) (F : Type*) [Field F] :
    Basis (Fin (PlanarRookMonoidAlgebras.monoid n).elems.length) F
      (PlanarRookMonoidAlgebras n F) :=
  (PlanarRookMonoidAlgebras.monoid n).basis F

/-- Multiplication of the planar rook monoid algebra, the bilinear map `(x, y) ↦ xy` of `F[𝒫_n]`,
whose coordinates are `z_ρ := ∑_{στ = ρ} x_σ y_τ`. The record takes `n ≥ 1`; the definition also
accepts `n = 0`. -/
noncomputable def planarRookMonoidMultiplication (n : ℕ) (F : Type*) [Field F] :
    PlanarRookMonoidAlgebras n F →ₗ[F] PlanarRookMonoidAlgebras n F →ₗ[F]
      PlanarRookMonoidAlgebras n F :=
  LinearMap.mul F (PlanarRookMonoidAlgebras n F)

/-- Squaring in `F[𝒫_n]`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis `e_σ` as
polynomials in the coordinates of `x`. The record takes `n ≥ 1`; the definition also accepts
`n = 0`. -/
noncomputable def planarRookMonoidSquaring (n : ℕ) (F : Type*) [Field F] :
    Fin (PlanarRookMonoidAlgebras.monoid n).elems.length →
      MvPolynomial (Fin (PlanarRookMonoidAlgebras.monoid n).elems.length) F :=
  diagonalPolynomial (PlanarRookMonoidAlgebras.basis n F) (PlanarRookMonoidAlgebras.basis n F)
    (LinearMap.mul F (PlanarRookMonoidAlgebras n F))

/-- The commutator of `F[𝒫_n]`, the bilinear map `(x, y) ↦ xy - yx`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
noncomputable def planarRookMonoidCommutator (n : ℕ) (F : Type*) [Field F] :
    PlanarRookMonoidAlgebras n F →ₗ[F] PlanarRookMonoidAlgebras n F →ₗ[F]
      PlanarRookMonoidAlgebras n F :=
  LinearMap.mul F (PlanarRookMonoidAlgebras n F) -
    (LinearMap.mul F (PlanarRookMonoidAlgebras n F)).flip

/-- The anti-involution `x* := ∑_σ x_σ e_{σ⁻¹}` of `F[𝒫_n]`: the linear map that sends `e_σ` to the
sum of the basis elements `e_τ` with `τ = σ⁻¹`, the inverse partial bijection computed by `pinv`.
The record takes `n ≥ 1`; the definition also accepts `n = 0`. -/
noncomputable def planarRookMonoidAntiInvolution (n : ℕ) (F : Type*) [Field F] :
    PlanarRookMonoidAlgebras n F →ₗ[F] PlanarRookMonoidAlgebras n F :=
  basisRelabel (PlanarRookMonoidAlgebras.basis n F) fun a c =>
    pinv n ((PlanarRookMonoidAlgebras.monoid n).elems.get a) ==
      (PlanarRookMonoidAlgebras.monoid n).elems.get c

end Catalogue
