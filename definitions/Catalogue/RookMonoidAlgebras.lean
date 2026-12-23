import Catalogue.Support.Combinatorial

/-! The rook monoid algebras and their maps: O000288 (Rook monoid algebras), M000538 (Multiplication
of the rook monoid algebras), M000875 (Rook monoid algebra squaring), M000876 (Rook monoid algebra
commutator), and M000912 (Rook monoid algebra anti-involution).

A partial bijection `σ : D → E` between subsets of `{1, …, n}` is written as the word `σ(1) ⋯ σ(n)`
with the entry `0` at the points outside `D`, and the rook monoid `R_n` is the `ListMonoid` of these
words under composition `pmul`. The algebra `F[R_n]` is Mathlib's `MonoidAlgebra` of this monoid,
with the basis `e_σ` in the lexicographic order of the words `(σ(1), …, σ(n))`, where an undefined
value `0` comes before `1, …, n`, as in the record. The number of elements is proved to be
`∑_k C(n, k)^2 k!` for `n ≤ 3` (`length_elems`), not in general. -/

namespace Catalogue

open OpenTanuki Module

namespace RookMonoidAlgebras

/-- The condition that a partial map written as a word is injective: its nonzero entries are
distinct. -/
def IsInjective (f : List ℕ) : Bool :=
  decide (f.filter (· ≠ 0)).Nodup

/-- Composites of partial bijections are partial bijections. -/
theorem isInjective_pmul {n : ℕ} (f g : List ℕ) (_ : f.length = n) (_ : ∀ v ∈ f, v ≤ n)
    (_ : g.length = n) (_ : ∀ v ∈ g, v ≤ n) (hf : IsInjective f = true)
    (hg : IsInjective g = true) : IsInjective (pmul f g) = true := by
  simp only [IsInjective, decide_eq_true_eq] at hf hg ⊢
  refine pairwise_pmul hg fun u v _ _ huv hfu hfv => ?_
  rcases Nat.lt_or_gt_of_ne huv with h | h
  · exact getD_rel_of_pairwise hf (by omega) hfu hfv
  · exact (getD_rel_of_pairwise hf (by omega) hfv hfu).symm

/-- The identity is injective. -/
theorem isInjective_pid (n : ℕ) : IsInjective (pid n) = true := by
  simp only [IsInjective, filter_pid, decide_eq_true_eq]
  exact (pid_pairwise_lt n).imp Nat.ne_of_lt

/-- The rook monoid `R_n` of the partial bijections between subsets of `{1, …, n}` under
composition, `(στ)(x) := σ(τ(x))` on the `x` with `τ(x)` in the domain of `σ`: its elements are
the words of length `n` over `0, 1, …, n` whose nonzero entries are distinct, in lexicographic
order. -/
def monoid (n : ℕ) : ListMonoid (List ℕ) :=
  ListMonoid.partialMaps n IsInjective (isInjective_pid n) isInjective_pmul

/-- For `n ≤ 3` the rook monoid has `∑_k C(n, k)^2 k!` elements: `1, 2, 7, 34`. -/
theorem length_elems : ∀ n < 4,
    (monoid n).elems.length = ∑ k ∈ Finset.range (n + 1), n.choose k ^ 2 * k.factorial := by
  decide

end RookMonoidAlgebras

/-- The rook monoid algebra `F[R_n]` over a field `F`: the algebra with basis `e_σ` for the partial
bijections `σ ∈ R_n` and product `e_σ e_τ := e_{στ}`. The record takes `n ≥ 1`; the definition also
accepts `n = 0`. -/
abbrev RookMonoidAlgebras (n : ℕ) (F : Type*) [Field F] : Type _ :=
  MonoidAlgebra F (RookMonoidAlgebras.monoid n).Carrier

/-- The basis `e_σ` of `F[R_n]`, in the lexicographic order of the words `(σ(1), …, σ(n))` with
`0` for an undefined value. -/
noncomputable def RookMonoidAlgebras.basis (n : ℕ) (F : Type*) [Field F] :
    Basis (Fin (RookMonoidAlgebras.monoid n).elems.length) F (RookMonoidAlgebras n F) :=
  (RookMonoidAlgebras.monoid n).basis F

/-- Multiplication of the rook monoid algebra, the bilinear map `(x, y) ↦ xy` of `F[R_n]`, whose
coordinates are `z_ρ := ∑_{στ = ρ} x_σ y_τ`. The record takes `n ≥ 1`; the definition also accepts
`n = 0`. -/
noncomputable def rookMonoidMultiplication (n : ℕ) (F : Type*) [Field F] :
    RookMonoidAlgebras n F →ₗ[F] RookMonoidAlgebras n F →ₗ[F] RookMonoidAlgebras n F :=
  LinearMap.mul F (RookMonoidAlgebras n F)

/-- Squaring in `F[R_n]`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis `e_σ` as
polynomials in the coordinates of `x`. The record takes `n ≥ 1`; the definition also accepts
`n = 0`. -/
noncomputable def rookMonoidSquaring (n : ℕ) (F : Type*) [Field F] :
    Fin (RookMonoidAlgebras.monoid n).elems.length →
      MvPolynomial (Fin (RookMonoidAlgebras.monoid n).elems.length) F :=
  diagonalPolynomial (RookMonoidAlgebras.basis n F) (RookMonoidAlgebras.basis n F)
    (LinearMap.mul F (RookMonoidAlgebras n F))

/-- The commutator of `F[R_n]`, the bilinear map `(x, y) ↦ xy - yx`. The record takes `n ≥ 1`; the
definition also accepts `n = 0`. -/
noncomputable def rookMonoidCommutator (n : ℕ) (F : Type*) [Field F] :
    RookMonoidAlgebras n F →ₗ[F] RookMonoidAlgebras n F →ₗ[F] RookMonoidAlgebras n F :=
  LinearMap.mul F (RookMonoidAlgebras n F) - (LinearMap.mul F (RookMonoidAlgebras n F)).flip

/-- The anti-involution `x* := ∑_σ x_σ e_{σ⁻¹}` of `F[R_n]`: the linear map that sends `e_σ` to the
sum of the basis elements `e_τ` with `τ = σ⁻¹`, the inverse partial bijection computed by `pinv`.
The record takes `n ≥ 1`; the definition also accepts `n = 0`. -/
noncomputable def rookMonoidAntiInvolution (n : ℕ) (F : Type*) [Field F] :
    RookMonoidAlgebras n F →ₗ[F] RookMonoidAlgebras n F :=
  basisRelabel (RookMonoidAlgebras.basis n F) fun a c =>
    pinv n ((RookMonoidAlgebras.monoid n).elems.get a) ==
      (RookMonoidAlgebras.monoid n).elems.get c

end Catalogue
