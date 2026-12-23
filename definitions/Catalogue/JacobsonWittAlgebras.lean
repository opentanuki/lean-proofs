import Catalogue.Support.LeibnizNilpotent

/-! The Jacobson-Witt algebras and their maps: O000215 (Jacobson-Witt algebras), M000465 (Bracket of
the Jacobson-Witt algebras), and M000953 (Jacobson-Witt algebra p-map).

For a prime `p` and a field `F` of characteristic `p`, let `O := F[x_1, …, x_n]/(x_1^p, …, x_n^p)`.
The Lie algebra `W(n; 1)` of derivations `∑ i, f_i ∂_i` of `O` is given by its structure constants
in the basis `x^α ∂_i`, `α ∈ {0, …, p - 1}^n`, ordered by `i` and then lexicographically by `α`: the
element `x^α ∂_i` has the index `(i - 1) p^n + t` for the number `t` whose base-`p` digits, most
significant first, are `α_1, …, α_n`. Its product is the bracket. The bracket is proved alternating,
but the Jacobi identity is not proved, so no Lie ring instance is given; the tests check it on basis
elements for `n = 1` and `p = 3, 5` only. The `p`-map sends `D` to the derivation `D^p`, whose
coordinates along `x^γ ∂_l` are the coefficients of `x^γ` in `D^p(x_l)`; it is given by polynomials
in the coordinates of `D`. For `n = 0` the type is the zero algebra; the record takes `n ≥ 1`. -/

namespace Catalogue

open OpenTanuki Module

namespace JacobsonWittAlgebras

/-- The index `i - 1` of the derivation `∂_i` of the basis element `x^α ∂_i` at the index `a`. -/
def der (n p a : ℕ) : ℕ := a / p ^ n

/-- The exponent vector `α` of the basis element `x^α ∂_i` at the index `a`. -/
def expo (n p a : ℕ) : Fin n → ℕ := digitsVec p n (a % p ^ n)

/-- The coefficient of `x^γ ∂_l` in `x^α ∂_i(x^β) ∂_j = β_i x^{α+β-ε_i} ∂_j`, which is `β_i` when
`β_i ≥ 1`, `l = j`, and `γ + ε_i = α + β`, and zero otherwise; `ε_i` is the `i`-th unit vector. -/
def part (n : ℕ) (R : Type*) [CommRing R] (i j l : ℕ) (α β γ : Fin n → ℕ) : R :=
  if l = j ∧ ∃ t : Fin n, (t : ℕ) = i ∧ 1 ≤ β t ∧
      ∀ s : Fin n, γ s + (if (s : ℕ) = i then 1 else 0) = α s + β s then
    ((∑ t : Fin n, if (t : ℕ) = i then β t else 0 : ℕ) : R)
  else 0

/-- The structure constants of `W(n; 1)`:
`[x^α ∂_i, x^β ∂_j] := x^α ∂_i(x^β) ∂_j - x^β ∂_j(x^α) ∂_i`, with `∂_i(x^β) = β_i x^{β - ε_i}` and
monomials with an exponent `p` or more read as zero. -/
def tensor (n p : ℕ) (R : Type*) [CommRing R] :
    Tensor (n * p ^ n) (n * p ^ n) (n * p ^ n) R :=
  fun a b c =>
    part n R (der n p a) (der n p b) (der n p c) (expo n p a) (expo n p b) (expo n p c) -
      part n R (der n p b) (der n p a) (der n p c) (expo n p b) (expo n p a) (expo n p c)

end JacobsonWittAlgebras

/-- The Jacobson-Witt algebra `W(n; 1)` over a field `F` of characteristic `p`: the Lie algebra of
derivations of `F[x_1, …, x_n]/(x_1^p, …, x_n^p)` with basis `x^α ∂_i` and bracket
`[f ∂_i, g ∂_j] := f ∂_i(g) ∂_j - g ∂_j(f) ∂_i`, the product of this type. For `n = 0` it is the
zero algebra; the record takes `n ≥ 1`. -/
abbrev JacobsonWittAlgebras (n p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] : Type _ :=
  StructAlg F (JacobsonWittAlgebras.tensor n p F)

/-- The basis `x^α ∂_i` of `W(n; 1)`, ordered by `i` and then lexicographically by `α`. -/
noncomputable def JacobsonWittAlgebras.basis (n p : ℕ) [Fact p.Prime] (F : Type*) [Field F]
    [CharP F p] : Basis (Fin (n * p ^ n)) F (JacobsonWittAlgebras n p F) :=
  StructAlg.basis

/-- The bracket of `W(n; 1)` is alternating. -/
theorem JacobsonWittAlgebras.mul_self (n p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p]
    (x : JacobsonWittAlgebras n p F) : x * x = 0 :=
  StructAlg.mul_self_of_tensor (fun a b c => by simp only [tensor]; ring)
    (fun a c => by simp only [tensor, sub_self]) x

/-- The bracket of `W(n; 1)`, the bilinear map `(x, y) ↦ [x, y]`, the product of
`JacobsonWittAlgebras n p F`. -/
noncomputable def jacobsonWittBracket (n p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    JacobsonWittAlgebras n p F →ₗ[F] JacobsonWittAlgebras n p F →ₗ[F] JacobsonWittAlgebras n p F :=
  LinearMap.mul F (JacobsonWittAlgebras n p F)

namespace JacobsonWittAlgebras

/-- The derivation `D = ∑ a, d_a x^{α_a} ∂_{i_a}` with coefficients `d` in a commutative ring `S`,
applied to the element `g = ∑ δ, g_δ x^δ` of `O` over `S`: the coefficient of `x^γ` in `D(g)` is
`∑ a δ, d_a g_δ δ_{i_a}` over the `a` and `δ` with `x^{α_a} ∂_{i_a}(x^δ) = δ_{i_a} x^γ`. Monomials
are indexed by `Fin (p^n)` through their base-`p` digits. -/
def applyDer (n p : ℕ) {S : Type*} [CommRing S] (d : Fin (n * p ^ n) → S) (g : Fin (p ^ n) → S) :
    Fin (p ^ n) → S :=
  fun γ => ∑ a : Fin (n * p ^ n), ∑ δ : Fin (p ^ n),
    d a * g δ * part n S (der n p a) (der n p a) (der n p a) (expo n p a) (digitsVec p n δ)
      (digitsVec p n γ)

/-- The variable `x_l` of `O`, the monomial whose exponent vector is the unit vector `ε_l`. -/
def variable_ (n p l : ℕ) {S : Type*} [CommRing S] : Fin (p ^ n) → S :=
  fun δ => if ∀ s : Fin n, digitsVec p n δ s = if (s : ℕ) = l then 1 else 0 then 1 else 0

end JacobsonWittAlgebras

/-- The `p`-map `D ↦ D^{[p]} := D^p` of `W(n; 1)` over a field `F` of characteristic `p`: the
coordinate of `D^p` along `x^γ ∂_l` is the coefficient of `x^γ` in `D^p(x_l)`, a polynomial in the
coordinates of `D`. -/
noncomputable def jacobsonWittPMap (n p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    Fin (n * p ^ n) → MvPolynomial (Fin (n * p ^ n)) F :=
  fun c => (JacobsonWittAlgebras.applyDer n p (fun a => MvPolynomial.X a))^[p]
    (JacobsonWittAlgebras.variable_ n p (JacobsonWittAlgebras.der n p c))
    ⟨c % p ^ n, Nat.mod_lt _ (pow_pos (Fact.out : p.Prime).pos n)⟩

end Catalogue
