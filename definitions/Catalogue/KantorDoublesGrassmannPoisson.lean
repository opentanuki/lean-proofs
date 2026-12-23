import Catalogue.Support.JordanNonassociative

/-! The Kantor doubles of the Grassmann-Poisson superalgebras and their multiplication: O000240
(Kantor doubles of the Grassmann-Poisson superalgebras) and M000490 (Multiplication of the Kantor
doubles of Grassmann algebras).

The Grassmann algebra `Γ_n` on `e_1, …, e_n` has the basis of monomials `e_S = e_{i_1} ⋯ e_{i_k}`
for `S = {i_1 < ⋯ < i_k}`. The record orders them in increasing order of their index sets; here
`e_S` has the index `∑ s ∈ S, 2^(s-1)`, so that the binary digits of an index `a` give `S`, with
digit `s` (from `0`) standing for the generator `e_{s+1}`. The superalgebra
`J(Γ_n) := Γ_n ⊕ Γ̄_n` is given by its structure constants in the basis of the monomials `e_S`
(indices `a < 2^n`) followed by their copies `ē_S` (indices `2^n + a`). The record takes a field
`F` of characteristic zero; the definitions, whose structure constants are integers, are stated
over every field. -/

namespace Catalogue

open OpenTanuki Finset Module

namespace KantorDoublesGrassmannPoisson

/-- The length `|S|` of the monomial `e_S` with index `a`, the number of its binary digits `1`
among the first `n`. -/
def length (n a : ℕ) : ℕ :=
  (univ.filter fun s : Fin n => a.testBit s).card

/-- The grading of the basis of `J(Γ_n)`: `e_S` has the parity `|S| mod 2`, and its copy `ē_S` the
reversed parity `|S| + 1 mod 2`. -/
def parity (n : ℕ) (a : Fin (2 ^ (n + 1))) : ZMod 2 :=
  if (a : ℕ) < 2 ^ n then (length n a : ZMod 2) else (length n (a - 2 ^ n) + 1 : ZMod 2)

/-- The coefficient of `e_U` (index `c`) in the product `e_S e_T` of `Γ_n` (indices `a` and `b`):
`e_S e_T = (-1)^N(S, T) e_{S ∪ T}` with `N(S, T) := #{(s, t) ∈ S × T : s > t}` when
`S ∩ T = ∅`, and `e_S e_T = 0` otherwise. -/
def grassmannCoeff (n : ℕ) (F : Type*) [Field F] (a b c : ℕ) : F :=
  if a &&& b = 0 ∧ a ||| b = c then
    (-1) ^ (univ.filter fun st : Fin n × Fin n =>
      st.2 < st.1 ∧ a.testBit st.1 ∧ b.testBit st.2).card
  else 0

/-- The sign `(-1)^(l-1)` of the derivation `∂_j` on the monomial `e_S` (index `a`) when `j` is the
`l`-th element of `S`: `-1` raised to the number of elements of `S` smaller than `j`, for a
generator `e_{j+1}` given by the binary digit `j`. -/
def partialSign (n : ℕ) (F : Type*) [Field F] (a j : ℕ) : F :=
  (-1) ^ (univ.filter fun s : Fin n => (s : ℕ) < j ∧ a.testBit s).card

/-- The coefficient of `e_U` (index `c`) in the bracket
`{e_S, e_T} := (-1)^p(e_S) ∑ j, ∂_j e_S ∂_j e_T` of the monomials with indices `a` and `b`, where
`∂_j` removes `e_j` from a monomial with the sign `partialSign` and gives `0` on the monomials
without `e_j`. -/
def bracketCoeff (n : ℕ) (F : Type*) [Field F] (a b c : ℕ) : F :=
  (-1) ^ length n a * ∑ j : Fin n,
    if a.testBit j ∧ b.testBit j then
      partialSign n F a j * partialSign n F b j * grassmannCoeff n F (a - 2 ^ (j : ℕ))
        (b - 2 ^ (j : ℕ)) c
    else 0

/-- The structure constants of `J(Γ_n)` in the basis `e_S, ē_S`: for monomials `a = e_S` and
`b = e_T`, `a • b := ab`, `a • b̄ := (ab)‾`, `ā • b := (-1)^p(b) (ab)‾`, and
`ā • b̄ := (-1)^p(b) {a, b}`. -/
def tensor (n : ℕ) (F : Type*) [Field F] : Tensor (2 ^ (n + 1)) (2 ^ (n + 1)) (2 ^ (n + 1)) F :=
  fun a b c =>
    if (a : ℕ) < 2 ^ n ∧ (b : ℕ) < 2 ^ n then
      (if (c : ℕ) < 2 ^ n then grassmannCoeff n F a b c else 0)
    else if (a : ℕ) < 2 ^ n then
      (if 2 ^ n ≤ (c : ℕ) then grassmannCoeff n F a (b - 2 ^ n) (c - 2 ^ n) else 0)
    else if (b : ℕ) < 2 ^ n then
      (if 2 ^ n ≤ (c : ℕ) then (-1) ^ length n b * grassmannCoeff n F (a - 2 ^ n) b (c - 2 ^ n)
        else 0)
    else if (c : ℕ) < 2 ^ n then
      (-1) ^ length n (b - 2 ^ n) * bracketCoeff n F (a - 2 ^ n) (b - 2 ^ n) c
    else 0

end KantorDoublesGrassmannPoisson

/-- The Kantor double `J(Γ_n) := Γ_n ⊕ Γ̄_n` of the Grassmann algebra `Γ_n` with its Poisson
bracket `{f, g} := (-1)^p(f) ∑ j, ∂_j f ∂_j g`, over a field `F`, with the products `a • b := ab`,
`a • b̄ := (ab)‾`, `ā • b := (-1)^p(b) (ab)‾`, and `ā • b̄ := (-1)^p(b) {a, b}`. -/
abbrev KantorDoublesGrassmannPoisson (n : ℕ) (F : Type*) [Field F] : Type _ :=
  StructAlg F (KantorDoublesGrassmannPoisson.tensor n F)

/-- The basis of `J(Γ_n)`: the monomials `e_S` with the index `∑ s ∈ S, 2^(s-1)`, followed by their
copies `ē_S` in the same order. -/
noncomputable def KantorDoublesGrassmannPoisson.basis (n : ℕ) (F : Type*) [Field F] :
    Basis (Fin (2 ^ (n + 1))) F (KantorDoublesGrassmannPoisson n F) :=
  StructAlg.basis

/-- The multiplication of `J(Γ_n)`, the bilinear map `(x, y) ↦ x • y`. -/
noncomputable def kantorDoubleGrassmannMultiplication (n : ℕ) (F : Type*) [Field F] :
    KantorDoublesGrassmannPoisson n F →ₗ[F] KantorDoublesGrassmannPoisson n F →ₗ[F]
      KantorDoublesGrassmannPoisson n F :=
  LinearMap.mul F (KantorDoublesGrassmannPoisson n F)

end Catalogue
