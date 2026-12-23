import Catalogue.Support.LeibnizNilpotent

/-! The differentiation Novikov algebras on truncated polynomials and their maps: O000243
(Differentiation Novikov algebras on truncated polynomials), M000493 (Differentiation Novikov
product), M000748 (Differentiation Novikov algebra squaring), M000749 (Differentiation Novikov
algebra commutator), and M000750 (Differentiation Novikov algebra associator).

For a prime `p` and a field `F` of characteristic `p`, the algebra is `F[x]/(x^p)` with the product
`f ∘ g := f g'`. It is given by its structure constants in the basis `1, x, …, x^{p-1}`, where `x^i`
has index `i`, and its squaring map takes as variables the coordinates of its input in this basis.
The structure constants make sense for every `p`, and the types and maps take the record's
conditions, a prime `p` and the characteristic `p`, as instance arguments. -/

namespace Catalogue

open OpenTanuki Module

/-- The structure constants of `F[x]/(x^p)` with the product `f ∘ g := f g'`: with `x^i` at
index `i`, `x^i ∘ x^j := j x^{i+j-1}`, which is zero when `j = 0` or `i + j - 1 ≥ p`. -/
def DifferentiationNovikovAlgebras.tensor (p : ℕ) (R : Type*) [CommRing R] : Tensor p p p R :=
  fun a b c => if (c : ℕ) + 1 = (a : ℕ) + b then ((b : ℕ) : R) else 0

/-- The differentiation Novikov algebra on `F[x]/(x^p)`, for a prime `p` and a field `F` of
characteristic `p`: the vector space with basis `1, x, …, x^{p-1}` and the product
`f ∘ g := f g'`, so that `x^i ∘ x^j := j x^{i+j-1}`. -/
abbrev DifferentiationNovikovAlgebras (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [CharP F p] : Type _ :=
  StructAlg F (DifferentiationNovikovAlgebras.tensor p F)

/-- The basis `1, x, …, x^{p-1}` of the differentiation Novikov algebra. -/
noncomputable def DifferentiationNovikovAlgebras.basis (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [CharP F p] :
    Basis (Fin (p)) F (DifferentiationNovikovAlgebras p F) :=
  StructAlg.basis

/-- The product of the differentiation Novikov algebra, the bilinear map `(f, g) ↦ f ∘ g := f g'`.
-/
noncomputable def differentiationNovikovProduct (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [CharP F p] :
    DifferentiationNovikovAlgebras p F →ₗ[F] DifferentiationNovikovAlgebras p F →ₗ[F]
      DifferentiationNovikovAlgebras p F :=
  LinearMap.mul F (DifferentiationNovikovAlgebras p F)

/-- Squaring in the differentiation Novikov algebra, `f ↦ f ∘ f`, which is `f f'`: the coordinates
of `f ∘ f` in the basis `1, x, …, x^{p-1}` as polynomials in the coordinates of `f`. -/
noncomputable def differentiationNovikovSquaring (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [CharP F p] :
    Fin (p) → MvPolynomial (Fin (p)) F :=
  diagonalPolynomial (DifferentiationNovikovAlgebras.basis p F)
    (DifferentiationNovikovAlgebras.basis p F)
    (LinearMap.mul F (DifferentiationNovikovAlgebras p F))

/-- The commutator of the differentiation Novikov algebra, the bilinear map
`(f, g) ↦ [f, g] := f ∘ g - g ∘ f`, which is `f g' - g f'`. -/
noncomputable def differentiationNovikovCommutator (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [CharP F p] :
    DifferentiationNovikovAlgebras p F →ₗ[F] DifferentiationNovikovAlgebras p F →ₗ[F]
      DifferentiationNovikovAlgebras p F :=
  commutatorMap F (DifferentiationNovikovAlgebras p F)

/-- The associator of the differentiation Novikov algebra, the trilinear map
`(f, g, h) ↦ (f, g, h) := (f ∘ g) ∘ h - f ∘ (g ∘ h)`, which is `-f g h''`. -/
noncomputable def differentiationNovikovAssociator (p : ℕ) [Fact p.Prime]
    (F : Type*) [Field F] [CharP F p] :
    DifferentiationNovikovAlgebras p F →ₗ[F] DifferentiationNovikovAlgebras p F →ₗ[F]
      DifferentiationNovikovAlgebras p F →ₗ[F] DifferentiationNovikovAlgebras p F :=
  associatorMap F (DifferentiationNovikovAlgebras p F)

end Catalogue
