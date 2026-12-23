import Catalogue.Support.JordanNonassociative

/-! The evolution algebras and their maps: O000252 (Evolution algebras in a natural basis), M000502
(Multiplication of the evolution algebras), M000773 (Evolution algebra squaring), M000774
(Evolution algebra associator), and M000957 (Evolution algebra evolution operator).

The evolution algebra `E(A)` of a `d × d` matrix `A = (a_ij)` over a field `F` is given by its
structure constants in the natural basis `e_1, …, e_d`, where `e_i` has the index `i - 1`. The
squaring map takes as variables the coordinates of its input in this basis. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The structure constants of `E(A)` in its natural basis: `e_i e_i := ∑ j, a_ij e_j`, and
`e_i e_j := 0` for `i ≠ j`. -/
def EvolutionAlgebras.tensor (d : ℕ) (F : Type*) [Field F] (A : Matrix (Fin d) (Fin d) F) :
    Tensor d d d F :=
  fun i j k => if i = j then A i k else 0

/-- The evolution algebra `E(A)` of a `d × d` matrix `A = (a_ij)` over a field `F`: the algebra
with natural basis `e_1, …, e_d` and the products `e_i e_i := ∑ j, a_ij e_j` and `e_i e_j := 0`
for `i ≠ j`. -/
abbrev EvolutionAlgebras (d : ℕ) (F : Type*) [Field F] (A : Matrix (Fin d) (Fin d) F) : Type _ :=
  StructAlg F (EvolutionAlgebras.tensor d F A)

/-- The natural basis `e_1, …, e_d` of `E(A)`. -/
noncomputable def EvolutionAlgebras.basis (d : ℕ) (F : Type*) [Field F]
    (A : Matrix (Fin d) (Fin d) F) : Basis (Fin d) F (EvolutionAlgebras d F A) :=
  StructAlg.basis

/-- The multiplication of `E(A)`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def evolutionAlgebraMultiplication (d : ℕ) (F : Type*) [Field F]
    (A : Matrix (Fin d) (Fin d) F) :
    EvolutionAlgebras d F A →ₗ[F] EvolutionAlgebras d F A →ₗ[F] EvolutionAlgebras d F A :=
  LinearMap.mul F (EvolutionAlgebras d F A)

/-- Squaring in `E(A)`, `x ↦ x^2 := xx = ∑ i j, x_i^2 a_ij e_j`: the coordinates of `x^2` in the
natural basis as polynomials in the coordinates of `x`. -/
noncomputable def evolutionAlgebraSquaring (d : ℕ) (F : Type*) [Field F]
    (A : Matrix (Fin d) (Fin d) F) : Fin d → MvPolynomial (Fin d) F :=
  diagonalPolynomial (EvolutionAlgebras.basis d F A) (EvolutionAlgebras.basis d F A)
    (LinearMap.mul F (EvolutionAlgebras d F A))

/-- The associator `(x, y, z) := (xy)z - x(yz)` of `E(A)`, a trilinear map. -/
noncomputable def evolutionAlgebraAssociator (d : ℕ) (F : Type*) [Field F]
    (A : Matrix (Fin d) (Fin d) F) :
    EvolutionAlgebras d F A →ₗ[F] EvolutionAlgebras d F A →ₗ[F] EvolutionAlgebras d F A →ₗ[F]
      EvolutionAlgebras d F A :=
  associatorMap F (EvolutionAlgebras d F A)

/-- The evolution operator of `E(A)`, the linear map `L` that sends each basis element `e_i` to
its square `e_i e_i`, so that `L(x) = ∑ i j, x_i a_ij e_j`. -/
noncomputable def evolutionAlgebraEvolutionOperator (d : ℕ) (F : Type*) [Field F]
    (A : Matrix (Fin d) (Fin d) F) : EvolutionAlgebras d F A →ₗ[F] EvolutionAlgebras d F A :=
  (EvolutionAlgebras.basis d F A).constr F fun i =>
    EvolutionAlgebras.basis d F A i * EvolutionAlgebras.basis d F A i

end Catalogue
