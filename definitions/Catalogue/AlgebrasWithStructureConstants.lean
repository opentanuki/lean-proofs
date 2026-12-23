import Catalogue.Support.PolynomialCrypto

/-! The algebras with given structure constants and their maps: O000128 (Algebras with given
structure constants), M000328 (Multiplication with given structure constants), M000696 (Squaring
with given structure constants), M000697 (Commutator with given structure constants), and
M000698 (Associator with given structure constants).

The structure constants are a tensor `c : Fin d → Fin d → Fin d → R`, with indices numbered from
`0`, so that `c i j k` is the record's `c_{i+1, j+1, k+1}`, and the algebra is
`StructAlg R c` with its standard basis `e_0, …, e_{d-1}`. Its product need not be associative,
commutative, or unital, so it has no `Ring` instance. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The algebra with structure constants `c`: the free `R`-module with basis `e_0, …, e_{d-1}`
and the bilinear product `e_i e_j := ∑ k, c i j k e_k`. -/
abbrev AlgebrasWithStructureConstants (d : ℕ) (R : Type*) [CommRing R]
    (c : Fin d → Fin d → Fin d → R) : Type _ :=
  StructAlg R (c : Tensor d d d R)

/-- The basis `e_0, …, e_{d-1}` of the algebra with structure constants `c`. -/
noncomputable def AlgebrasWithStructureConstants.basis (d : ℕ) (R : Type*) [CommRing R]
    (c : Fin d → Fin d → Fin d → R) :
    Basis (Fin d) R (AlgebrasWithStructureConstants d R c) :=
  StructAlg.basis

/-- Multiplication with structure constants `c`, the bilinear map `(x, y) ↦ xy` with
coordinates `z_k := ∑ i j, c i j k x_i y_j`. -/
noncomputable def structureConstantMultiplication (d : ℕ) (R : Type*) [CommRing R]
    (c : Fin d → Fin d → Fin d → R) :
    AlgebrasWithStructureConstants d R c →ₗ[R] AlgebrasWithStructureConstants d R c →ₗ[R]
      AlgebrasWithStructureConstants d R c :=
  LinearMap.mul R (AlgebrasWithStructureConstants d R c)

/-- Squaring with structure constants `c`, `x ↦ xx`: the coordinates
`z_k := ∑ i j, c i j k x_i x_j` as polynomials in the coordinates of `x`. -/
noncomputable def structureConstantSquaring (d : ℕ) (R : Type*) [CommRing R]
    (c : Fin d → Fin d → Fin d → R) : Fin d → MvPolynomial (Fin d) R :=
  diagonalPolynomial (AlgebrasWithStructureConstants.basis d R c)
    (AlgebrasWithStructureConstants.basis d R c)
    (LinearMap.mul R (AlgebrasWithStructureConstants d R c))

/-- The commutator with structure constants `c`, the bilinear map `(x, y) ↦ xy - yx` with
coordinates `z_k := ∑ i j, (c i j k - c j i k) x_i y_j`. -/
noncomputable def structureConstantCommutator (d : ℕ) (R : Type*) [CommRing R]
    (c : Fin d → Fin d → Fin d → R) :
    AlgebrasWithStructureConstants d R c →ₗ[R] AlgebrasWithStructureConstants d R c →ₗ[R]
      AlgebrasWithStructureConstants d R c :=
  LinearMap.mul R (AlgebrasWithStructureConstants d R c) -
    (LinearMap.mul R (AlgebrasWithStructureConstants d R c)).flip

/-- The associator with structure constants `c`, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)`. -/
noncomputable def structureConstantAssociator (d : ℕ) (R : Type*) [CommRing R]
    (c : Fin d → Fin d → Fin d → R) :
    AlgebrasWithStructureConstants d R c →ₗ[R] AlgebrasWithStructureConstants d R c →ₗ[R]
      AlgebrasWithStructureConstants d R c →ₗ[R] AlgebrasWithStructureConstants d R c :=
  associatorMap R (AlgebrasWithStructureConstants d R c)

end Catalogue
