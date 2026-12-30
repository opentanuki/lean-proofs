import Catalogue.ComplexNumbers
import Catalogue.TruncatedPolynomialAlgebras
import Catalogue.GreenAlgebrasCyclicPrimeOrder
import Catalogue.StrictlyUpperTriangularMatrixAlgebras
import Catalogue.MatrixAlgebrasOverTruncatedPolynomialRings
import Catalogue.BooleanUnionSemilatticeAlgebras
import Catalogue.FreeCommutativeMoufangLoopAlgebrasExponent3

/-! Every object below has a finite basis in the catalogue, so as a module over its coefficient ring
it is free of finite rank. The instances read both facts off that basis, so that `bilinearRank`,
`algebraRank`, and `Module.finrank` apply to the object's maps without further hypotheses.

The truncated polynomial algebras `R[x]/(x^n)` and the coefficient rings `R[t]/(t^d)` of
`MatrixAlgebrasOverTruncatedPolynomialRings` are the same type, so the instances for the former also
serve the latter. The monoid algebras `BooleanUnionSemilatticeAlgebras n F` and
`FreeCommutativeMoufangLoopAlgebrasExponent3 n R` are free already by `MonoidAlgebra.instFree`. The
first is finite by its basis. The basis of the second is indexed through a numbering of the loop
`F_n`, so finiteness holds whenever the loop is finite, which an instance records as a hypothesis. -/

namespace Catalogue

open Module

/-! ### The complex numbers `R[i]/(i^2 + 1)` -/

instance ComplexNumbers.instModuleFree (R : Type*) [CommRing R] :
    Module.Free R (ComplexNumbers R) :=
  .of_basis (ComplexNumbers.basis R)

instance ComplexNumbers.instModuleFinite (R : Type*) [CommRing R] :
    Module.Finite R (ComplexNumbers R) :=
  .of_basis (ComplexNumbers.basis R)

/-! ### The truncated polynomial algebras `R[x]/(x^n)` -/

instance TruncatedPolynomialAlgebras.instModuleFree (n : ℕ) (R : Type*) [CommRing R] :
    Module.Free R (TruncatedPolynomialAlgebras n R) :=
  .of_basis (TruncatedPolynomialAlgebras.basis n R)

instance TruncatedPolynomialAlgebras.instModuleFinite (n : ℕ) (R : Type*) [CommRing R] :
    Module.Finite R (TruncatedPolynomialAlgebras n R) :=
  .of_basis (TruncatedPolynomialAlgebras.basis n R)

/-! ### The Green algebras `A_p(R)` of the cyclic group of prime order `p` -/

instance GreenAlgebrasCyclicPrimeOrder.instModuleFree (p : ℕ) [Fact p.Prime] (R : Type*)
    [CommRing R] : Module.Free R (GreenAlgebrasCyclicPrimeOrder p R) :=
  .of_basis (GreenAlgebrasCyclicPrimeOrder.basis p R)

instance GreenAlgebrasCyclicPrimeOrder.instModuleFinite (p : ℕ) [Fact p.Prime] (R : Type*)
    [CommRing R] : Module.Finite R (GreenAlgebrasCyclicPrimeOrder p R) :=
  .of_basis (GreenAlgebrasCyclicPrimeOrder.basis p R)

/-! ### The strictly upper triangular matrices `N_n(R)` -/

instance StrictlyUpperTriangularMatrixAlgebras.instModuleFree (n : ℕ) (R : Type*) [CommRing R] :
    Module.Free R (StrictlyUpperTriangularMatrixAlgebras n R) :=
  .of_basis (StrictlyUpperTriangularMatrixAlgebras.basis n R)

instance StrictlyUpperTriangularMatrixAlgebras.instModuleFinite (n : ℕ) (R : Type*) [CommRing R] :
    Module.Finite R (StrictlyUpperTriangularMatrixAlgebras n R) :=
  .of_basis (StrictlyUpperTriangularMatrixAlgebras.basis n R)

/-! ### The matrix algebras `M_n(R[t]/(t^d))` -/

instance MatrixAlgebrasOverTruncatedPolynomialRings.instModuleFree (n d : ℕ) (R : Type*)
    [CommRing R] : Module.Free R (MatrixAlgebrasOverTruncatedPolynomialRings n d R) :=
  .of_basis (MatrixAlgebrasOverTruncatedPolynomialRings.basis n d R)

instance MatrixAlgebrasOverTruncatedPolynomialRings.instModuleFinite (n d : ℕ) (R : Type*)
    [CommRing R] : Module.Finite R (MatrixAlgebrasOverTruncatedPolynomialRings n d R) :=
  .of_basis (MatrixAlgebrasOverTruncatedPolynomialRings.basis n d R)

/-! ### The Boolean union semilattice algebras `F[2^[n], ∪]` -/

instance BooleanUnionSemilatticeAlgebras.instModuleFinite (n : ℕ) (F : Type*) [Field F] :
    Module.Finite F (BooleanUnionSemilatticeAlgebras n F) :=
  .of_basis (BooleanUnionSemilatticeAlgebras.basis n F)

/-! ### The loop algebras `R[F_n]` of the free commutative Moufang loops of exponent three -/

/-- A numbering of `F_n` by `Fin N` makes `R[F_n]` finite over `R`. -/
theorem FreeCommutativeMoufangLoopAlgebrasExponent3.moduleFinite_of_equiv (n : ℕ) (R : Type*)
    [CommRing R] {N : ℕ} (e : FreeCommutativeMoufangLoopsExponent3 n ≃ Fin N) :
    Module.Finite R (FreeCommutativeMoufangLoopAlgebrasExponent3 n R) :=
  .of_basis (FreeCommutativeMoufangLoopAlgebrasExponent3.basis n R e)

/-- When `F_n` is finite, `R[F_n]` is finite over `R`. -/
instance FreeCommutativeMoufangLoopAlgebrasExponent3.instModuleFinite (n : ℕ) (R : Type*)
    [CommRing R] [Finite (FreeCommutativeMoufangLoopsExponent3 n)] :
    Module.Finite R (FreeCommutativeMoufangLoopAlgebrasExponent3 n R) :=
  FreeCommutativeMoufangLoopAlgebrasExponent3.moduleFinite_of_equiv n R
    (Finite.equivFin (FreeCommutativeMoufangLoopsExponent3 n))

end Catalogue
