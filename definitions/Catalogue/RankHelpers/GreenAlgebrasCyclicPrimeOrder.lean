import Catalogue.GreenAlgebrasCyclicPrimeOrder

/-! The Green algebra of the cyclic group of prime order `p` over a commutative ring `R` is a free
`R`-module of rank `p`, with the basis `v_1, …, v_p` of its record. The two instances below record
this, so that the tensor rank of its multiplication can be stated. -/

namespace Catalogue.GreenAlgebrasCyclicPrimeOrder

/-- Over every commutative ring `R`, the Green algebra of the cyclic group of prime order `p` is
a finitely generated `R`-module. -/
instance instModuleFinite (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    Module.Finite R (GreenAlgebrasCyclicPrimeOrder p R) :=
  Module.Finite.of_basis (GreenAlgebrasCyclicPrimeOrder.basis p R)

/-- Over every commutative ring `R`, the Green algebra of the cyclic group of prime order `p` is
a free `R`-module with the basis of its record. -/
instance instModuleFree (p : ℕ) [Fact p.Prime] (R : Type*) [CommRing R] :
    Module.Free R (GreenAlgebrasCyclicPrimeOrder p R) :=
  Module.Free.of_basis (GreenAlgebrasCyclicPrimeOrder.basis p R)

end Catalogue.GreenAlgebrasCyclicPrimeOrder
