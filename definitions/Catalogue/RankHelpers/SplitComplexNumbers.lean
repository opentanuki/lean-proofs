import Catalogue.SplitComplexNumbers

/-! The split-complex numbers `R[j]/(j^2 - 1)` over a commutative ring `R` form a free `R`-module
of rank two with the basis `1, j` of their record. The two instances below record this, so that
the tensor rank of split-complex multiplication can be stated. -/

namespace Catalogue.SplitComplexNumbers

/-- Over every commutative ring `R`, the split-complex numbers are a finitely generated
`R`-module, spanned by `1` and `j`. -/
instance instModuleFinite (R : Type*) [CommRing R] : Module.Finite R (SplitComplexNumbers R) :=
  Module.Finite.of_basis (SplitComplexNumbers.basis R)

/-- Over every commutative ring `R`, the split-complex numbers are a free `R`-module with the
basis `1, j`. -/
instance instModuleFree (R : Type*) [CommRing R] : Module.Free R (SplitComplexNumbers R) :=
  Module.Free.of_basis (SplitComplexNumbers.basis R)

end Catalogue.SplitComplexNumbers
