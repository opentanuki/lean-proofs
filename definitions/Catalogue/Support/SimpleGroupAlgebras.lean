import Mathlib.Algebra.MonoidAlgebra.Module
import Mathlib.LinearAlgebra.Basis.Defs

/-! The group commutator map of a group algebra, used by the maps M002005 to M002107 of the group
algebras of the finite simple groups: the bilinear extension of the commutator `(g, h) ↦ g⁻¹h⁻¹gh`
of a group `G` to its group algebra `R[G]`. -/

namespace Catalogue.SimpleGroupAlgebras

/-- The group commutator map of `R[G]`: the bilinear map that sends the pair of basis elements
`(e_g, e_h)` to `e_{g⁻¹h⁻¹gh}`. -/
noncomputable def groupCommutatorMap (G R : Type*) [Group G] [CommRing R] :
    MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G →ₗ[R] MonoidAlgebra R G :=
  (MonoidAlgebra.basis G R).constr R fun g =>
    (MonoidAlgebra.basis G R).constr R fun h => MonoidAlgebra.single (g⁻¹ * h⁻¹ * g * h) 1

/-- The group commutator map sends `(e_g, e_h)` to `e_{g⁻¹h⁻¹gh}`. -/
theorem groupCommutatorMap_single (G R : Type*) [Group G] [CommRing R] (g h : G) :
    groupCommutatorMap G R (MonoidAlgebra.single g 1) (MonoidAlgebra.single h 1) =
      MonoidAlgebra.single (g⁻¹ * h⁻¹ * g * h) 1 := by
  rw [← MonoidAlgebra.basis_apply R g, ← MonoidAlgebra.basis_apply R h]
  simp only [groupCommutatorMap, Module.Basis.constr_basis]

end Catalogue.SimpleGroupAlgebras
