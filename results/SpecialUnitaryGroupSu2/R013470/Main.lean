import SpecialUnitaryGroupSu2.R013469.Main

/-! The SU(2) adjoint action agrees up to signed permutations of the coordinates with the quaternion
sandwich product, so result R000064 for the latter holds for the former as well. -/

namespace SpecialUnitaryGroupSu2.R013470

open OpenTanuki Catalogue MvPolynomial

/-- Let `R` be a commutative ring. Then the quaternion sandwich product at the inputs moved by a
signed permutation of their coordinates has the coordinates of the SU(2) adjoint action, permuted
and with signs changed in the same way. -/
theorem main (R : Type*) [CommRing R] (q : Fin 4 → R) (x : Fin 3 → R) (k : Fin 3) :
    eval ![q 0, q 1, q 2, q 3, ![-x 2, x 1, x 0] 0, ![-x 2, x 1, x 0] 1, ![-x 2, x 1, x 0] 2] (quaternionSandwichProduct R k) =
      ![-(eval ![q 0, q 1, q 2, q 3, x 0, x 1, x 2] (su2AdjointAction R 2)), eval ![q 0, q 1, q 2, q 3, x 0, x 1, x 2] (su2AdjointAction R 1), eval ![q 0, q 1, q 2, q 3, x 0, x 1, x 2] (su2AdjointAction R 0)] k :=
  SpecialUnitaryGroupSu2.R013469.coords_D07 R q x k

end SpecialUnitaryGroupSu2.R013470
