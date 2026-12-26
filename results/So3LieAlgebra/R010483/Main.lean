import Su2LieAlgebra.R010479.Main

/-! Over every commutative ring, the bracket of `so(3)` in the basis `L_1, L_2, L_3` has the
coordinates of the cross product of pure quaternions, so the separated dyadic circuits for the cross
product, and their costs in result R000019, are those of the bracket. -/

namespace So3LieAlgebra.R010483

open OpenTanuki Catalogue Module

/-- Let `R` be a commutative ring and `x, y ∈ R^3`. Then the bracket of `so(3)_R` at the elements
with coordinates `x` and `y` in the basis `L_1, L_2, L_3` has the coordinates of the cross product
of the pure quaternions with coordinates `x` and `y`. -/
theorem main (R : Type*) [CommRing R] (x y : Fin 3 → R) (k : Fin 3) :
    (So3LieAlgebra.basis R).repr (so3LieBracket R
      (∑ i, x i • So3LieAlgebra.basis R i) (∑ i, y i • So3LieAlgebra.basis R i)) k =
      pureQuaternionCrossProduct R x y k :=
  Su2LieAlgebra.R010479.so3_coords R x y k

end So3LieAlgebra.R010483
