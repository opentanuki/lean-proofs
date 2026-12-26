import Su2LieAlgebra.R010479.Main

/-! Over every field, the bracket of `su(2)` in the basis `u_1, u_2, u_3` has the coordinates of the
cross product of pure quaternions, so the separated dyadic circuits for the cross product, and their
costs in result R000020, are those of the bracket. -/

namespace Su2LieAlgebra.R010478

open OpenTanuki Catalogue Module

/-- Let `F` be a field and `x, y ∈ F^3`. Then the bracket of `su(2)` at the elements with
coordinates `x` and `y` in the basis `u_1, u_2, u_3` has the coordinates of the cross product of the
pure quaternions with coordinates `x` and `y`. -/
theorem main (F : Type*) [Field F] (x y : Fin 3 → F) (k : Fin 3) :
    (Su2LieAlgebra.basis F).repr (su2LieBracket F
      (∑ i, x i • Su2LieAlgebra.basis F i) (∑ i, y i • Su2LieAlgebra.basis F i)) k =
      pureQuaternionCrossProduct F x y k :=
  Su2LieAlgebra.R010479.su2_coords F x y k

end Su2LieAlgebra.R010478
