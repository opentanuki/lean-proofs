import Su2LieAlgebra.R010479.Main

/-! Over every field, the cross product of pure quaternions has the coordinates of the bracket of
`su(2)` in the basis `u_1, u_2, u_3`, so the circuit C000170 of the bracket, which result R010183
counts, computes the cross product as well. -/

namespace Quaternions.R010476

open OpenTanuki Catalogue Module

/-- Let `F` be a field and `x, y ∈ F^3`. Then the cross product of the pure quaternions with
coordinates `x` and `y` has the coordinates of the bracket of `su(2)` at the elements with
coordinates `x` and `y` in the basis `u_1, u_2, u_3`. -/
theorem main (F : Type*) [Field F] (x y : Fin 3 → F) (k : Fin 3) :
    pureQuaternionCrossProduct F x y k =
      (Su2LieAlgebra.basis F).repr (su2LieBracket F
        (∑ i, x i • Su2LieAlgebra.basis F i) (∑ i, y i • Su2LieAlgebra.basis F i)) k :=
  (Su2LieAlgebra.R010479.su2_coords F x y k).symm

end Quaternions.R010476
