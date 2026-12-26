import Su2LieAlgebra.R010479.Main

/-! Over every field, the bracket of `so(3)` in the basis `L_1, L_2, L_3` has the coordinates of the
bracket of `su(2)` in the basis `u_1, u_2, u_3`, so the circuit C000170 of the latter, which result
R010183 counts, computes the former as well. -/

namespace So3LieAlgebra.R010480

open OpenTanuki Catalogue Module

/-- Let `F` be a field and `x, y ∈ F^3`. Then the bracket of `so(3)_F` at the elements with
coordinates `x` and `y` in the basis `L_1, L_2, L_3` has the coordinates of the bracket of `su(2)`
at the elements with coordinates `x` and `y` in the basis `u_1, u_2, u_3`. -/
theorem main (F : Type*) [Field F] (x y : Fin 3 → F) (k : Fin 3) :
    (So3LieAlgebra.basis F).repr (so3LieBracket F
      (∑ i, x i • So3LieAlgebra.basis F i) (∑ i, y i • So3LieAlgebra.basis F i)) k =
      (Su2LieAlgebra.basis F).repr (su2LieBracket F
        (∑ i, x i • Su2LieAlgebra.basis F i) (∑ i, y i • Su2LieAlgebra.basis F i)) k :=
  (Su2LieAlgebra.R010479.su2_coords_so3 F x y k).symm

end So3LieAlgebra.R010480
