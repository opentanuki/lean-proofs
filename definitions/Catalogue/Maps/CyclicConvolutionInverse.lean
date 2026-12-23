import Catalogue.CyclicGroupAlgebras

/-! The inverse in the group algebras of the cyclic groups: M001622 (Cyclic convolution inverse).

For `x = ∑ i < n, x_i e_i` in `F[C_n]` over a field `F`, the circulant matrix `C_x` has the entries
`(C_x)_{kj} := x_{(k-j) mod n}`, and the coordinates of `x⁻¹` are `C_x⁻¹ u` for the coordinate
vector `u` of `e_0`, as rational functions of `x_0, …, x_{n-1}` in the field of
`Complexity/Division`. The index difference `k - j` is the subtraction of `Fin n`, which is
modulo `n`. -/

namespace Catalogue

open OpenTanuki

/-- The inverse `x⁻¹ := C_x⁻¹ u = det(C_x)⁻¹ adj(C_x) u` in `F[C_n]`, where
`(C_x)_{kj} := x_{(k-j) mod n}` and `u` is the coordinate vector of `e_0`, as rational functions
of the coordinates `x_0, …, x_{n-1}` over a field `F`. -/
noncomputable def cyclicConvolutionInverse (n : ℕ) [NeZero n] (F : Type*) [Field F] :
    Fin n → StraightLine.Division.RatFun n F :=
  let C : Matrix (Fin n) (Fin n) (StraightLine.Division.RatFun n F) :=
    Matrix.of fun k j => StraightLine.Division.vars n F (k - j)
  C⁻¹.mulVec (Pi.single 0 1)

end Catalogue
