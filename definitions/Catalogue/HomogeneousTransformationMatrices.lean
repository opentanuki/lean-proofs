import Catalogue.TwoBlockUpperTriangularMatrixAlgebras

/-! The homogeneous transformation matrices and their maps: O000326 (Homogeneous transformation
matrices), M001117 (Homogeneous transformation matrix multiplication), M001118 (Composition of
homogeneous transformations), M001119 (Homogeneous transformation of a point), and M001603 (Inverse
of a homogeneous transformation).

The algebra `T_{3,1}(R)` is the two-block upper triangular algebra `T_{3,1}(R)` of record O000103,
with the same basis `E_11, E_12, E_13, E_14, E_21, …, E_34, E_44`. The other maps act on
transformations `(A | t)` given by the twelve entries of the `3 × 4` matrix above the fixed last row
`(0, 0, 0, 1)`, in row-major order; the inverse is a rational map over a field. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The algebra `T_{3,1}(R)` of `4 × 4` matrices `((A, t), (0, c))` over a commutative ring `R`,
with `A` a `3 × 3` matrix, `t` a column of length `3`, and `c ∈ R`: the two-block upper triangular
algebra with diagonal blocks of sizes `3` and `1`. -/
abbrev HomogeneousTransformationMatrices (R : Type*) [CommRing R] : Type _ :=
  TwoBlockUpperTriangularMatrixAlgebras 3 1 R

/-- The basis `E_11, E_12, E_13, E_14, E_21, E_22, E_23, E_24, E_31, E_32, E_33, E_34, E_44` of
`T_{3,1}(R)`. -/
noncomputable def HomogeneousTransformationMatrices.basis (R : Type*) [CommRing R] :
    Basis (Fin 13) R (HomogeneousTransformationMatrices R) :=
  (TwoBlockUpperTriangularMatrixAlgebras.basis 3 1 R).reindex (finCongr (by norm_num))

/-- The multiplication of `T_{3,1}(R)`,
`((A, t), (0, c)) ((A', t'), (0, c')) = ((AA', At' + c't), (0, cc'))`. -/
noncomputable def homogeneousTransformationMultiplication (R : Type*) [CommRing R] :
    HomogeneousTransformationMatrices R →ₗ[R] HomogeneousTransformationMatrices R →ₗ[R]
      HomogeneousTransformationMatrices R :=
  LinearMap.mul R (HomogeneousTransformationMatrices R)

/-- The `4 × 4` matrix `T(A, t) = ((A, t), (0, 1))` of the transformation with the `3 × 4` matrix
`(A | t)`. -/
def homogeneousMatrix {S : Type*} [CommRing S] (M : Matrix (Fin 3) (Fin 4) S) :
    Matrix (Fin 4) (Fin 4) S :=
  Matrix.of fun k j => if h : (k : ℕ) < 3 then M ⟨k, h⟩ j else if (j : ℕ) = 3 then 1 else 0

/-- The composition `T(A_1, t_1) T(A_2, t_2) = T(A, t)` with `A := A_1 A_2` and
`t := A_1 t_2 + t_1`: the entries of `(A | t)` in row-major order as polynomials in the variables
`X 0, …, X 11` of `(A_1 | t_1)` and `X 12, …, X 23` of `(A_2 | t_2)`. -/
noncomputable def homogeneousTransformationComposition (R : Type*) [CommRing R] :
    Fin 12 → MvPolynomial (Fin (12 + 12)) R :=
  vecOfMatrix ((Matrix.of fun i j => X (Fin.castAdd 12 (finProdFinEquiv (i, j))) :
      Matrix (Fin 3) (Fin 4) (MvPolynomial (Fin (12 + 12)) R)) *
    homogeneousMatrix (Matrix.of fun i j => X (Fin.natAdd 12 (finProdFinEquiv (i, j)))))

/-- The image `q := Ap + t` of a point `p ∈ R^3` under the transformation `(A | t)`:
`q_i = a_i1 p_1 + a_i2 p_2 + a_i3 p_3 + t_i`, as polynomials in the variables `X 0, …, X 11` of
`(A | t)` in row-major order and `X 12, X 13, X 14` of `p`. -/
noncomputable def homogeneousTransformationPointAction (R : Type*) [CommRing R] :
    Fin 3 → MvPolynomial (Fin (12 + 3)) R :=
  fun i => (∑ j : Fin 3, X (Fin.castAdd 3 (finProdFinEquiv (i, (j.castSucc : Fin 4)))) *
      X (Fin.natAdd 12 j)) + X (Fin.castAdd 3 (finProdFinEquiv (i, Fin.last 3)))

/-- The inverse `(A' | t')` of the transformation `(A | t)` over a field `F`, with
`A' := A⁻¹ = det(A)⁻¹ adj(A)` and `t' := -A⁻¹ t`: the entries of `(A' | t')` in row-major order as
rational functions of the entries of `(A | t)` in row-major order. -/
noncomputable def homogeneousTransformationInverse (F : Type*) [Field F] :
    Fin 12 → StraightLine.Division.RatFun 12 F :=
  let x := StraightLine.Division.vars 12 F
  let A : Matrix (Fin 3) (Fin 3) _ :=
    Matrix.of fun i j => x (finProdFinEquiv (i, (j.castSucc : Fin 4)))
  let t : Fin 3 → _ := fun i => x (finProdFinEquiv (i, Fin.last 3))
  let A' := A.det⁻¹ • A.adjugate
  vecOfMatrix (Matrix.of fun i (j : Fin 4) =>
    if h : (j : ℕ) < 3 then A' i ⟨j, h⟩ else -(A'.mulVec t) i)

end Catalogue
