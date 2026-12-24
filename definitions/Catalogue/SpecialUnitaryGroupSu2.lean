import OpenTanuki.AlgebraicGroups.Coverings

/-! The special unitary group SU(2) and its maps: O000861 (Special unitary group SU(2)), M002825
(SU(2) multiplication), M002826 (SU(2) inverse), and M002827 (SU(2) adjoint action).

The group `SU(2)` is the real algebraic group `MatrixAlgGroup.specialUnitary 2` of the real forms
of the complex `2 × 2` unitary matrices of determinant `1`. Each point is
`[[a + bi, -(c + di)], [c - di, a - bi]]` for the unit quaternion `q = a + bi + cj + dk`
(`specialUnitaryTwoEquiv`, through `quaternionSU2Matrix`), and a point is stored by `(a, b, c, d)`.
The maps are written over a commutative ring `R`; the record's base ring is `ℝ`, and the formulas,
with integer coefficients, are the same over every commutative ring. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial

universe v

/-- The special unitary group `SU(2)`, the real algebraic group whose points over a commutative
`ℝ`-algebra `S` are the real forms of the complex `2 × 2` matrices `Z` over `S` with
`Z̄ᵀ Z = 1` and `det Z = 1`. -/
noncomputable abbrev SpecialUnitaryGroupSu2 : MatrixAlgGroup.{0, v} ℝ (2 + 2) :=
  MatrixAlgGroup.specialUnitary.{v} 2

/-- The point `[[a + bi, -(c + di)], [c - di, a - bi]]` of `SpecialUnitaryGroupSu2`, in its real
form of size `4 × 4` (the framework's `quaternionSU2Matrix`), that the maps of this module store by
the coordinates `(a, b, c, d)` of the quaternion `a + bi + cj + dk`. -/
def SpecialUnitaryGroupSu2.point {S : Type*} [CommRing S] (q : Fin 4 → S) :
    Matrix (Fin (2 + 2)) (Fin (2 + 2)) S :=
  MatrixAlgGroup.quaternionSU2Matrix S ⟨q 0, q 1, q 2, q 3⟩

/-- The group law of `SU(2)` in the coordinates `(a, b, c, d)` of unit quaternions, the Hamilton
product of `a + bi + cj + dk` and `a' + b'i + c'j + d'k`, on the coordinates of the first factor
followed by those of the second. -/
noncomputable def su2Multiplication (R : Type*) [CommRing R] : Fin 4 → MvPolynomial (Fin (4 + 4)) R :=
  let a : MvPolynomial (Fin (4 + 4)) R := X 0
  let b : MvPolynomial (Fin (4 + 4)) R := X 1
  let c : MvPolynomial (Fin (4 + 4)) R := X 2
  let d : MvPolynomial (Fin (4 + 4)) R := X 3
  let a' : MvPolynomial (Fin (4 + 4)) R := X 4
  let b' : MvPolynomial (Fin (4 + 4)) R := X 5
  let c' : MvPolynomial (Fin (4 + 4)) R := X 6
  let d' : MvPolynomial (Fin (4 + 4)) R := X 7
  ![a * a' - b * b' - c * c' - d * d', a * b' + b * a' + c * d' - d * c',
    a * c' - b * d' + c * a' + d * b', a * d' + b * c' - c * b' + d * a']

/-- The inverse in `SU(2)` in the coordinates of unit quaternions, the conjugate
`(a, b, c, d) ↦ (a, -b, -c, -d)`, as a linear map. -/
def su2Inverse (R : Type*) [CommRing R] : (Fin 4 → R) →ₗ[R] (Fin 4 → R) :=
  Matrix.toLin' (Matrix.diagonal ![1, -1, -1, -1])

/-- The adjoint action of `SU(2)` on `su(2)`, `(q, x) ↦ M(q) x`, on the coordinates `(a, b, c, d)`
of the unit quaternion followed by the coordinates of `x` in the basis `u_a = -(i/2) σ_a`, with
`M(q) = [[a² - b² - c² + d², 2(ab + cd), 2(ac - bd)], [2(cd - ab), a² - b² + c² - d², -2(ad + bc)],
[-2(ac + bd), 2(ad - bc), a² + b² - c² - d²]]`. -/
noncomputable def su2AdjointAction (R : Type*) [CommRing R] : Fin 3 → MvPolynomial (Fin (4 + 3)) R :=
  let a : MvPolynomial (Fin (4 + 3)) R := X 0
  let b : MvPolynomial (Fin (4 + 3)) R := X 1
  let c : MvPolynomial (Fin (4 + 3)) R := X 2
  let d : MvPolynomial (Fin (4 + 3)) R := X 3
  let M : Matrix (Fin 3) (Fin 3) (MvPolynomial (Fin (4 + 3)) R) :=
    !![a ^ 2 - b ^ 2 - c ^ 2 + d ^ 2, 2 * (a * b + c * d), 2 * (a * c - b * d);
      2 * (c * d - a * b), a ^ 2 - b ^ 2 + c ^ 2 - d ^ 2, -(2 * (a * d + b * c));
      -(2 * (a * c + b * d)), 2 * (a * d - b * c), a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2]
  fun i => ∑ j, M i j * X (Fin.natAdd 4 j)

end Catalogue
