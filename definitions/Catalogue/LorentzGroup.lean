import OpenTanuki.AlgebraicGroups.Lorentz

/-! The Lorentz group and its maps: O000858 (Lorentz group), M002819 (Lorentz group
multiplication), and M002820 (Lorentz group adjoint action).

The Lorentz group `O(1, 3)` over a commutative ring `R` is the isometry group of the Minkowski form
`η = diag(-1, 1, 1, 1)`, with the time coordinate first (the framework's `lorentzForm R`). Its
adjoint action on the Lorentz algebra `so(1,3)_R`, written in the basis of rotations
`J_1, J_2, J_3` and boosts `K_1, K_2, K_3` (the framework's `lorentzMatrix`), is
`X ↦ Λ X Λ⁻¹ = Λ X η Λᵀ η`, whose coordinates are read off the entries `(3, 2)`, `(1, 3)`,
`(2, 1)`, `(0, 1)`, `(0, 2)`, and `(0, 3)` of the conjugate. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial GroupTheory.Coordinates

universe u v

/-- The Lorentz group `O(1, 3)` over a commutative ring `R`, whose points over a commutative
`R`-algebra `S` are the `4 × 4` matrices `Λ` over `S` with `Λᵀ η Λ = η` for
`η = diag(-1, 1, 1, 1)`. -/
noncomputable abbrev LorentzGroup (R : Type u) [CommRing R] : MatrixAlgGroup.{u, v} R 4 :=
  MatrixAlgGroup.formIsometry.{u, v} (MatrixAlgGroup.lorentzForm R)

/-- The composition of Lorentz transformations, the matrix product `(Λ, Λ') ↦ ΛΛ'` on the sixteen
entries of `Λ` and then of `Λ'`, each in row-major order. -/
noncomputable def lorentzGroupMultiplication (R : Type*) [CommRing R] :
    Fin (4 * 4) → MvPolynomial (Fin (4 * 4 + 4 * 4)) R :=
  glMulPoly 4 R

/-- The conjugate `Λ X η Λᵀ η` of the matrix `X = ∑_k x_k M_k` of an element of `so(1,3)_R`, with
`M_k` the basis `J_1, J_2, J_3, K_1, K_2, K_3`, as a matrix of polynomials in the sixteen entries of
`Λ` in row-major order followed by the six coordinates `x_k`. -/
noncomputable def lorentzGroupAdjointAction.conjugate (R : Type*) [CommRing R] :
    Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin (4 * 4 + 6)) R) :=
  let L := matrixVariables R (n := 4) (Fin.castAdd 6)
  let Xm : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin (4 * 4 + 6)) R) :=
    ∑ k, (X (Fin.natAdd (4 * 4) k) : MvPolynomial (Fin (4 * 4 + 6)) R) •
      (MatrixAlgGroup.lorentzMatrix k).map (Int.castRingHom (MvPolynomial (Fin (4 * 4 + 6)) R))
  let η := (MatrixAlgGroup.lorentzForm R).map C
  L * Xm * η * L.transpose * η

/-- The entries `(3, 2)`, `(1, 3)`, `(2, 1)`, `(0, 1)`, `(0, 2)`, and `(0, 3)` that hold the
coordinates of `J_1, J_2, J_3, K_1, K_2, K_3` in an element of `so(1,3)_R`. -/
def lorentzGroupAdjointAction.position : Fin 6 → Fin 4 × Fin 4 :=
  ![(3, 2), (1, 3), (2, 1), (0, 1), (0, 2), (0, 3)]

/-- The adjoint action of `O(1, 3)` on `so(1,3)_R`, `(Λ, X) ↦ Λ X η Λᵀ η`, on the sixteen entries of
`Λ` in row-major order followed by the coordinates of `X` in the basis `J_1, J_2, J_3, K_1, K_2,
K_3`, with the coordinates of the conjugate `Y` read off as `Y_32, Y_13, Y_21, Y_01, Y_02, Y_03`. -/
noncomputable def lorentzGroupAdjointAction (R : Type*) [CommRing R] :
    Fin 6 → MvPolynomial (Fin (4 * 4 + 6)) R :=
  fun k => lorentzGroupAdjointAction.conjugate R (lorentzGroupAdjointAction.position k).1
    (lorentzGroupAdjointAction.position k).2

end Catalogue
