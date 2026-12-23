import Catalogue.Support.Combinatorial

/-! The face semigroup algebras of central line arrangements and their maps: O000293 (Face semigroup
algebras of central line arrangements), M000543 (Multiplication of the face semigroup algebras of
line arrangements), M000885 (Line-arrangement face semigroup algebra squaring), and M000886
(Line-arrangement face semigroup algebra commutator).

The record lets the `c` lines be chosen; the arrangement here has the line `L_k` through the origin
at the angle `kπ/c` for `0 ≤ k < c`, with the positive side the one containing the direction at
angle `kπ/c + π/2`. A point at angle `θ` then has the sign of `sin(θ - kπ/c)` relative to `L_k`. The
faces are the origin, the rays `R_j` at the angles `jπ/c`, and the open sectors `S_j` between `R_j`
and `R_{j+1}`, for `0 ≤ j < 2c`; with `m := (j - k) mod 2c`, the ray `R_j` has the sign `0` relative
to `L_k` when `m` is `0` or `c`, `+` when `0 < m < c`, and `-` otherwise, and the sector `S_j` has
`+` when `m < c` and `-` otherwise. A face is stored as its sign vector, a list of integers
`-1, 0, 1`. As in the record, the basis is `e_O, e_{R_0}, …, e_{R_{2c-1}}, e_{S_0}, …,
e_{S_{2c-1}}`. The algebra is given by the structure constants `e_A e_B := e_{AB}` through
`listMonoidTensor`. That the product of two faces is a face is not proved here, so no ring or
algebra instance is given; the tests check selected products for `c = 2` and `c = 3`. The record
asks for `c ≥ 2`, which is the hypothesis `2 ≤ c`. -/

namespace Catalogue

open OpenTanuki Module

namespace FaceSemigroupAlgebrasLineArrangements

/-- The residue `m := (j - k) mod 2c` of the ray or sector `j` relative to the line `L_k`. -/
def angleDiff (c j k : ℕ) : ℕ :=
  (j + 2 * c - k) % (2 * c)

/-- The sign of the ray `R_j` relative to the line `L_k`, the sign of `sin((j - k)π/c)`. -/
def raySign (c j k : ℕ) : ℤ :=
  if angleDiff c j k = 0 ∨ angleDiff c j k = c then 0 else if angleDiff c j k < c then 1 else -1

/-- The sign of the sector `S_j` relative to the line `L_k`, the sign of
`sin((j - k + 1/2)π/c)`. -/
def sectorSign (c j k : ℕ) : ℤ :=
  if angleDiff c j k < c then 1 else -1

/-- The sign vectors of the faces: the origin, the rays `R_0, …, R_{2c-1}`, and the sectors
`S_0, …, S_{2c-1}`. -/
def faces (c : ℕ) : List (List ℤ) :=
  List.replicate c 0 ::
    (((List.range (2 * c)).map fun j => (List.range c).map (raySign c j)) ++
      (List.range (2 * c)).map fun j => (List.range c).map (sectorSign c j))

/-- The product of faces, `(AB)_i := A_i` if `A_i ≠ 0` and `B_i` if `A_i = 0`. -/
def mul (A B : List ℤ) : List ℤ :=
  List.zipWith (fun a b => if a = 0 then b else a) A B

/-- The structure constants `e_A e_B := e_{AB}` in the basis of faces. -/
def tensor (c : ℕ) (F : Type*) [Field F] :
    Tensor (faces c).length (faces c).length (faces c).length F :=
  listMonoidTensor (faces c) mul F

/-- There are `4c + 1` faces. -/
theorem length_faces (c : ℕ) : (faces c).length = 4 * c + 1 := by
  simp [faces]
  omega

end FaceSemigroupAlgebrasLineArrangements

/-- The face semigroup algebra `F[𝓕_c]` of the arrangement of `c ≥ 2` lines through the origin
of `ℝ^2` over a field `F`: the algebra with basis `e_A` for the faces `A` and product
`e_A e_B := e_{AB}`, where `AB` takes the signs of `A` and, where `A` has sign `0`, those of `B`. -/
abbrev FaceSemigroupAlgebrasLineArrangements (c : ℕ) (_hc : 2 ≤ c) (F : Type*) [Field F] :
    Type _ :=
  StructAlg F (FaceSemigroupAlgebrasLineArrangements.tensor c F)

/-- The basis `e_O, e_{R_0}, …, e_{R_{2c-1}}, e_{S_0}, …, e_{S_{2c-1}}` of `F[𝓕_c]`. -/
noncomputable def FaceSemigroupAlgebrasLineArrangements.basis (c : ℕ) (hc : 2 ≤ c) (F : Type*)
    [Field F] :
    Basis (Fin (FaceSemigroupAlgebrasLineArrangements.faces c).length) F
      (FaceSemigroupAlgebrasLineArrangements c hc F) :=
  StructAlg.basis

/-- Multiplication of the face semigroup algebra, the bilinear map `(x, y) ↦ xy` of `F[𝓕_c]`,
whose coordinates are `z_C := ∑_{AB = C} x_A y_B`. -/
noncomputable def lineArrangementFaceMultiplication (c : ℕ) (hc : 2 ≤ c) (F : Type*) [Field F] :
    FaceSemigroupAlgebrasLineArrangements c hc F →ₗ[F]
      FaceSemigroupAlgebrasLineArrangements c hc F →ₗ[F]
        FaceSemigroupAlgebrasLineArrangements c hc F :=
  LinearMap.mul F (FaceSemigroupAlgebrasLineArrangements c hc F)

/-- Squaring in `F[𝓕_c]`, `x ↦ x^2 := xx`: the coordinates of `x^2` in the basis of faces as
polynomials in the coordinates of `x`. -/
noncomputable def lineArrangementFaceSquaring (c : ℕ) (hc : 2 ≤ c) (F : Type*) [Field F] :
    Fin (FaceSemigroupAlgebrasLineArrangements.faces c).length →
      MvPolynomial (Fin (FaceSemigroupAlgebrasLineArrangements.faces c).length) F :=
  diagonalPolynomial (FaceSemigroupAlgebrasLineArrangements.basis c hc F)
    (FaceSemigroupAlgebrasLineArrangements.basis c hc F)
    (LinearMap.mul F (FaceSemigroupAlgebrasLineArrangements c hc F))

/-- The commutator of `F[𝓕_c]`, the bilinear map `(x, y) ↦ xy - yx`. -/
noncomputable def lineArrangementFaceCommutator (c : ℕ) (hc : 2 ≤ c) (F : Type*) [Field F] :
    FaceSemigroupAlgebrasLineArrangements c hc F →ₗ[F]
      FaceSemigroupAlgebrasLineArrangements c hc F →ₗ[F]
        FaceSemigroupAlgebrasLineArrangements c hc F :=
  LinearMap.mul F (FaceSemigroupAlgebrasLineArrangements c hc F) -
    (LinearMap.mul F (FaceSemigroupAlgebrasLineArrangements c hc F)).flip

end Catalogue
