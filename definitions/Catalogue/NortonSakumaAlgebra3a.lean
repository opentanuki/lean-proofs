import Catalogue.Support.JordanNonassociative

/-! The Norton-Sakuma algebra 3A and its maps: O000222 (Norton-Sakuma algebra 3A), M000472
(Multiplication of the Norton-Sakuma algebra 3A), M000706 (Norton-Sakuma algebra 3A squaring), and
M000707 (Norton-Sakuma algebra 3A associator).

The algebra `3A` is given by its structure constants in the basis `a_{-1}, a_0, a_1, u_ρ`, with
the indices `0, 1, 2, 3`, so that `a_i` has the index `i + 1`. The records take a field `F` of
characteristic zero, here `[CharZero F]`, and the constants are quotients in `F`. The squaring map takes as
variables the coordinates of its input in this basis. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

/-- The structure constants of `3A` in the basis `a_{-1}, a_0, a_1, u_ρ` (indices `0` to `3`):
`a_i a_i := a_i`, `u_ρ u_ρ := u_ρ`, and for `{i, j, k} = {-1, 0, 1}`,
`a_i a_j := (2a_i + 2a_j + a_k) / 2^5 - (3^3 · 5 / 2^11) u_ρ` and
`a_i u_ρ = u_ρ a_i := (2a_i - a_j - a_k) / 3^2 + (5 / 2^5) u_ρ`. -/
def NortonSakumaAlgebra3a.tensor (F : Type*) [Field F] [CharZero F] : Tensor 4 4 4 F :=
  fun a b c =>
    if a = 3 ∧ b = 3 then (if c = 3 then 1 else 0)
    else if a = 3 ∨ b = 3 then
      -- the product of the axis `a_i` with `u_ρ`, where `i` is the index of the other factor
      let i := if a = 3 then b else a
      if c = 3 then 5 / 2 ^ 5 else if c = i then 2 / 3 ^ 2 else -1 / 3 ^ 2
    else if a = b then (if c = a then 1 else 0)
    else if c = 3 then -(3 ^ 3 * 5) / 2 ^ 11 else if c = a ∨ c = b then 2 / 2 ^ 5 else 1 / 2 ^ 5

/-- The Norton-Sakuma algebra `3A` over a field `F`: the four-dimensional commutative algebra with
basis `a_{-1}, a_0, a_1, u_ρ` and the products of McInroy's Table 3. -/
abbrev NortonSakumaAlgebra3a (F : Type*) [Field F] [CharZero F] : Type _ :=
  StructAlg F (NortonSakumaAlgebra3a.tensor F)

/-- The basis `a_{-1}, a_0, a_1, u_ρ` of `3A`. -/
noncomputable def NortonSakumaAlgebra3a.basis (F : Type*) [Field F] [CharZero F] :
    Basis (Fin 4) F (NortonSakumaAlgebra3a F) :=
  StructAlg.basis

/-- The multiplication of `3A`, the bilinear map `(x, y) ↦ xy`. -/
noncomputable def nortonSakuma3aMultiplication (F : Type*) [Field F] [CharZero F] :
    NortonSakumaAlgebra3a F →ₗ[F] NortonSakumaAlgebra3a F →ₗ[F] NortonSakumaAlgebra3a F :=
  LinearMap.mul F (NortonSakumaAlgebra3a F)

/-- Squaring in `3A`, `x ↦ x^2 := xx`: the coordinates of `x^2` as polynomials in the coordinates
of `x`. -/
noncomputable def nortonSakuma3aSquaring (F : Type*) [Field F] [CharZero F] : Fin 4 → MvPolynomial (Fin 4) F :=
  diagonalPolynomial (NortonSakumaAlgebra3a.basis F) (NortonSakumaAlgebra3a.basis F)
    (LinearMap.mul F (NortonSakumaAlgebra3a F))

/-- The associator `(x, y, z) := (xy)z - x(yz)` of `3A`, a trilinear map. -/
noncomputable def nortonSakuma3aAssociator (F : Type*) [Field F] [CharZero F] :
    NortonSakumaAlgebra3a F →ₗ[F] NortonSakumaAlgebra3a F →ₗ[F] NortonSakumaAlgebra3a F →ₗ[F]
      NortonSakumaAlgebra3a F :=
  associatorMap F (NortonSakumaAlgebra3a F)

end Catalogue
