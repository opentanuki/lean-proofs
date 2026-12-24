import OpenTanuki.AlgebraicGroups.G2

/-! The split form of G2 and its group law: O000877 (Split form of G2) and M002861 (Split G2
multiplication).

The split form of `G₂` over a commutative ring `R` is the automorphism group of the split octonions,
the invertible `8 × 8` matrices preserving Zorn's product in the basis
`e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2` (the framework's `splitG2 R`). Its inverse and conjugation
over a field are those of the isometry group of the polar form of the split octonion norm. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial GroupTheory.Coordinates

universe u v

/-- The split form of `G₂` over a commutative ring `R`, whose points over a commutative `R`-algebra
`S` are the automorphisms of the split octonions over `S` as `8 × 8` matrices. -/
noncomputable abbrev SplitG2 (R : Type u) [CommRing R] : MatrixAlgGroup.{u, v} R 8 :=
  splitG2.{u, v} R

/-- The group law of the split form of `G₂`, the matrix product `(g, h) ↦ gh` on the sixty-four
entries of `g` and then of `h`, each in row-major order. -/
noncomputable def splitG2Multiplication (R : Type*) [CommRing R] :
    Fin (8 * 8) → MvPolynomial (Fin (8 * 8 + 8 * 8)) R :=
  glMulPoly 8 R

end Catalogue
