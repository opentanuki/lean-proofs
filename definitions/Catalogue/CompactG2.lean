import OpenTanuki.AlgebraicGroups.G2

/-! The compact form of G2 and its group law: O000876 (Compact form of G2) and M002860 (Compact G2
multiplication).

The compact form of `G₂` over a commutative ring `R` is the automorphism group of the octonions,
the invertible `8 × 8` matrices `g` with `g(e_i e_j) = (g e_i)(g e_j)` in the basis `e_0, …, e_7`
(the framework's `G2 R`). Its inverse and conjugation over a field of characteristic other than `2`
are those of the isometry group of the identity form. -/

namespace Catalogue

open OpenTanuki OpenTanuki.AlgebraicGroups MvPolynomial GroupTheory.Coordinates

universe u v

/-- The compact form of `G₂` over a commutative ring `R`, whose points over a commutative
`R`-algebra `S` are the automorphisms of the octonions over `S` as `8 × 8` matrices. -/
noncomputable abbrev CompactG2 (R : Type u) [CommRing R] : MatrixAlgGroup.{u, v} R 8 :=
  G2.{u, v} R

/-- The group law of the compact form of `G₂`, the matrix product `(g, h) ↦ gh` on the sixty-four
entries of `g` and then of `h`, each in row-major order. -/
noncomputable def compactG2Multiplication (R : Type*) [CommRing R] :
    Fin (8 * 8) → MvPolynomial (Fin (8 * 8 + 8 * 8)) R :=
  glMulPoly 8 R

end Catalogue
