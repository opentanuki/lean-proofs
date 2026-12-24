import Catalogue.BrandtSemigroups
import OpenTanuki.Structures.MagmaAlgebra

/-! The Brandt semigroup algebras: O000645 (Brandt semigroup algebras).

For a finite group `G` with an enumeration `e : G ≃ Fin s`, which is part of the data, the
semigroup algebra `R[B(G, n)]` of the Brandt semigroup over a commutative ring `R` with identity is
the magma algebra of `B(G, n)`, with the product `[x][y] := [xy]`. Its basis is `[(i, g, j)]`,
ordered lexicographically by `i`, the index `e g` of `g`, and `j`, followed by `[0]`, so that
`[(i, g, j)]` has the index `(i s + e g) n + j` and `[0]` the index `n s n`. -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The semigroup algebra `R[B(G, n)]` of the Brandt semigroup over `R`. -/
abbrev BrandtSemigroupAlgebras (G : Type*) [Group G] [Fintype G] (n : ℕ) (R : Type*)
    [CommRing R] : Type _ :=
  MagmaAlgebra R (BrandtSemigroups G n)

namespace BrandtSemigroupAlgebras

variable {G : Type*} [Group G] {n s : ℕ}

/-- The listing of `B(G, n)`: `(i, g, j)` has the index `(i s + e g) n + j`, and the zero has the
last index `n s n`. -/
def equivFin (e : G ≃ Fin s) : BrandtSemigroups G n ≃ Fin (n * s * n + 1) :=
  BrandtSemigroups.equivOption.trans <|
    (Equiv.optionCongr <|
      ((Equiv.refl (Fin n)).prodCongr ((e.prodCongr (Equiv.refl (Fin n))).trans finProdFinEquiv)).trans
        (finProdFinEquiv.trans (finCongr (Nat.mul_assoc n s n).symm))).trans finSuccEquivLast.symm

/-- The zero has the last index `n s n`. -/
theorem equivFin_zero (e : G ≃ Fin s) :
    equivFin (n := n) e BrandtSemigroups.zero = Fin.last (n * s * n) := by
  simp [equivFin, BrandtSemigroups.equivOption]

/-- The triple `(i, g, j)` has the index `(i s + e g) n + j`. -/
theorem equivFin_elem (e : G ≃ Fin s) (i j : Fin n) (g : G) :
    (equivFin e (BrandtSemigroups.elem i g j) : ℕ) = ((i : ℕ) * s + e g) * n + j := by
  simp [equivFin, BrandtSemigroups.equivOption, finProdFinEquiv_apply_val]
  ring

end BrandtSemigroupAlgebras

/-- The basis of `R[B(G, n)]`: the elements `[(i, g, j)]`, ordered lexicographically by `i`, the
index `e g` of `g` in the enumeration `e`, and `j`, followed by `[0]`. -/
noncomputable def BrandtSemigroupAlgebras.basis (G : Type*) [Group G] [Fintype G] (n : ℕ)
    (R : Type*) [CommRing R] {s : ℕ} (e : G ≃ Fin s) :
    Basis (Fin (n * s * n + 1)) R (BrandtSemigroupAlgebras G n R) :=
  MagmaAlgebra.basis R (BrandtSemigroups G n) (BrandtSemigroupAlgebras.equivFin e)

end Catalogue
