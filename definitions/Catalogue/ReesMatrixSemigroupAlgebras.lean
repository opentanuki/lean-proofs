import Catalogue.ReesMatrixSemigroups
import OpenTanuki.Structures.MagmaAlgebra

/-! The Rees matrix semigroup algebras: O000642 (Rees matrix semigroup algebras).

For a finite group `G` with an enumeration `e : G ≃ Fin s`, which is part of the data, and the Rees
matrix semigroup `𝓜 = 𝓜[G; I, Λ; P]` with `I = Fin m`, `Λ = Fin n`, and an `n × m` sandwich matrix
`P` over `G`, the semigroup algebra `R[𝓜]` over a commutative ring `R` with identity is the magma
algebra of `𝓜`, with the product `[(i, g, λ)][(j, h, μ)] := [(i, g p_{λ j} h, μ)]`. Its basis is
ordered lexicographically by `i`, the index `e g` of `g`, and `λ`, so that `[(i, g, λ)]` has the
index `(i s + e g) n + λ` among `0, …, msn - 1`. -/

namespace Catalogue

open OpenTanuki Structures Module

/-- The semigroup algebra `R[𝓜[G; I, Λ; P]]` of a Rees matrix semigroup over `R`. -/
abbrev ReesMatrixSemigroupAlgebras (G : Type*) [Group G] [Fintype G] (m n : ℕ)
    (P : Matrix (Fin n) (Fin m) G) (R : Type*) [CommRing R] : Type _ :=
  MagmaAlgebra R (ReesMatrixSemigroups G m n P)

namespace ReesMatrixSemigroupAlgebras

variable {G : Type*} [Group G] {m n s : ℕ} {P : Matrix (Fin n) (Fin m) G}

/-- The listing of `𝓜[G; I, Λ; P]` lexicographically by `i`, the index `e g` of `g`, and `λ`:
`(i, g, λ)` has the index `(i s + e g) n + λ`. -/
def equivFin (e : G ≃ Fin s) : ReesMatrixSemigroups G m n P ≃ Fin (m * s * n) :=
  ReesMatrixSemigroups.equivProd.trans <|
    ((Equiv.refl (Fin m)).prodCongr ((e.prodCongr (Equiv.refl (Fin n))).trans finProdFinEquiv)).trans
      (finProdFinEquiv.trans (finCongr (Nat.mul_assoc m s n).symm))

/-- The index of `(i, g, λ)` is `(i s + e g) n + λ`. -/
theorem equivFin_apply (e : G ≃ Fin s) (x : ReesMatrixSemigroups G m n P) :
    (equivFin e x : ℕ) = ((x.i : ℕ) * s + e x.g) * n + x.l := by
  simp only [equivFin, Equiv.trans_apply, ReesMatrixSemigroups.equivProd, Equiv.coe_fn_mk,
    Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq, finProdFinEquiv_apply_val,
    finCongr_apply, Fin.val_cast]
  ring

end ReesMatrixSemigroupAlgebras

/-- The basis `[(i, g, λ)]` of `R[𝓜[G; I, Λ; P]]`, ordered lexicographically by `i`, the index
`e g` of `g` in the enumeration `e`, and `λ`. -/
noncomputable def ReesMatrixSemigroupAlgebras.basis (G : Type*) [Group G] [Fintype G] (m n : ℕ)
    (P : Matrix (Fin n) (Fin m) G) (R : Type*) [CommRing R] {s : ℕ} (e : G ≃ Fin s) :
    Basis (Fin (m * s * n)) R (ReesMatrixSemigroupAlgebras G m n P R) :=
  MagmaAlgebra.basis R (ReesMatrixSemigroups G m n P) (ReesMatrixSemigroupAlgebras.equivFin e)

end Catalogue
