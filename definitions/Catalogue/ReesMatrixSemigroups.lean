import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Data.Fintype.Prod

/-! The Rees matrix semigroups: O000641 (Rees matrix semigroups).

For a group `G`, the index sets `I = {1, …, m}` and `Λ = {1, …, n}`, written `Fin m` and `Fin n`,
and an `n × m` sandwich matrix `P = (p_{λ i})` over `G`, the Rees matrix semigroup
`𝓜[G; I, Λ; P]` is the set of triples `(i, g, λ)` with the product
`(i, g, λ)(j, h, μ) := (i, g p_{λ j} h, μ)`. The record takes `G` finite; the definition of the
product does not need it. -/

namespace Catalogue

/-- The Rees matrix semigroup `𝓜[G; I, Λ; P]` over a group `G` with `I = Fin m`, `Λ = Fin n`,
and an `n × m` sandwich matrix `P` over `G`: the triples `(i, g, λ)`. -/
@[ext] structure ReesMatrixSemigroups (G : Type*) [Group G] (m n : ℕ)
    (P : Matrix (Fin n) (Fin m) G) where
  /-- The row index `i ∈ I`. -/
  i : Fin m
  /-- The group entry `g ∈ G`. -/
  g : G
  /-- The column index `λ ∈ Λ`. -/
  l : Fin n

namespace ReesMatrixSemigroups

variable {G : Type*} [Group G] {m n : ℕ} {P : Matrix (Fin n) (Fin m) G}

/-- The product `(i, g, λ)(j, h, μ) := (i, g p_{λ j} h, μ)`. -/
instance : Mul (ReesMatrixSemigroups G m n P) := ⟨fun x y => ⟨x.i, x.g * P x.l y.i * y.g, y.l⟩⟩

/-- The product of two triples, by components. -/
theorem mul_def (x y : ReesMatrixSemigroups G m n P) :
    x * y = ⟨x.i, x.g * P x.l y.i * y.g, y.l⟩ := rfl

/-- The triples `(i, g, λ)` as elements of `Fin m × G × Fin n`. -/
def equivProd : ReesMatrixSemigroups G m n P ≃ Fin m × G × Fin n where
  toFun x := (x.i, x.g, x.l)
  invFun x := ⟨x.1, x.2.1, x.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance [DecidableEq G] : DecidableEq (ReesMatrixSemigroups G m n P) :=
  equivProd.decidableEq

instance [Fintype G] : Fintype (ReesMatrixSemigroups G m n P) :=
  Fintype.ofEquiv _ equivProd.symm

end ReesMatrixSemigroups

end Catalogue
