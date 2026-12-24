import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Option

/-! The Brandt semigroups: O000644 (Brandt semigroups).

For a group `G` and `n ≥ 1`, the Brandt semigroup `B(G, n)` is the set of triples `(i, g, j)` with
`i, j ∈ {1, …, n}`, written `Fin n`, and `g ∈ G`, together with a zero `0`, with the product
`(i, g, j)(k, h, l) := (i, gh, l)` if `j = k` and `0` otherwise, and `0x = x0 = 0`. The record
takes `G` finite; the definition of the product does not need it. -/

namespace Catalogue

/-- The Brandt semigroup `B(G, n)`: the triples `(i, g, j)` and a zero. -/
inductive BrandtSemigroups (G : Type*) [Group G] (n : ℕ) where
  /-- The zero `0`. -/
  | zero : BrandtSemigroups G n
  /-- The triple `(i, g, j)`, which behaves as the matrix with the single entry `g` at `(i, j)`. -/
  | elem (i : Fin n) (g : G) (j : Fin n) : BrandtSemigroups G n

namespace BrandtSemigroups

variable {G : Type*} [Group G] {n : ℕ}

/-- The product `(i, g, j)(k, h, l) := (i, gh, l)` if `j = k` and `0` otherwise, with `0` a
zero. -/
instance : Mul (BrandtSemigroups G n) :=
  ⟨fun x y => match x, y with
    | elem i g j, elem k h l => if j = k then elem i (g * h) l else zero
    | _, _ => zero⟩

/-- The product of two triples. -/
theorem elem_mul_elem (i j k l : Fin n) (g h : G) :
    elem i g j * elem k h l = if j = k then elem i (g * h) l else zero := rfl

/-- The zero is a left zero. -/
theorem zero_mul' (x : BrandtSemigroups G n) : zero * x = zero := rfl

/-- The zero is a right zero. -/
theorem mul_zero' (x : BrandtSemigroups G n) : x * zero = zero := by cases x <;> rfl

/-- The elements of `B(G, n)` as `Option (Fin n × G × Fin n)`, with `none` the zero. -/
def equivOption : BrandtSemigroups G n ≃ Option (Fin n × G × Fin n) where
  toFun
    | zero => none
    | elem i g j => some (i, g, j)
  invFun
    | none => zero
    | some x => elem x.1 x.2.1 x.2.2
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with _ | ⟨_, _, _⟩ <;> rfl

instance [DecidableEq G] : DecidableEq (BrandtSemigroups G n) := equivOption.decidableEq

instance [Fintype G] : Fintype (BrandtSemigroups G n) := Fintype.ofEquiv _ equivOption.symm

end BrandtSemigroups

end Catalogue
