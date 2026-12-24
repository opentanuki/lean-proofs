import Mathlib.Data.Fintype.Prod

/-! The rectangular bands: O000643 (Rectangular bands).

For `I = {1, …, m}` and `Λ = {1, …, n}`, written `Fin m` and `Fin n`, the rectangular band
`I × Λ` is the set of pairs `(i, λ)` with the product `(i, λ)(j, μ) := (i, μ)`. -/

namespace Catalogue

/-- The rectangular band `I × Λ` with `I = Fin m` and `Λ = Fin n`: the pairs `(i, λ)`. -/
@[ext] structure RectangularBands (m n : ℕ) where
  /-- The first entry `i ∈ I`. -/
  i : Fin m
  /-- The second entry `λ ∈ Λ`. -/
  l : Fin n
  deriving DecidableEq

namespace RectangularBands

variable {m n : ℕ}

/-- The product `(i, λ)(j, μ) := (i, μ)`. -/
instance : Mul (RectangularBands m n) := ⟨fun x y => ⟨x.i, y.l⟩⟩

/-- The product of two pairs, by components. -/
theorem mul_def (x y : RectangularBands m n) : x * y = ⟨x.i, y.l⟩ := rfl

/-- The pairs `(i, λ)` as elements of `Fin m × Fin n`. -/
def equivProd : RectangularBands m n ≃ Fin m × Fin n where
  toFun x := (x.i, x.l)
  invFun x := ⟨x.1, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : Fintype (RectangularBands m n) := Fintype.ofEquiv _ equivProd.symm

end RectangularBands

end Catalogue
