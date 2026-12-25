import OpenTanuki.Algebra.NaiveBounds
import Catalogue.DifferentiationNovikovAlgebras

/-! Over every field `F` of prime characteristic `p`, the product `f ∘ g := f g'` of the
differentiation Novikov algebra on `F[x]/(x^p)` has tensor rank at least `p`. Since `x' = 1`, the
element `x` is a right unit, `f ∘ x = f`, so every element is a product and the values of the
product span the whole algebra of dimension `p`. -/

namespace DifferentiationNovikovAlgebras.R009020

open OpenTanuki Catalogue Module

/-- Over every field `F` of prime characteristic `p`, the product of the
differentiation Novikov algebra on `F[x]/(x^p)` has tensor rank at least `p`, because `x` is a
right unit. -/
theorem main (p : ℕ) [Fact p.Prime] (F : Type*) [Field F] [CharP F p] :
    p ≤ bilinearRank (differentiationNovikovProduct p F) := by
  have hp : 1 < p := (Fact.out : p.Prime).one_lt
  have he : ∀ x : DifferentiationNovikovAlgebras p F,
      x * DifferentiationNovikovAlgebras.basis p F ⟨1, hp⟩ = x :=
    StructAlg.mul_basis_of_tensor fun i k => by
      unfold DifferentiationNovikovAlgebras.tensor
      by_cases hik : i = k
      · simp [hik]
      · simp only [hik, ↓reduceIte, ite_eq_right_iff]
        intro h
        exact absurd (Fin.ext (by omega)) hik
  have h := finrank_le_algebraRank_of_right_unit (F := F) _ he
  rw [finrank_eq_of_basis (DifferentiationNovikovAlgebras.basis p F)] at h
  exact h

end DifferentiationNovikovAlgebras.R009020
