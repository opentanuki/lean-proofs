import Catalogue.CayleyDicksonLoops

/-! Checks of the definition of the Cayley-Dickson loops against the record O000007. The
expected multiplication table of `Q_3` comes from the products of the signed basis elements of
the Cayley-Dickson algebra `A_3` over the integers, computed outside Lean from the doubling rule,
with the elements numbered `e_0, …, e_7, -e_0, …, -e_7`. The other checks are the properties of
the record. -/

namespace Catalogue.Tests.CayleyDicksonLoops

open Catalogue CayleyDicksonLoops

/-! The multiplication table of `Q_3`. -/

example : ∀ a b : Fin (2 ^ (3 + 1)), ((ofIndex a * ofIndex b : CayleyDicksonLoops 3).toIndex : ℕ) =
    (![![0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15], ![1, 8, 3, 10, 5, 12, 15, 6, 9, 0, 11, 2, 13, 4, 7, 14], ![2, 11, 8, 1, 6, 7, 12, 13, 10, 3, 0, 9, 14, 15, 4, 5], ![3, 2, 9, 8, 7, 14, 5, 12, 11, 10, 1, 0, 15, 6, 13, 4], ![4, 13, 14, 15, 8, 1, 2, 3, 12, 5, 6, 7, 0, 9, 10, 11], ![5, 4, 15, 6, 9, 8, 11, 2, 13, 12, 7, 14, 1, 0, 3, 10], ![6, 7, 4, 13, 10, 3, 8, 9, 14, 15, 12, 5, 2, 11, 0, 1], ![7, 14, 5, 4, 11, 10, 1, 8, 15, 6, 13, 12, 3, 2, 9, 0], ![8, 9, 10, 11, 12, 13, 14, 15, 0, 1, 2, 3, 4, 5, 6, 7], ![9, 0, 11, 2, 13, 4, 7, 14, 1, 8, 3, 10, 5, 12, 15, 6], ![10, 3, 0, 9, 14, 15, 4, 5, 2, 11, 8, 1, 6, 7, 12, 13], ![11, 10, 1, 0, 15, 6, 13, 4, 3, 2, 9, 8, 7, 14, 5, 12], ![12, 5, 6, 7, 0, 9, 10, 11, 4, 13, 14, 15, 8, 1, 2, 3], ![13, 12, 7, 14, 1, 0, 3, 10, 5, 4, 15, 6, 9, 8, 11, 2], ![14, 15, 12, 5, 2, 11, 0, 1, 6, 7, 4, 13, 10, 3, 8, 9], ![15, 6, 13, 12, 3, 2, 9, 0, 7, 14, 5, 4, 11, 10, 1, 8]] :
      Fin 16 → Fin 16 → ℕ) a b := by
  decide

/-! The element `e_0` is the identity, and `z := -e_0` is central of order two. -/

example : ∀ q : CayleyDicksonLoops 3, 1 * q = q ∧ q * 1 = q := by
  decide

example : ∀ q : CayleyDicksonLoops 3, (⟨-1, 0⟩ : CayleyDicksonLoops 3) * q = q * ⟨-1, 0⟩ := by
  decide

example : (⟨-1, 0⟩ * ⟨-1, 0⟩ : CayleyDicksonLoops 3) = 1 := by
  decide

/-! `Q_1` is commutative, `Q_2` is associative but not commutative, and `Q_3` is not
associative. -/

example : ∀ p q : CayleyDicksonLoops 1, p * q = q * p := by
  decide

example : ∀ p q r : CayleyDicksonLoops 2, p * q * r = p * (q * r) := by
  decide

example : (⟨1, 1⟩ * ⟨1, 2⟩ : CayleyDicksonLoops 2) = ⟨1, 3⟩ ∧
    (⟨1, 2⟩ * ⟨1, 1⟩ : CayleyDicksonLoops 2) = ⟨-1, 3⟩ := by
  decide

example : (⟨1, 1⟩ * ⟨1, 2⟩ * ⟨1, 4⟩ : CayleyDicksonLoops 3) = ⟨1, 7⟩ ∧
    (⟨1, 1⟩ * (⟨1, 2⟩ * ⟨1, 4⟩) : CayleyDicksonLoops 3) = ⟨-1, 7⟩ := by
  decide

/-! The product is that of the Cayley-Dickson algebra, and translations are bijections. -/

example (n : ℕ) (p q : CayleyDicksonLoops n) :
    toCayleyDickson (p * q) = toCayleyDickson p * toCayleyDickson q :=
  toCayleyDickson_mul p q

example (n : ℕ) (p : CayleyDicksonLoops n) :
    Function.Bijective (p * ·) ∧ Function.Bijective (· * p) :=
  ⟨bijective_mul_left p, bijective_mul_right p⟩

end Catalogue.Tests.CayleyDicksonLoops
