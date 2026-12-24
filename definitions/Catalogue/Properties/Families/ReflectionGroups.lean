import Catalogue.CoxeterGroupsOfTypeD
import Catalogue.ComplexReflectionGroupAlgebras
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! The relationship `algebra-of` of the group algebras of the complex reflection groups of record
O000766 with the Coxeter groups of type `D` of record O000720: the group `W(D_n)` of the signed
permutations with an even number of sign changes is the complex reflection group `G(2, 2, n)`, since
both are the subgroup of `C_2 ≀ S_n` on which the product of the signs is `1`
(`evenSigns_eq_subgroup`). -/

namespace Catalogue.Properties.ReflectionGroups

open Catalogue

/-- The divisibility `2 ∣ 2`. -/
instance fact_two_dvd_two : Fact (2 ∣ 2) := ⟨dvd_refl 2⟩

/-- The signed permutations `(ε; σ)` with `ε_1 ⋯ ε_n = 1` are the pairs `(a; σ)` of `C_2 ≀ S_n` with
`a_1 + ⋯ + a_n ≡ 0 (mod 2)`: `W(D_n) = G(2, 2, n)` as subgroups of `C_2 ≀ S_n`. -/
theorem evenSigns_eq_subgroup (n : ℕ) :
    CoxeterGroupsOfTypeD.evenSigns n = ComplexReflectionGroups.subgroup 2 2 n := by
  ext w
  show (∏ i, w.left i = 1) ↔ ComplexReflectionGroups.exponentSum 2 2 n w = 0
  unfold ComplexReflectionGroups.exponentSum
  have key : ∀ x : Fin n → Multiplicative (Fin 2),
      Multiplicative.toAdd (∏ i, x i) =
        ((∑ i, ((Multiplicative.toAdd (x i) : Fin 2) : ℕ) : ℕ) : ZMod 2) := by
    intro x
    rw [toAdd_prod, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (ZMod.natCast_zmod_val (n := 2) (Multiplicative.toAdd (x i))).symm
  constructor
  · intro h
    have := key w.left
    rw [h, toAdd_one, Nat.cast_sum] at this
    exact this.symm
  · intro h
    apply Multiplicative.toAdd.injective
    rw [key w.left, toAdd_one, Nat.cast_sum]
    exact h

/-- The group `W(D_n)` is the complex reflection group `G(2, 2, n)`. -/
def typeDEquiv (n : ℕ) : CoxeterGroupsOfTypeD n ≃* ComplexReflectionGroups 2 2 n :=
  MulEquiv.subgroupCongr (evenSigns_eq_subgroup n)

/-- Let `R` be a commutative ring. Then the group algebra `R[G(2, 2, n)]` of record O000766 is the
group algebra of the Coxeter group `W(D_n)` of record O000720. -/
theorem complexReflectionGroupAlgebras_algebraOf_typeD (n : ℕ) (R : Type*) [CommRing R] :
    Nonempty (ComplexReflectionGroupAlgebras 2 2 n R ≃ₐ[R] MonoidAlgebra R (CoxeterGroupsOfTypeD n)) :=
  ⟨MonoidAlgebra.domCongr R R (typeDEquiv n).symm⟩

end Catalogue.Properties.ReflectionGroups
