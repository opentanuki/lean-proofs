import Catalogue.HyperoctahedralGroups

/-! O000720 (Coxeter groups of type D). The group `W(D_n)` is the subgroup of index two of the
hyperoctahedral group `W(B_n) = C_2 ≀ S_n` of the signed permutations `(ε; σ)` with
`ε_1 ⋯ ε_n = 1`. In Lean it is the subgroup of `HyperoctahedralGroups n` on which the product of the
signs, in the multiplicatively written cyclic group `C_2`, is the identity. -/

namespace Catalogue

namespace CoxeterGroupsOfTypeD

/-- The action of `S_n` on `G^n` in the wreath product: `(σ · f)_i = f_{σ⁻¹(i)}`. -/
theorem arrow_apply {G : Type*} [Group G] {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → G) (i : Fin n) :
    (mulAutArrow σ f) i = f (σ⁻¹ i) := rfl

end CoxeterGroupsOfTypeD

/-- The signed permutations `(ε; σ)` of `n` letters with `ε_1 ⋯ ε_n = 1`, the subgroup `W(D_n)` of
`W(B_n)`. -/
def CoxeterGroupsOfTypeD.evenSigns (n : ℕ) : Subgroup (HyperoctahedralGroups n) where
  carrier := {w | ∏ i, w.left i = 1}
  one_mem' := by simp
  mul_mem' := fun {v w} hv hw => by
    simp only [Set.mem_ofPred_eq, SemidirectProduct.mul_left, Pi.mul_apply, CoxeterGroupsOfTypeD.arrow_apply,
      Finset.prod_mul_distrib] at hv hw ⊢
    rw [hv, one_mul, Equiv.prod_comp (v.right⁻¹) (fun i => w.left i), hw]
  inv_mem' := fun {w} hw => by
    simp only [Set.mem_ofPred_eq, SemidirectProduct.inv_left, CoxeterGroupsOfTypeD.arrow_apply, Pi.inv_apply] at hw ⊢
    rw [Equiv.prod_comp (w.right⁻¹⁻¹) (fun i => (w.left i)⁻¹), Finset.prod_inv_distrib, hw, inv_one]

/-- Membership in `W(D_n)` is decided by the product of the signs. -/
instance (n : ℕ) : DecidablePred (· ∈ CoxeterGroupsOfTypeD.evenSigns n) := fun w =>
  inferInstanceAs (Decidable (∏ i, w.left i = 1))

/-- The Coxeter group `W(D_n)` of the signed permutations of `n` letters with an even number of sign
changes. -/
abbrev CoxeterGroupsOfTypeD (n : ℕ) : Type := ↥(CoxeterGroupsOfTypeD.evenSigns n)

end Catalogue
