import Catalogue.CyclicGroups
import Catalogue.WreathProductGroupAlgebras
import Mathlib.Data.ZMod.Basic

/-! O000728 (Complex reflection groups G(m, p, n)). For a divisor `p` of `m`, the group `G(m, p, n)`
is the subgroup of index `p` of the wreath product `C_m ≀ S_n` of the pairs `(a; σ)`, with
`a ∈ (ℤ/m)^n` the exponents of the nonzero entries `ζ^{a_i}` of a monomial matrix, on which
`a_1 + ⋯ + a_n` is divisible by `p`. In Lean the exponents are the elements of `CyclicGroups m`,
the residues modulo `m` written multiplicatively, and the condition is that the sum of their
representatives in `{0, …, m - 1}` vanishes in `ZMod p`. -/

namespace Catalogue

namespace ComplexReflectionGroups

/-- The action of `S_n` on `G^n` in the wreath product: `(σ · f)_i = f_{σ⁻¹(i)}`. -/
theorem arrow_apply {G : Type*} [Group G] {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → G) (i : Fin n) :
    (mulAutArrow σ f) i = f (σ⁻¹ i) := rfl

/-- The sum of the representatives in `{0, …, m - 1}` of the exponents `a_1, …, a_n`, in `ZMod p`. -/
def exponentSum (m p n : ℕ) [NeZero m] (w : WreathProduct (CyclicGroups m) n) : ZMod p :=
  ∑ i, ((Multiplicative.toAdd (w.left i) : Fin m) : ℕ)

theorem cast_mod {m p : ℕ} (h : p ∣ m) (x : ℕ) : ((x % m : ℕ) : ZMod p) = x := by
  conv_rhs => rw [← Nat.mod_add_div x m]
  push_cast
  rw [(ZMod.natCast_eq_zero_iff m p).mpr h, zero_mul, add_zero]

/-- The pairs `(a; σ)` of `C_m ≀ S_n` with `a_1 + ⋯ + a_n` divisible by `p`, for `p ∣ m`. -/
def subgroup (m p n : ℕ) [NeZero m] [hp : Fact (p ∣ m)] : Subgroup (WreathProduct (CyclicGroups m) n) where
  carrier := {w | exponentSum m p n w = 0}
  one_mem' := by simp [exponentSum]
  mul_mem' := fun {v w} hv hw => by
    simp only [Set.mem_ofPred_eq, exponentSum, SemidirectProduct.mul_left, Pi.mul_apply,
      arrow_apply, toAdd_mul, Fin.val_add, cast_mod hp.out, Nat.cast_add,
      Finset.sum_add_distrib] at hv hw ⊢
    rw [hv, zero_add, Equiv.sum_comp (v.right⁻¹) (fun i => (((Multiplicative.toAdd (w.left i)) : Fin m) : ℕ) : _ → ZMod p), hw]
  inv_mem' := fun {w} hw => by
    simp only [Set.mem_ofPred_eq, exponentSum, SemidirectProduct.inv_left, arrow_apply,
      Pi.inv_apply, toAdd_inv] at hw ⊢
    have hneg : ∀ a : Fin m, (((-a : Fin m) : ℕ) : ZMod p) = -((a : ℕ) : ZMod p) := fun a => by
      have h0 : (((a + -a : Fin m) : ℕ) : ZMod p) = 0 := by simp
      rw [Fin.val_add, cast_mod hp.out, Nat.cast_add] at h0
      linear_combination h0
    simp only [hneg, Finset.sum_neg_distrib]
    rw [Equiv.sum_comp (w.right⁻¹⁻¹) (fun i => (((Multiplicative.toAdd (w.left i)) : Fin m) : ℕ) : _ → ZMod p), hw,
      neg_zero]

/-- Membership in `G(m, p, n)` is decided by the exponent sum. -/
instance (m p n : ℕ) [NeZero m] [Fact (p ∣ m)] : DecidablePred (· ∈ subgroup m p n) := fun w =>
  inferInstanceAs (Decidable (exponentSum m p n w = 0))

end ComplexReflectionGroups

/-- The complex reflection group `G(m, p, n)`: the pairs `(a; σ)` of `C_m ≀ S_n` with
`a_1 + ⋯ + a_n ≡ 0 (mod p)`, for a divisor `p` of `m`. -/
abbrev ComplexReflectionGroups (m p n : ℕ) [NeZero m] [Fact (p ∣ m)] : Type :=
  ↥(ComplexReflectionGroups.subgroup m p n)

end Catalogue
