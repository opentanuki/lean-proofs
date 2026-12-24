import Catalogue.MetacyclicGroupAlgebras
import Catalogue.DicyclicGroups
import Catalogue.GeneralizedQuaternionGroups
import Catalogue.SemidihedralGroups
import Catalogue.ModularPGroups
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Tactic.LinearCombination

/-! The relationships `algebra-of` of the metacyclic group algebras of record O000762 with the
specializations of the metacyclic groups: the dicyclic groups `Dic_N` (record O000707), which are
the metacyclic groups with `m = 2N`, `n = 2`, `r = 2N - 1`, and `t = N`, through the isomorphism
`a i ↦ a^i`, `xa i ↦ a^{-i} b` (`dicyclicEquiv`); the generalized quaternion groups `Q_{2^n}`
(record O000708), which are `Dic_{2^{n-2}}`; the semidihedral groups `SD_{2^n}` (record O000709);
and the modular `p`-groups `M_{p^n}` (record O000710), whose Lean definitions are metacyclic
groups. -/

namespace Catalogue.Properties.MetacyclicGroups

open Catalogue QuaternionGroup

variable (N : ℕ) [NeZero N]

/-- The modulus `2N` is not zero. -/
theorem neZero_two_mul : NeZero (2 * N) := ⟨by have := NeZero.ne N; omega⟩

attribute [local instance] neZero_two_mul

/-- In `ℤ/2N`, the residue of `2N - 1` is `-1`. -/
theorem r_eq_neg_one : ((2 * N - 1 : ℕ) : ZMod (2 * N)) = -1 := by
  have h : ((2 * N - 1 : ℕ) : ZMod (2 * N)) + ((1 : ℕ) : ZMod (2 * N)) = 0 := by
    rw [← Nat.cast_add, Nat.sub_add_cancel (by have := NeZero.ne N; omega), ZMod.natCast_self]
  rw [Nat.cast_one] at h
  linear_combination h

/-- The congruence `(2N - 1)^2 ≡ 1 (mod 2N)`. -/
instance fact_r : Fact (((2 * N - 1 : ℕ) : ZMod (2 * N)) ^ 2 = 1) := ⟨by rw [r_eq_neg_one]; ring⟩

/-- The congruence `N(2N - 1) ≡ N (mod 2N)`. -/
instance fact_t : Fact ((N : ZMod (2 * N)) * (2 * N - 1 : ℕ) = N) :=
  ⟨by
    rw [r_eq_neg_one]
    have : (2 * N : ZMod (2 * N)) = 0 := by exact_mod_cast ZMod.natCast_self (2 * N)
    linear_combination -this⟩

/-- The map from `Dic_N` to the metacyclic group with `m = 2N`, `n = 2`, `r = 2N - 1`, and `t = N`. -/
def dicyclicMap : DicyclicGroups N → MetacyclicGroups (2 * N) 2 (2 * N - 1) N
  | a i => ⟨i, 0⟩
  | xa i => ⟨-i, 1⟩

/-- The inverse map. -/
def dicyclicInv (x : MetacyclicGroups (2 * N) 2 (2 * N - 1) N) : DicyclicGroups N :=
  if x.j = 0 then a x.i else xa (-x.i)

/-- The dicyclic group `Dic_N` is the metacyclic group with `m = 2N`, `n = 2`, `r = 2N - 1`, and
`t = N`, through `a i ↦ a^i` and `xa i ↦ a^{-i} b`. -/
def dicyclicEquiv : DicyclicGroups N ≃* MetacyclicGroups (2 * N) 2 (2 * N - 1) N :=
  MulEquiv.mk' ⟨dicyclicMap N, dicyclicInv N,
    fun x => by rcases x with i | i <;> simp [dicyclicMap, dicyclicInv],
    fun x => by
      have h01 : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
      rcases h01 x.j with h | h <;> simp [dicyclicMap, dicyclicInv, h] <;> ext <;> simp [h]⟩
    (by
      have hr := r_eq_neg_one N
      have h2N : (2 * N : ZMod (2 * N)) = 0 := by exact_mod_cast ZMod.natCast_self (2 * N)
      rintro (i | i) (j | j) <;>
        simp only [a_mul_a, a_mul_xa, xa_mul_a, xa_mul_xa, Equiv.coe_fn_mk, dicyclicMap] <;>
        ext <;> simp [MetacyclicGroups.mul_i, MetacyclicGroups.mul_j, MetacyclicGroups.carry, hr] <;>
        ring)

/-- Let `N ≥ 1` and let `R` be a commutative ring. Then the metacyclic group algebra of record
O000762 with `m = 2N`, `n = 2`, `r = 2N - 1`, and `t = N` is the group algebra of the dicyclic group
`Dic_N` of record O000707. -/
theorem metacyclicGroupAlgebras_algebraOf_dicyclic (R : Type*) [CommRing R] :
    Nonempty (MetacyclicGroupAlgebras (2 * N) 2 (2 * N - 1) N R ≃ₐ[R]
      MonoidAlgebra R (DicyclicGroups N)) :=
  ⟨MonoidAlgebra.domCongr R R (dicyclicEquiv N).symm⟩

/-- Let `n ≥ 2`, let `N ≔ 2^{n-2}`, and let `R` be a commutative ring. Then the metacyclic group algebra
of record O000762 with `m = 2N = 2^{n-1}`, `n = 2`, `r = 2N - 1`, and `t = N` is the group algebra of
the generalized quaternion group `Q_{2^n}` of record O000708. -/
theorem metacyclicGroupAlgebras_algebraOf_generalizedQuaternion (n : ℕ) (R : Type*) [CommRing R] :
    Nonempty (MetacyclicGroupAlgebras (2 * 2 ^ (n - 2)) 2 (2 * 2 ^ (n - 2) - 1) (2 ^ (n - 2)) R ≃ₐ[R]
      MonoidAlgebra R (GeneralizedQuaternionGroups n)) :=
  metacyclicGroupAlgebras_algebraOf_dicyclic (2 ^ (n - 2)) R

/-- The modulus `2^{n-1}` is not zero. -/
theorem neZero_two_pow (n : ℕ) : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero _ two_ne_zero⟩

attribute [local instance] neZero_two_pow

/-- Let `n ≥ 4` and let `R` be a commutative ring. Then the metacyclic group algebra of record O000762
with `m = 2^{n-1}`, `n = 2`, `r = 2^{n-2} - 1`, and `t = 0` is the group algebra of the semidihedral
group `SD_{2^n}` of record O000709. -/
theorem metacyclicGroupAlgebras_algebraOf_semidihedral (n : ℕ) [Fact (4 ≤ n)] (R : Type*) [CommRing R] :
    Nonempty (MetacyclicGroupAlgebras (2 ^ (n - 1)) 2 (2 ^ (n - 2) - 1) 0 R ≃ₐ[R]
      MonoidAlgebra R (SemidihedralGroups n)) := ⟨AlgEquiv.refl⟩

/-- Let `p` be a prime, `n ≥ 3`, and `R` a commutative ring. Then the metacyclic group algebra of
record O000762 with `m = p^{n-1}`, `n = p`, `r = 1 + p^{n-2}`, and `t = 0` is the group algebra of the
modular `p`-group `M_{p^n}` of record O000710. -/
theorem metacyclicGroupAlgebras_algebraOf_modular (p n : ℕ) [hp : Fact p.Prime] [Fact (3 ≤ n)]
    (R : Type*) [CommRing R] :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    letI : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
    Nonempty (MetacyclicGroupAlgebras (p ^ (n - 1)) p (1 + p ^ (n - 2)) 0 R ≃ₐ[R]
      MonoidAlgebra R (ModularPGroups p n)) := ⟨AlgEquiv.refl⟩

end Catalogue.Properties.MetacyclicGroups
