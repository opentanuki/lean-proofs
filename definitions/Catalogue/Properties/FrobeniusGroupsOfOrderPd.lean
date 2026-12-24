import Catalogue.FrobeniusGroupsOfOrderPd
import Catalogue.Properties.Support.GroupFamiliesAffine
import Mathlib.FieldTheory.Finite.Basic

/-! The properties of the groups `C_p ⋊ C_d` of the maps `x ↦ αx + β` of `𝔽_p` with `α^d = 1`, for a
prime `p` and a divisor `d` of `p - 1`, that the record O000716 asserts: the group is solvable and
supersolvable and not perfect; for `d = 1` it is the cyclic group `C_p`, which is abelian, cyclic,
nilpotent, and simple; for `d ≥ 2` it is neither abelian, cyclic, nilpotent, nor simple. In Lean it
is the affine group of the subgroup `rootsMatrices p d` of `GL_1(𝔽_p)` of the scalars `α` with
`α^d = 1`. -/

namespace Catalogue.FrobeniusGroupsOfOrderPd

open Catalogue.Properties Catalogue.Properties.GroupFamilies Catalogue.Properties.GroupFamiliesAffine
  OpenTanuki.AlgebraicGroups.MatrixAlgGroup

variable (p d : ℕ) [hp : Fact p.Prime]

omit hp in
/-- For `d = 1` the subgroup of the scalars `α` with `α^d = 1` is trivial. -/
theorem rootsMatrices_one : rootsMatrices p 1 = ⊥ := by
  rw [rootsMatrices, rootsOfUnity_one, Subgroup.map_bot]

/-- The group `C_p ⋊ C_1` is the group of the translations of `𝔽_p`. -/
def equivBot : FrobeniusGroupsOfOrderPd p 1 ≃* affineSubgroup (⊥ : Subgroup (GL (Fin 1) (ZMod p))) :=
  MulEquiv.subgroupCongr (congrArg affineSubgroup (rootsMatrices_one p))

/-- The group `C_p ⋊ C_1` has order `p`. -/
theorem natCard_one : Nat.card (FrobeniusGroupsOfOrderPd p 1) = p := by
  rw [Nat.card_congr (equivBot p).toEquiv, natCard_bot, Nat.card_zmod]

/-- Let `p` be a prime. Then `C_p ⋊ C_1` is abelian. -/
theorem isCommutative_one : IsCommutative (FrobeniusGroupsOfOrderPd p 1) :=
  (isCommutative_congr (equivBot p)).2 isCommutative_bot

/-- Let `p` be a prime. Then `C_p ⋊ C_1` is cyclic, of prime order `p`. -/
theorem isCyclicGroup_one : IsCyclicGroup (FrobeniusGroupsOfOrderPd p 1) :=
  isCyclic_of_prime_card (natCard_one p)

/-- Let `p` be a prime. Then `C_p ⋊ C_1` is nilpotent. -/
theorem isNilpotentGroup_one : IsNilpotentGroup (FrobeniusGroupsOfOrderPd p 1) :=
  isNilpotentGroup_of_comm (IsCommutative.comm (isCommutative_one p))

/-- Let `p` be a prime. Then `C_p ⋊ C_1` is simple, of prime order `p`. -/
theorem isSimpleGroup_one : IsSimpleGroup (FrobeniusGroupsOfOrderPd p 1) :=
  isSimpleGroup_of_prime_card (natCard_one p)

/-- Let `p` be a prime and `d` a divisor of `p - 1`. Then `C_p ⋊ C_d` is solvable: the translations form an abelian normal
subgroup with a cyclic quotient. -/
theorem isSolvableGroup (_hdvd : d ∣ p - 1) : IsSolvableGroup (FrobeniusGroupsOfOrderPd p d) :=
  isSolvableGroup_one _

/-- Let `p` be a prime and `d` a divisor of `p - 1`. Then `C_p ⋊ C_d` is supersolvable: the translations form a normal subgroup
of prime order `p` with a cyclic quotient. -/
theorem isSupersolvableGroup (_hdvd : d ∣ p - 1) : IsSupersolvableGroup (FrobeniusGroupsOfOrderPd p d) :=
  isSupersolvableGroup_one _ (by rw [Nat.card_zmod]; exact hp.out)

/-- Let `p` be a prime and `d ≥ 2` a divisor of `p - 1`. Then the subgroup of the scalars `α` with
`α^d = 1` contains a scalar `α ≠ 1`: by Cauchy's theorem the cyclic group `𝔽_p^×` of order `p - 1`
has an element of order the least prime factor of `d`. -/
theorem exists_ne_one (hd : 2 ≤ d) (hdvd : d ∣ p - 1) : ∃ b ∈ rootsMatrices p d, b ≠ 1 := by
  have hq : (Nat.minFac d).Prime := Nat.minFac_prime (by omega)
  have : Fact (Nat.minFac d).Prime := ⟨hq⟩
  have hcard : Nat.minFac d ∣ Fintype.card (ZMod p)ˣ := by
    rw [ZMod.card_units p]; exact (Nat.minFac_dvd d).trans hdvd
  obtain ⟨α, hα⟩ := exists_prime_orderOf_dvd_card (Nat.minFac d) hcard
  have hαd : α ^ d = 1 := orderOf_dvd_iff_pow_eq_one.1 (hα ▸ Nat.minFac_dvd d)
  have hα1 : α ≠ 1 := fun h => by rw [h, orderOf_one] at hα; exact hq.one_lt.ne hα
  exact ⟨scalarGL α, ⟨α, (mem_rootsOfUnity d α).2 hαd, rfl⟩, scalarGL_ne_one hα1⟩

/-- Let `p` be a prime and `d ≥ 2` a divisor of `p - 1`. Then `C_p ⋊ C_d` is not abelian. -/
theorem not_isCommutative (hd : 2 ≤ d) (hdvd : d ∣ p - 1) :
    ¬ IsCommutative (FrobeniusGroupsOfOrderPd p d) := by
  obtain ⟨b, hb, hb1⟩ := exists_ne_one p d hd hdvd
  exact not_isCommutative_one _ b hb hb1

/-- Let `p` be a prime and `d ≥ 2` a divisor of `p - 1`. Then `C_p ⋊ C_d` is not cyclic. -/
theorem not_isCyclicGroup (hd : 2 ≤ d) (hdvd : d ∣ p - 1) :
    ¬ IsCyclicGroup (FrobeniusGroupsOfOrderPd p d) :=
  not_isCyclicGroup_of_not_isCommutative (not_isCommutative p d hd hdvd)

/-- Let `p` be a prime and `d ≥ 2` a divisor of `p - 1`. Then `C_p ⋊ C_d` is not nilpotent: the
iterated commutators of the translation `x ↦ x + 1` and a multiplication `x ↦ αx` with `α ≠ 1` are
the translations by `(1 - α)^k ≠ 0`. -/
theorem not_isNilpotentGroup (hd : 2 ≤ d) (hdvd : d ∣ p - 1) :
    ¬ IsNilpotentGroup (FrobeniusGroupsOfOrderPd p d) := by
  obtain ⟨b, hb, hb1⟩ := exists_ne_one p d hd hdvd
  exact not_isNilpotentGroup_one _ b hb hb1

/-- Let `p` be a prime and `d ≥ 2` a divisor of `p - 1`. Then `C_p ⋊ C_d` is not simple: the
translations form a proper nontrivial normal subgroup. -/
theorem not_isSimpleGroup (hd : 2 ≤ d) (hdvd : d ∣ p - 1) :
    ¬ IsSimpleGroup (FrobeniusGroupsOfOrderPd p d) := by
  obtain ⟨b, hb, hb1⟩ := exists_ne_one p d hd hdvd
  exact GroupFamiliesAffine.not_isSimpleGroup _ le_rfl b hb hb1

/-- Let `p` be a prime and `d` a divisor of `p - 1`. Then `C_p ⋊ C_d` is not perfect, since it is solvable and nontrivial. -/
theorem not_isPerfectGroup (hdvd : d ∣ p - 1) : ¬ IsPerfectGroup (FrobeniusGroupsOfOrderPd p d) := by
  have : Nontrivial (FrobeniusGroupsOfOrderPd p d) :=
    ⟨⟨trans _ (fun _ => 1), 1, fun h => by
      rw [← trans_zero] at h
      have := congrFun (trans_injective _ h) 0
      simp at this⟩⟩
  exact not_isPerfectGroup_of_isSolvableGroup (isSolvableGroup p d hdvd)

end Catalogue.FrobeniusGroupsOfOrderPd
