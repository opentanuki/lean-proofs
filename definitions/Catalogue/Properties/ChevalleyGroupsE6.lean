import Catalogue.ChevalleyGroupsE6
import Catalogue.ChevalleyGroupAlgebrasE6
import Catalogue.Properties.Support.ChevalleyCommutators
import Catalogue.Properties.ChevalleyGroupsE6Ok0
import Catalogue.Properties.ChevalleyGroupsE6Ok1
import Catalogue.Properties.ChevalleyGroupsE6Ok2
import Catalogue.Properties.ChevalleyGroupsE6Ok3
import Catalogue.Properties.ChevalleyGroupsE6Ok4
import Catalogue.Properties.ChevalleyGroupsE6Ok5
import Catalogue.Properties.ChevalleyGroupsE6Comm0
import Catalogue.Properties.ChevalleyGroupsE6Comm1
import Catalogue.Properties.ChevalleyGroupsE6Comm2
import Catalogue.Properties.ChevalleyGroupsE6Comm3
import Catalogue.Properties.ChevalleyGroupsE6Comm4
import Catalogue.Properties.ChevalleyGroupsE6Comm5

/-! The group properties that the record O000506 asserts of the Chevalley groups `E_6(K)`, and the
noncommutativity of their group algebras (record O000550), for every field `K`.

* Every root element has the inverse `x_g(t)^{-1} = x_g(-t)`, and every root element is a commutator
  of two root elements, `x_g(t) = [x_a(s t), x_b(e)]` with signs `s, e = ±1`: both identities are
  checked for all `t` by applying the matrices to every basis vector, so `E_6(K)` is perfect
  (`isPerfectGroup`).
* The root elements `x_{6}(1)` and `x_{38}(1)` do not commute, since their commutator is a root element
  other than `1`; so `E_6(K)` is not abelian (`not_isCommutative`), not cyclic, and its group algebra
  over a nonzero commutative ring is not commutative (`groupAlgebra_not_isCommutative`). Being
  perfect and nontrivial, `E_6(K)` is not solvable (`not_isSolvableGroup`), hence not nilpotent
  (`not_isNilpotentGroup`). -/

namespace Catalogue.Properties.ChevalleyGroupsE6

open Catalogue.SimpleGroupsLieType Catalogue.Properties.ChevalleyRootElements
  Catalogue.Properties.ChevalleyCommutators Catalogue.SimpleGroupsData
  Catalogue.Properties.ChevalleyGroupsE6Tables

/-- The tables describe the root elements of type $E_6$. -/
theorem tablesFor : TablesFor E6.data tabs where
  sorted := sorted
  dim_le := by decide
  len_le := by decide +kernel
  ok := by
    have hlen : tabs.length = 12 * 6 := by decide +kernel
    rw [hlen]
    refine forall_lt_of_chunks _ 12 6 fun k hk => ?_
    match k, hk with
    | 0, _ => exact ChevalleyGroupsE6Ok0.ok
    | 1, _ => exact ChevalleyGroupsE6Ok1.ok
    | 2, _ => exact ChevalleyGroupsE6Ok2.ok
    | 3, _ => exact ChevalleyGroupsE6Ok3.ok
    | 4, _ => exact ChevalleyGroupsE6Ok4.ok
    | 5, _ => exact ChevalleyGroupsE6Ok5.ok
    | k + 6, hk => exact absurd hk (by omega)

/-- All commutator relations and inverses hold. -/
theorem check_all : ∀ g < 12 * 6, (checkComm (commOf g) && checkInv g) = true :=
  forall_lt_of_chunks _ 12 6 fun k hk => by
    match k, hk with
    | 0, _ => exact ChevalleyGroupsE6Comm0.check
    | 1, _ => exact ChevalleyGroupsE6Comm1.check
    | 2, _ => exact ChevalleyGroupsE6Comm2.check
    | 3, _ => exact ChevalleyGroupsE6Comm3.check
    | 4, _ => exact ChevalleyGroupsE6Comm4.check
    | 5, _ => exact ChevalleyGroupsE6Comm5.check
    | k + 6, hk => exact absurd hk (by omega)

theorem lt_two_npos {g : ℕ} (hg : g < 2 * E6.data.npos) : g < 12 * 6 := hg

theorem inv_of (K : Type*) [Field K] {g : ℕ} (h : checkInv g = true) :
    HasInverses E6.data K g := by
  intro t
  have := rootProdM_eq tablesFor h K (by simp) t t
  simpa [rootProdM, monoEval] using this

theorem comm_of (K : Type*) [Field K] {x : ℕ × ℕ × ℕ × ℤ × ℤ} (h : checkComm x = true) (t : K) :
    E6.data.rootElement K x.2.1 (x.2.2.2.1 * t) * E6.data.rootElement K x.2.2.1 x.2.2.2.2 *
      E6.data.rootElement K x.2.1 (-(x.2.2.2.1 * t)) *
        E6.data.rootElement K x.2.2.1 (-x.2.2.2.2) = E6.data.rootElement K x.1 t := by
  have := rootProdM_eq tablesFor h K (by simp) t t
  simpa [rootProdM, monoEval, mul_assoc] using this

/-- Let `K` be a field. Then every root element of `E_6(K)` has the inverse `x_i(t)^{-1} = x_i(-t)`. -/
theorem hasInverses (K : Type*) [Field K] : ∀ i < 2 * E6.data.npos, HasInverses E6.data K i := by
  intro i hi
  have h := check_all i (lt_two_npos hi)
  simp only [Bool.and_eq_true] at h
  exact inv_of K h.2

/-- Let `K` be a field. Then the Chevalley group `E_6(K)` is perfect: every root element `x_g(t)` is a
commutator `[x_a(s t), x_b(e)]` of two root elements. -/
theorem isPerfectGroup (K : Type*) [Field K] : IsPerfectGroup (ChevalleyGroupsE6 K) := by
  refine isPerfect_group (hasInverses K) fun g hg t => ?_
  have h := check_all g (lt_two_npos hg)
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, ha, hb⟩ := commOf_spec g (lt_two_npos hg)
  have e := comm_of K h.1 t
  rw [h1] at e
  exact rootElt_mem_commutator (hasInverses K _ ha) (hasInverses K _ hb) _ ha hb hg e

/-- Let `K` be a field. Then the root elements `x_{6}(1)` and `x_{38}(1)` of `E_6(K)` do not commute. -/
theorem mul_ne (K : Type*) [Field K] :
    rootElt E6.data K 6 (hasInverses K 6 (by decide)) (by decide) (((-1 : ℤ) : K) * ((-1 : ℤ) : K)) *
      rootElt E6.data K 38 (hasInverses K 38 (by decide)) (by decide) ((1 : ℤ) : K) ≠
    rootElt E6.data K 38 (hasInverses K 38 (by decide)) (by decide) ((1 : ℤ) : K) *
      rootElt E6.data K 6 (hasInverses K 6 (by decide)) (by decide) (((-1 : ℤ) : K) * ((-1 : ℤ) : K)) := by
  have hx : commOf 0 = (0, 6, 38, -1, 1) := by decide +kernel
  have h := check_all 0 (by decide)
  simp only [Bool.and_eq_true, hx] at h
  have e := comm_of K h.1 ((-1 : ℤ) : K)
  have hne : E6.data.rootElement K 0 ((-1 : ℤ) : K) ≠ 1 :=
    rootElement_ne_one tablesFor (by decide +kernel) (-1) ⟨6, by decide⟩ ⟨2, by decide⟩ (by decide)
      (by decide +kernel)
  exact mul_ne_of_commutator _ _ _ _ e hne

/-- Let `K` be a field. Then the Chevalley group `E_6(K)` is not abelian. -/
theorem not_isCommutative (K : Type*) [Field K] : ¬ IsCommutative (ChevalleyGroupsE6 K) :=
  SimpleGroups.not_isCommutative_of_mul_ne (mul_ne K)

/-- Let `K` be a field. Then the Chevalley group `E_6(K)` is not cyclic, since it is not abelian. -/
theorem not_isCyclicGroup (K : Type*) [Field K] : ¬ IsCyclicGroup (ChevalleyGroupsE6 K) :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative (not_isCommutative K)

/-- Let `K` be a field. Then the Chevalley group `E_6(K)` is not solvable, since it is perfect and
nontrivial. -/
theorem not_isSolvableGroup (K : Type*) [Field K] : ¬ IsSolvableGroup (ChevalleyGroupsE6 K) := by
  have := SimpleGroups.nontrivial_of_not_isCommutative (not_isCommutative K)
  exact SimpleGroups.not_isSolvableGroup_of_isPerfectGroup (isPerfectGroup K)

/-- Let `K` be a field. Then the Chevalley group `E_6(K)` is not nilpotent, since it is not solvable. -/
theorem not_isNilpotentGroup (K : Type*) [Field K] : ¬ IsNilpotentGroup (ChevalleyGroupsE6 K) :=
  SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup (not_isSolvableGroup K)

/-- Let `K` be a field and let `R` be a nonzero commutative ring. Then the group algebra
`R[E_6(K)]` is not commutative. -/
theorem groupAlgebra_not_isCommutative (K : Type*) [Field K] (R : Type*) [CommRing R]
    [Nontrivial R] : ¬ IsCommutative (ChevalleyGroupAlgebrasE6 K R) :=
  groupAlgebra_not_isCommutative_of (not_isCommutative K) R

end Catalogue.Properties.ChevalleyGroupsE6
