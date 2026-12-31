import Catalogue.ChevalleyGroupsE7
import Catalogue.ChevalleyGroupAlgebrasE7
import Catalogue.Properties.Support.ChevalleyCommutators
import Catalogue.Properties.ChevalleyGroupsE7Ok0
import Catalogue.Properties.ChevalleyGroupsE7Ok1
import Catalogue.Properties.ChevalleyGroupsE7Ok2
import Catalogue.Properties.ChevalleyGroupsE7Ok3
import Catalogue.Properties.ChevalleyGroupsE7Ok4
import Catalogue.Properties.ChevalleyGroupsE7Ok5
import Catalogue.Properties.ChevalleyGroupsE7Ok6
import Catalogue.Properties.ChevalleyGroupsE7Comm0
import Catalogue.Properties.ChevalleyGroupsE7Comm1
import Catalogue.Properties.ChevalleyGroupsE7Comm2
import Catalogue.Properties.ChevalleyGroupsE7Comm3
import Catalogue.Properties.ChevalleyGroupsE7Comm4
import Catalogue.Properties.ChevalleyGroupsE7Comm5
import Catalogue.Properties.ChevalleyGroupsE7Comm6

/-! The group properties that the record O000507 asserts of the Chevalley groups `E_7(K)`, and the
noncommutativity of their group algebras (record O000551), for every field `K`.

* Every root element has the inverse `x_g(t)^{-1} = x_g(-t)`, and every root element is a commutator
  of two root elements, `x_g(t) = [x_a(s t), x_b(e)]` with signs `s, e = ±1`: both identities are
  checked for all `t` by applying the matrices to every basis vector, so `E_7(K)` is perfect
  (`isPerfectGroup`).
* The root elements `x_{7}(1)` and `x_{65}(1)` do not commute, since their commutator is a root element
  other than `1`; so `E_7(K)` is not abelian (`not_isCommutative`), not cyclic, and its group algebra
  over a nonzero commutative ring is not commutative (`groupAlgebra_not_isCommutative`). Being
  perfect and nontrivial, `E_7(K)` is not solvable (`not_isSolvableGroup`), hence not nilpotent
  (`not_isNilpotentGroup`). -/

namespace Catalogue.Properties.ChevalleyGroupsE7

open Catalogue.SimpleGroupsLieType Catalogue.Properties.ChevalleyRootElements
  Catalogue.Properties.ChevalleyCommutators Catalogue.SimpleGroupsData
  Catalogue.Properties.ChevalleyGroupsE7Tables

/-- The tables describe the root elements of type $E_7$. -/
theorem tablesFor : TablesFor E7.data tabs where
  sorted := sorted
  dim_le := by decide
  len_le := by decide +kernel
  ok := by
    have hlen : tabs.length = 18 * 7 := by decide +kernel
    rw [hlen]
    refine forall_lt_of_chunks _ 18 7 fun k hk => ?_
    match k, hk with
    | 0, _ => exact ChevalleyGroupsE7Ok0.ok
    | 1, _ => exact ChevalleyGroupsE7Ok1.ok
    | 2, _ => exact ChevalleyGroupsE7Ok2.ok
    | 3, _ => exact ChevalleyGroupsE7Ok3.ok
    | 4, _ => exact ChevalleyGroupsE7Ok4.ok
    | 5, _ => exact ChevalleyGroupsE7Ok5.ok
    | 6, _ => exact ChevalleyGroupsE7Ok6.ok
    | k + 7, hk => exact absurd hk (by omega)

/-- All commutator relations and inverses hold. -/
theorem check_all : ∀ g < 18 * 7, (checkComm (commOf g) && checkInv g) = true :=
  forall_lt_of_chunks _ 18 7 fun k hk => by
    match k, hk with
    | 0, _ => exact ChevalleyGroupsE7Comm0.check
    | 1, _ => exact ChevalleyGroupsE7Comm1.check
    | 2, _ => exact ChevalleyGroupsE7Comm2.check
    | 3, _ => exact ChevalleyGroupsE7Comm3.check
    | 4, _ => exact ChevalleyGroupsE7Comm4.check
    | 5, _ => exact ChevalleyGroupsE7Comm5.check
    | 6, _ => exact ChevalleyGroupsE7Comm6.check
    | k + 7, hk => exact absurd hk (by omega)

theorem lt_two_npos {g : ℕ} (hg : g < 2 * E7.data.npos) : g < 18 * 7 := hg

theorem inv_of (K : Type*) [Field K] {g : ℕ} (h : checkInv g = true) :
    HasInverses E7.data K g := by
  intro t
  have := rootProdM_eq tablesFor h K (by simp) t t
  simpa [rootProdM, monoEval] using this

theorem comm_of (K : Type*) [Field K] {x : ℕ × ℕ × ℕ × ℤ × ℤ} (h : checkComm x = true) (t : K) :
    E7.data.rootElement K x.2.1 (x.2.2.2.1 * t) * E7.data.rootElement K x.2.2.1 x.2.2.2.2 *
      E7.data.rootElement K x.2.1 (-(x.2.2.2.1 * t)) *
        E7.data.rootElement K x.2.2.1 (-x.2.2.2.2) = E7.data.rootElement K x.1 t := by
  have := rootProdM_eq tablesFor h K (by simp) t t
  simpa [rootProdM, monoEval, mul_assoc] using this

/-- Let `K` be a field. Then every root element of `E_7(K)` has the inverse `x_i(t)^{-1} = x_i(-t)`. -/
theorem hasInverses (K : Type*) [Field K] : ∀ i < 2 * E7.data.npos, HasInverses E7.data K i := by
  intro i hi
  have h := check_all i (lt_two_npos hi)
  simp only [Bool.and_eq_true] at h
  exact inv_of K h.2

/-- Let `K` be a field. Then the Chevalley group `E_7(K)` is perfect: every root element `x_g(t)` is a
commutator `[x_a(s t), x_b(e)]` of two root elements. -/
theorem isPerfectGroup (K : Type*) [Field K] : IsPerfectGroup (ChevalleyGroupsE7 K) := by
  refine isPerfect_group (hasInverses K) fun g hg t => ?_
  have h := check_all g (lt_two_npos hg)
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, ha, hb⟩ := commOf_spec g (lt_two_npos hg)
  have e := comm_of K h.1 t
  rw [h1] at e
  exact rootElt_mem_commutator (hasInverses K _ ha) (hasInverses K _ hb) _ ha hb hg e

/-- Let `K` be a field. Then the root elements `x_{7}(1)` and `x_{65}(1)` of `E_7(K)` do not commute. -/
theorem mul_ne (K : Type*) [Field K] :
    rootElt E7.data K 7 (hasInverses K 7 (by decide)) (by decide) (((-1 : ℤ) : K) * ((-1 : ℤ) : K)) *
      rootElt E7.data K 65 (hasInverses K 65 (by decide)) (by decide) ((1 : ℤ) : K) ≠
    rootElt E7.data K 65 (hasInverses K 65 (by decide)) (by decide) ((1 : ℤ) : K) *
      rootElt E7.data K 7 (hasInverses K 7 (by decide)) (by decide) (((-1 : ℤ) : K) * ((-1 : ℤ) : K)) := by
  have hx : commOf 0 = (0, 7, 65, -1, 1) := by decide +kernel
  have h := check_all 0 (by decide)
  simp only [Bool.and_eq_true, hx] at h
  have e := comm_of K h.1 ((-1 : ℤ) : K)
  have hne : E7.data.rootElement K 0 ((-1 : ℤ) : K) ≠ 1 :=
    rootElement_ne_one tablesFor (by decide +kernel) (-1) ⟨7, by decide⟩ ⟨2, by decide⟩ (by decide)
      (by decide +kernel)
  exact mul_ne_of_commutator _ _ _ _ e hne

/-- Let `K` be a field. Then the Chevalley group `E_7(K)` is not abelian. -/
theorem not_isCommutative (K : Type*) [Field K] : ¬ IsCommutative (ChevalleyGroupsE7 K) :=
  SimpleGroups.not_isCommutative_of_mul_ne (mul_ne K)

/-- Let `K` be a field. Then the Chevalley group `E_7(K)` is not cyclic, since it is not abelian. -/
theorem not_isCyclicGroup (K : Type*) [Field K] : ¬ IsCyclicGroup (ChevalleyGroupsE7 K) :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative (not_isCommutative K)

/-- Let `K` be a field. Then the Chevalley group `E_7(K)` is not solvable, since it is perfect and
nontrivial. -/
theorem not_isSolvableGroup (K : Type*) [Field K] : ¬ IsSolvableGroup (ChevalleyGroupsE7 K) := by
  have := SimpleGroups.nontrivial_of_not_isCommutative (not_isCommutative K)
  exact SimpleGroups.not_isSolvableGroup_of_isPerfectGroup (isPerfectGroup K)

/-- Let `K` be a field. Then the Chevalley group `E_7(K)` is not nilpotent, since it is not solvable. -/
theorem not_isNilpotentGroup (K : Type*) [Field K] : ¬ IsNilpotentGroup (ChevalleyGroupsE7 K) :=
  SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup (not_isSolvableGroup K)

/-- Let `K` be a field and let `R` be a nonzero commutative ring. Then the group algebra
`R[E_7(K)]` is not commutative. -/
theorem groupAlgebra_not_isCommutative (K : Type*) [Field K] (R : Type*) [CommRing R]
    [Nontrivial R] : ¬ IsCommutative (ChevalleyGroupAlgebrasE7 K R) :=
  groupAlgebra_not_isCommutative_of (not_isCommutative K) R

end Catalogue.Properties.ChevalleyGroupsE7
