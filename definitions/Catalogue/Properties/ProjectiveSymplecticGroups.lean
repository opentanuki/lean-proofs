import Catalogue.ProjectiveSymplecticGroupAlgebras
import Catalogue.Properties.Support.UnprovedSimpleGroupsClassical
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras

/-! The properties of the projective symplectic groups `C_n(q) = PSp_{2n}(q)` that the record
O000504 asserts and that follow from two elements whose images modulo the center do not commute,
and the corresponding claim of the group algebras (record O000548).

* For `n ≥ 1`, `i < n`, and `c ∈ K`, the block matrices `u_i(c) := [[1, c e_{ii}], [0, 1]]` and
  `l_i(c) := [[1, 0], [c e_{ii}, 1]]` are symplectic (`upper`, `lower`). The commutator of `u_i(1)`
  and `l_i(1)` is `[[1 + 2e_{ii}, -e_{ii}], [e_{ii}, 1 - e_{ii}]]`, which does not commute with
  `u_i(1)`, so the images of `u_i(1)` and `l_i(1)` in `PSp_{2n}(K)` do not commute. Hence `C_n(K)`
  is not abelian (`not_isCommutative`) and not cyclic (`not_isCyclicGroup`), and its group algebra
  over a nonzero commutative ring is not commutative (`groupAlgebra_not_isCommutative`).
* For `n ≥ 3`, the matrices `d_{ij} := [[1 + e_{ij}, 0], [0, 1 - e_{ji}]]` with distinct `i, j < 3`
  satisfy `d_{ij} = [d_{ik}, d_{kj}]` (`diagT_eq_commutator`) and are not all central, so `C_n(K)` is
  not solvable (`not_isSolvableGroup`) and not nilpotent (`not_isNilpotentGroup`). -/

namespace Catalogue.ProjectiveSymplecticGroups

open Matrix Catalogue.Properties Catalogue.Properties.UnprovedSimpleGroups
open GroupAndRepresentationAlgebras
open scoped commutatorElement

variable {n : ℕ} {K : Type*} [Field K]

/-- The symplectic matrix `u_i(c) := [[1, c e_{ii}], [0, 1]]`. -/
def upper (i : Fin n) (c : K) : symplecticGroup (Fin n) K :=
  ⟨fromBlocks 1 (Matrix.single i i c) 0 1, by
    rw [SymplecticGroup.fromBlocks_mem_iff]; simp [transpose_single]⟩

/-- The symplectic matrix `l_i(c) := [[1, 0], [c e_{ii}, 1]]`. -/
def lower (i : Fin n) (c : K) : symplecticGroup (Fin n) K :=
  ⟨fromBlocks 1 0 (Matrix.single i i c) 1, by
    rw [SymplecticGroup.fromBlocks_mem_iff]; simp [transpose_single]⟩

theorem upper_inv (i : Fin n) (c : K) : (upper i c)⁻¹ = upper i (-c) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  simp [upper, fromBlocks_multiply, ← fromBlocks_one, ← Matrix.single_add]

theorem lower_inv (i : Fin n) (c : K) : (lower i c)⁻¹ = lower i (-c) := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  simp [lower, fromBlocks_multiply, ← fromBlocks_one, ← Matrix.single_add]

/-- The commutator of `u_i(1)` and `l_i(1)` is `[[1 + 2e_{ii}, -e_{ii}], [e_{ii}, 1 - e_{ii}]]`. -/
theorem coe_commutator (i : Fin n) :
    ((⁅upper i (1 : K), lower i 1⁆ : symplecticGroup (Fin n) K) : Matrix _ _ K) =
      fromBlocks (1 + Matrix.single i i 2) (Matrix.single i i (-1)) (Matrix.single i i 1)
        (1 + Matrix.single i i (-1)) := by
  rw [commutatorElement_def, upper_inv, lower_inv]
  simp only [upper, lower, Submonoid.coe_mul, fromBlocks_multiply, Matrix.single_mul_single_same,
    mul_one, one_mul, mul_zero, add_zero, zero_add, add_mul, ← Matrix.single_add]
  congr 1
  · rw [add_assoc, ← Matrix.single_add]; norm_num
  · norm_num [← add_assoc, ← Matrix.single_add]
  · norm_num [← add_assoc, ← Matrix.single_add]
  · abel

/-- Let `n ≥ 1` and let `K` be a field. Then `C_n(K)` has two elements that do not commute. -/
theorem exists_mul_ne (hn : 1 ≤ n) : ∃ g h : ProjectiveSymplecticGroups n K, g * h ≠ h * g := by
  let i : Fin n := ⟨0, hn⟩
  refine ⟨QuotientGroup.mk (upper i 1), QuotientGroup.mk (lower i 1),
    Siegel.mk_mul_ne_of_commutator (k := upper i 1) fun e => ?_⟩
  have e' := congrArg (fun x : symplecticGroup (Fin n) K => x.1) e
  simp only [Submonoid.coe_mul] at e'
  rw [coe_commutator] at e'
  simp only [upper, fromBlocks_multiply, Matrix.single_mul_single_same, mul_one, one_mul,
    mul_zero, zero_mul, add_zero, zero_add, fromBlocks_inj] at e'
  have := congrFun (congrFun e'.1 i) i
  simp [Matrix.add_apply] at this

/-- Let `n ≥ 1` and let `K` be a field. Then `C_n(K) = PSp_{2n}(K)` is not abelian. -/
theorem not_isCommutative (hn : 1 ≤ n) : ¬ IsCommutative (ProjectiveSymplecticGroups n K) := by
  obtain ⟨g, h, hgh⟩ := exists_mul_ne (K := K) hn
  exact SimpleGroups.not_isCommutative_of_mul_ne hgh

/-- Let `n ≥ 1` and let `K` be a field. Then `C_n(K) = PSp_{2n}(K)` is not cyclic. -/
theorem not_isCyclicGroup (hn : 1 ≤ n) : ¬ IsCyclicGroup (ProjectiveSymplecticGroups n K) :=
  SimpleGroups.not_isCyclicGroup_of_not_isCommutative (not_isCommutative hn)

/-- Let `n ≥ 1`, let `K` be a field, and let `R` be a nonzero commutative ring. Then the group
algebra `R[C_n(K)]` is not commutative. -/
theorem groupAlgebra_not_isCommutative (hn : 1 ≤ n) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬ IsCommutative (ProjectiveSymplecticGroupAlgebras n K R) := by
  obtain ⟨g, h, hgh⟩ := exists_mul_ne (K := K) hn
  exact monoidAlgebra_not_isCommutative R _ hgh

section Chain

/-- The symplectic matrix `d_{ij} := [[1 + e_{ij}, 0], [0, 1 - e_{ji}]]` for `i ≠ j`, the image of the
transvection `t_{ij}(1)` of `SL_n(K)` under `A ↦ [[A, 0], [0, (A⁻¹)ᵀ]]`. -/
def diagT (i j : Fin n) (hij : i ≠ j) : symplecticGroup (Fin n) K :=
  ⟨fromBlocks (1 + Matrix.single i j 1) 0 0 (1 - Matrix.single j i 1), by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    simp [transpose_single, add_mul, mul_sub, Siegel.single_mul_single_eq_zero hij]⟩

/-- The inverse `[[1 - e_{ij}, 0], [0, 1 + e_{ji}]]` of `d_{ij}`. -/
def diagTInv (i j : Fin n) (hij : i ≠ j) : symplecticGroup (Fin n) K :=
  ⟨fromBlocks (1 - Matrix.single i j 1) 0 0 (1 + Matrix.single j i 1), by
    rw [SymplecticGroup.fromBlocks_mem_iff]
    simp [transpose_single, sub_mul, mul_add, Siegel.single_mul_single_eq_zero hij]⟩

theorem diagT_inv (i j : Fin n) (hij : i ≠ j) : (diagT (K := K) i j hij)⁻¹ = diagTInv i j hij := by
  apply inv_eq_of_mul_eq_one_right
  apply Subtype.ext
  simp [diagT, diagTInv, fromBlocks_multiply, ← fromBlocks_one, add_mul, mul_sub, sub_mul, mul_add,
    Siegel.single_mul_single_eq_zero hij, Siegel.single_mul_single_eq_zero hij.symm]

set_option linter.unusedSimpArgs false in
/-- For distinct `i, j, k`, `d_{ij} = [d_{ik}, d_{kj}]`, as for the transvections of `SL_n(K)`. -/
theorem diagT_eq_commutator {i j k : Fin n} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) :
    diagT (K := K) i j hij = ⁅diagT (K := K) i k hik, diagT (K := K) k j hkj⁆ := by
  rw [commutatorElement_def, diagT_inv, diagT_inv]
  apply Subtype.ext
  simp only [diagT, diagTInv, Submonoid.coe_mul, fromBlocks_multiply, mul_zero, zero_mul, add_zero,
    zero_add]
  congr 1
  · simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, Matrix.single_mul_single_same,
      Siegel.single_mul_single_eq_zero hik.symm, Siegel.single_mul_single_eq_zero hij.symm,
      Siegel.single_mul_single_eq_zero hkj, Siegel.single_mul_single_eq_zero hkj.symm,
      Siegel.single_mul_single_eq_zero hik, Siegel.single_mul_single_eq_zero hij,
      sub_zero, add_zero, zero_add, zero_sub, mul_zero, zero_mul, neg_zero]
    abel
  · simp only [add_mul, mul_add, sub_mul, mul_sub, one_mul, mul_one, Matrix.single_mul_single_same,
      Siegel.single_mul_single_eq_zero hik.symm, Siegel.single_mul_single_eq_zero hij.symm,
      Siegel.single_mul_single_eq_zero hkj, Siegel.single_mul_single_eq_zero hkj.symm,
      Siegel.single_mul_single_eq_zero hik, Siegel.single_mul_single_eq_zero hij,
      sub_zero, add_zero, zero_add, zero_sub, mul_zero, zero_mul, neg_zero]
    abel

set_option linter.unusedSimpArgs false in
/-- Let `n ≥ 3` and let `K` be a field. Then `C_n(K) = PSp_{2n}(K)` is not solvable: the matrices
`d_{ij}` for distinct `i, j < 3` are commutators of two of them, and their images in `PSp_{2n}(K)` are
not all `1`, since `d_{01}` and `d_{10}` do not commute. -/
theorem not_isSolvableGroup (hn : 3 ≤ n) : ¬ IsSolvableGroup (ProjectiveSymplecticGroups n K) := by
  let c : Fin 3 → Fin n := Fin.castLE hn
  have hc : ∀ {i j : Fin 3}, i ≠ j → c i ≠ c j := fun h e => h (Fin.castLE_injective hn e)
  let S : Set (symplecticGroup (Fin n) K) :=
    {g | ∃ i j : Fin 3, ∃ hij : i ≠ j, g = diagT (c i) (c j) (hc hij)}
  have hcl : ∀ s ∈ S, ∃ t ∈ S, ∃ u ∈ S, s = ⁅t, u⁆ := by
    rintro s ⟨i, j, hij, rfl⟩
    obtain ⟨k, hki, hkj⟩ := Siegel.exists_third i j
    exact ⟨_, ⟨i, k, Ne.symm hki, rfl⟩, _, ⟨k, j, hkj, rfl⟩,
      diagT_eq_commutator (hc hij) (hc (Ne.symm hki)) (hc hkj)⟩
  have h01 : c 0 ≠ c 1 := hc (by decide)
  have hnc : diagT (K := K) (c 0) (c 1) h01 * diagT (c 1) (c 0) h01.symm ≠
      diagT (c 1) (c 0) h01.symm * diagT (c 0) (c 1) h01 := by
    intro e
    have e' := congrArg (fun x : symplecticGroup (Fin n) K => x.1 (Sum.inl (c 0)) (Sum.inl (c 0))) e
    simp only [diagT, Submonoid.coe_mul, fromBlocks_multiply, mul_zero, add_zero,
      fromBlocks_apply₁₁, add_mul, mul_add, one_mul, mul_one, Matrix.single_mul_single_same,
      Matrix.add_apply, Matrix.one_apply, Matrix.single_apply] at e'
    simp [h01, h01.symm] at e'
  refine Siegel.not_isSolvable_of_commutator_closed (QuotientGroup.mk '' S)
    ⟨_, ⟨_, ⟨0, 1, by decide, rfl⟩, rfl⟩, fun e => hnc ?_⟩ ?_
  · rw [QuotientGroup.eq_one_iff] at e
    exact (Subgroup.mem_center_iff.mp e _).symm
  · rintro _ ⟨s, hs, rfl⟩
    obtain ⟨t, ht, u, hu, rfl⟩ := hcl s hs
    exact ⟨_, ⟨t, ht, rfl⟩, _, ⟨u, hu, rfl⟩, map_commutatorElement (QuotientGroup.mk' _) t u⟩

/-- Let `n ≥ 3` and let `K` be a field. Then `C_n(K) = PSp_{2n}(K)` is not nilpotent, since it is
not solvable. -/
theorem not_isNilpotentGroup (hn : 3 ≤ n) : ¬ IsNilpotentGroup (ProjectiveSymplecticGroups n K) :=
  SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup (not_isSolvableGroup hn)

end Chain

end Catalogue.ProjectiveSymplecticGroups
