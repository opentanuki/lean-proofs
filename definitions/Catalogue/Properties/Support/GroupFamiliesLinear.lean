import Catalogue.Properties.Support.GroupFamiliesMatrices
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Tactic

/-! Helpers for the properties of the finite linear groups of the area `groups`.

* **Perfectness of `SL_n` for `n ≥ 3`.** Over a field, every transvection `1 + c e_{ij}` is the
  commutator of `1 + c e_{ik}` and `1 + e_{kj}` for a third index `k`
  (`transvection_eq_commutator`), every matrix `diag(c at i, c⁻¹ at j)` is a product of six
  transvections (`diag2n_eq_prod`), and these generate `SL_n` (Mathlib's
  `diagonal_transvection_induction'`), so `SL_n(K)` is perfect (`isPerfect_SL`).
* **Change of field.** A ring isomorphism `R ≃+* S` induces isomorphisms `GL_n(R) ≃* GL_n(S)` and
  `SL_n(R) ≃* SL_n(S)`.
* **Permutation matrices.** The permutation matrices form a copy of `S_n` in `GL_n(K)`. -/

namespace Catalogue.Properties.GroupFamiliesLinear

open Matrix Matrix.SpecialLinearGroup
open scoped commutatorElement

variable {ι F : Type*} [Fintype ι] [DecidableEq ι] [Field F]

/-- Let `i ≠ j`. Then `diag(c at i, c⁻¹ at j)` is the product
`t_{ij}(c) t_{ji}(-c⁻¹) t_{ij}(c) t_{ij}(-1) t_{ji}(1) t_{ij}(-1)` of six transvections. -/
theorem diag2n_eq_prod {i j : ι} (hij : i ≠ j) (a : F) (ha : a ≠ 0) :
    diag2n hij a ha = SpecialLinearGroup.transvection hij a *
      SpecialLinearGroup.transvection hij.symm (- a⁻¹) *
      SpecialLinearGroup.transvection hij a *
      SpecialLinearGroup.transvection hij (-1) *
      SpecialLinearGroup.transvection hij.symm 1 *
      SpecialLinearGroup.transvection hij (-1) := by
  ext k l
  simp only [SpecialLinearGroup.coe_mul, transvection_coe, diag2n_coe]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, single_mul_single_same]
  simp only [Matrix.add_apply, Matrix.one_apply, single_apply, diagonal_apply]
  have hji : j ≠ i := Ne.symm hij
  split_ifs <;> subst_vars <;> simp_all <;> aesop

/-- Let `i, j, k` be distinct. Then `1 + c e_{ij}` is the commutator of `1 + c e_{ik}` and
`1 + e_{kj}`. -/
theorem transvection_eq_commutator {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hkj : k ≠ j) (c : F) :
    SpecialLinearGroup.transvection hij c =
      ⁅SpecialLinearGroup.transvection hik c, SpecialLinearGroup.transvection hkj (1 : F)⁆ := by
  rw [commutatorElement_def, transvection_inv, transvection_inv]
  ext l m
  simp only [SpecialLinearGroup.coe_mul, transvection_coe]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_one, Matrix.one_mul, single_mul_single_same]
  simp only [Matrix.add_apply, Matrix.one_apply, single_apply]
  have hji : j ≠ i := Ne.symm hij
  have hki : k ≠ i := Ne.symm hik
  have hjk : j ≠ k := Ne.symm hkj
  split_ifs <;> subst_vars <;> simp_all

/-- Let `ι` have at least three elements. Then every transvection of `SL_ι(F)` is a commutator. -/
theorem transvection_mem_commutator (h3 : 3 ≤ Fintype.card ι) {i j : ι} (hij : i ≠ j) (c : F) :
    SpecialLinearGroup.transvection hij c ∈ commutator (SpecialLinearGroup ι F) := by
  classical
  obtain ⟨k, hki, hkj⟩ : ∃ k, k ≠ i ∧ k ≠ j := by
    by_contra hne
    simp only [not_exists, not_and, not_not] at hne
    have hsub : (Finset.univ : Finset ι) ⊆ {i, j} := fun k _ => by
      by_cases hki : k = i
      · simp [hki]
      · simp [hne k hki]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    have := Finset.card_le_two (a := i) (b := j)
    omega
  rw [transvection_eq_commutator hij (Ne.symm hki) hkj c]
  exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- Let `ι` have at least three elements and let `F` be a field. Then `SL_ι(F)` is perfect. -/
theorem commutator_SL_eq_top (h3 : 3 ≤ Fintype.card ι) :
    commutator (SpecialLinearGroup ι F) = ⊤ := by
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  refine eq_top_iff.2 fun M _ => diagonal_transvection_induction' (· ∈ commutator _) M
    (fun i j hij c hc => ?_) (fun i j hij c => transvection_mem_commutator h3 hij c)
    (fun _ _ => Subgroup.mul_mem _)
  rw [diag2n_eq_prod hij c hc]
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
    (Subgroup.mul_mem _ ?_ ?_) ?_) ?_) ?_) ?_ <;> exact transvection_mem_commutator h3 _ _

section Change

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {R S : Type*} [CommRing R] [CommRing S]

/-- A ring isomorphism `R ≃+* S` induces an isomorphism `SL_ι(R) ≃* SL_ι(S)`. -/
def slEquiv (e : R ≃+* S) : SpecialLinearGroup ι R ≃* SpecialLinearGroup ι S :=
  MulEquiv.mk' ⟨SpecialLinearGroup.map (e : R →+* S), SpecialLinearGroup.map (e.symm : S →+* R),
    fun A => Subtype.ext (by ext i j; simp), fun A => Subtype.ext (by ext i j; simp)⟩
    (fun x y => map_mul (SpecialLinearGroup.map (e : R →+* S)) x y)

end Change

section SmallFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies

/-- The matrix `[[0, 1], [1, 1]]` of `SL_2(𝔽_2)`. -/
def sl2F2g : SpecialLinearGroup (Fin 2) (ZMod 2) := ⟨!![0, 1; 1, 1], by decide⟩

/-- The matrix `[[0, 1], [1, 0]]` of `SL_2(𝔽_2)`. -/
def sl2F2h : SpecialLinearGroup (Fin 2) (ZMod 2) := ⟨!![0, 1; 1, 0], by decide⟩

/-- The group `SL_2(𝔽_2)` is not nilpotent: the iterated commutators of `[[0, 1], [1, 1]]` and
`[[0, 1], [1, 0]]` repeat with period two without reaching the identity, checked by computation. -/
theorem not_isNilpotentGroup_SL2_F2 : ¬ IsNilpotentGroup (SpecialLinearGroup (Fin 2) (ZMod 2)) :=
  not_isNilpotentGroup_of_iterComm_periodic (g := sl2F2g) (h := sl2F2h) (m := 2) two_pos
    (by decide) (by decide)

/-- The matrix `[[0, 1], [2, 0]]` of `SL_2(𝔽_3)`. -/
def sl2F3g : SpecialLinearGroup (Fin 2) (ZMod 3) := ⟨!![0, 1; 2, 0], by decide⟩

/-- The matrix `[[0, 1], [2, 1]]` of `SL_2(𝔽_3)`. -/
def sl2F3h : SpecialLinearGroup (Fin 2) (ZMod 3) := ⟨!![0, 1; 2, 1], by decide⟩

/-- The group `SL_2(𝔽_3)` is not nilpotent: the iterated commutators of `[[0, 1], [2, 0]]` and
`[[0, 1], [2, 1]]` repeat with period three without reaching the identity, checked by computation. -/
theorem not_isNilpotentGroup_SL2_F3 : ¬ IsNilpotentGroup (SpecialLinearGroup (Fin 2) (ZMod 3)) :=
  not_isNilpotentGroup_of_iterComm_periodic (g := sl2F3g) (h := sl2F3h) (m := 3) (by norm_num)
    (by decide) (by decide)

/-- The elements `g` with `g^e = 1` of a finite group in which this set is closed under products. -/
def powSubgroup {G : Type*} [Group G] (e : ℕ) (hmul : ∀ a b : G, a ^ e = 1 → b ^ e = 1 → (a * b) ^ e = 1) :
    Subgroup G where
  carrier := {g | g ^ e = 1}
  one_mem' := one_pow e
  mul_mem' := fun {a b} ha hb => hmul a b ha hb
  inv_mem' := fun {a} ha => by simp only [Set.mem_ofPred_eq, inv_pow] at ha ⊢; rw [ha, inv_one]

/-- The subgroup of the elements `g` with `g^e = 1` is normal. -/
theorem powSubgroup_normal {G : Type*} [Group G] (e : ℕ) (hmul) : (powSubgroup (G := G) e hmul).Normal :=
  ⟨fun n hn g => by
    show (g * n * g⁻¹) ^ e = 1
    rw [conj_pow]
    have : n ^ e = 1 := hn
    rw [this, mul_one, mul_inv_cancel]⟩

/-- Let `N` be a normal subgroup of a finite group `G` that is a `p`-group, with `G/N` of prime order.
Then `G` is solvable. -/
theorem isSolvableGroup_of_pGroup_normal {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    {p r : ℕ} [Fact p.Prime] [Fact r.Prime] (hN : IsPGroup p N) (hQ : Nat.card (G ⧸ N) = r) :
    IsSolvableGroup G := by
  refine isSolvableGroup_of_normal N (IsNilpotentGroup.isSolvableGroup ?_) ?_
  · exact isNilpotentGroup_of_isPGroup hN
  · have : IsCyclic (G ⧸ N) := isCyclic_of_prime_card hQ
    exact isSolvableGroup_of_comm (IsCyclicGroup.comm this)

/-- The elements of order dividing three of `SL_2(𝔽_2)`, a normal subgroup. -/
def sl2F2N : Subgroup (SpecialLinearGroup (Fin 2) (ZMod 2)) := powSubgroup 3 (by decide)

instance : DecidablePred (· ∈ sl2F2N) := fun g => inferInstanceAs (Decidable (g ^ 3 = 1))

/-- The subgroup of the elements of order dividing three of `SL_2(𝔽_2)` has three elements. -/
theorem card_sl2F2N : Fintype.card sl2F2N = 3 := by decide

/-- The group `SL_2(𝔽_2)` has six elements. -/
theorem card_SL2_F2 : Fintype.card (SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 := by decide

/-- The group `SL_2(𝔽_2)` of order six is solvable: its elements of order dividing three form a
normal subgroup of order three with a quotient of order two, checked by computation. -/
theorem isSolvableGroup_SL2_F2 : IsSolvableGroup (SpecialLinearGroup (Fin 2) (ZMod 2)) := by
  have : sl2F2N.Normal := powSubgroup_normal 3 _
  have hN : Nat.card sl2F2N = 3 := by rw [Nat.card_eq_fintype_card, card_sl2F2N]
  have hG : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 2)) = 6 := by
    rw [Nat.card_eq_fintype_card, card_SL2_F2]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine isSolvableGroup_of_pGroup_normal sl2F2N (p := 3) (r := 2) (IsPGroup.of_card (n := 1) hN) ?_
  have := Subgroup.card_eq_card_quotient_mul_card_subgroup sl2F2N
  rw [hG, hN] at this
  omega

/-- The elements of order dividing four of `SL_2(𝔽_3)`, a normal subgroup, the quaternion unit
group. -/
def sl2F3N : Subgroup (SpecialLinearGroup (Fin 2) (ZMod 3)) := powSubgroup 4 (by decide)

instance : DecidablePred (· ∈ sl2F3N) := fun g => inferInstanceAs (Decidable (g ^ 4 = 1))

/-- The subgroup of the elements of order dividing four of `SL_2(𝔽_3)` has eight elements. -/
theorem card_sl2F3N : Fintype.card sl2F3N = 8 := by decide

/-- The group `SL_2(𝔽_3)` has `24` elements. -/
theorem card_SL2_F3 : Fintype.card (SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by decide

/-- The group `SL_2(𝔽_3)` of order `24` is solvable: its elements of order dividing four form a normal
subgroup of order eight with a quotient of order three, checked by computation. -/
theorem isSolvableGroup_SL2_F3 : IsSolvableGroup (SpecialLinearGroup (Fin 2) (ZMod 3)) := by
  have : sl2F3N.Normal := powSubgroup_normal 4 _
  have hN : Nat.card sl2F3N = 8 := by rw [Nat.card_eq_fintype_card, card_sl2F3N]
  have hG : Nat.card (SpecialLinearGroup (Fin 2) (ZMod 3)) = 24 := by
    rw [Nat.card_eq_fintype_card, card_SL2_F3]
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine isSolvableGroup_of_pGroup_normal sl2F3N (p := 2) (r := 3) (IsPGroup.of_card (n := 3) hN) ?_
  have := Subgroup.card_eq_card_quotient_mul_card_subgroup sl2F3N
  rw [hG, hN] at this
  omega

end SmallFields

section General

open Catalogue.Properties Catalogue.Properties.GroupFamilies Catalogue.Properties.GroupFamiliesMatrices

variable {K : Type*} [Field K]

/-- A finite field with at most three elements has two or three elements. -/
theorem card_eq_two_or_three [Fintype K] (h : Fintype.card K ≤ 3) :
    Fintype.card K = 2 ∨ Fintype.card K = 3 := by
  have := Fintype.one_lt_card (α := K)
  omega

/-- Let `K` be a finite field with at most three elements. Then `SL_2(K)` is solvable. -/
theorem isSolvableGroup_SL2_of_card_le_three [Fintype K] (h : Fintype.card K ≤ 3) :
    IsSolvableGroup (SpecialLinearGroup (Fin 2) K) := by
  rcases card_eq_two_or_three h with h2 | h3
  · exact (isSolvableGroup_congr (slEquiv (ZMod.ringEquivOfPrime K Nat.prime_two h2))).1
      isSolvableGroup_SL2_F2
  · exact (isSolvableGroup_congr (slEquiv (ZMod.ringEquivOfPrime K Nat.prime_three h3))).1
      isSolvableGroup_SL2_F3

/-- Let `K` be a finite field with at most three elements. Then `SL_2(K)` is not nilpotent. -/
theorem not_isNilpotentGroup_SL2_of_card_le_three [Fintype K] (h : Fintype.card K ≤ 3) :
    ¬ IsNilpotentGroup (SpecialLinearGroup (Fin 2) K) := by
  rcases card_eq_two_or_three h with h2 | h3
  · rw [← isNilpotentGroup_congr (slEquiv (ZMod.ringEquivOfPrime K Nat.prime_two h2))]
    exact not_isNilpotentGroup_SL2_F2
  · rw [← isNilpotentGroup_congr (slEquiv (ZMod.ringEquivOfPrime K Nat.prime_three h3))]
    exact not_isNilpotentGroup_SL2_F3

/-- Let `n ≥ 2`. Then `SL_n(K)` is nontrivial. -/
theorem nontrivial_SL {n : ℕ} (hn : 2 ≤ n) : Nontrivial (SpecialLinearGroup (Fin n) K) := by
  refine ⟨⟨SpecialLinearGroup.transvection (i := (⟨0, by omega⟩ : Fin n)) (j := ⟨1, by omega⟩)
    (by simp [Fin.ext_iff]) (1 : K), 1, fun h => ?_⟩⟩
  have := congrArg (fun g : SpecialLinearGroup (Fin n) K => (g : Matrix (Fin n) (Fin n) K)
    ⟨0, by omega⟩ ⟨1, by omega⟩) h
  simp [transvection_coe, Fin.ext_iff] at this

/-- Let `n ≥ 3`. Then `SL_n(K)` is perfect. -/
theorem isPerfectGroup_SL {n : ℕ} (hn : 3 ≤ n) : IsPerfectGroup (SpecialLinearGroup (Fin n) K) :=
  ⟨commutator_SL_eq_top (by rw [Fintype.card_fin]; exact hn)⟩

/-- Let `n ≥ 3`. Then `SL_n(K)` is not solvable. -/
theorem not_isSolvableGroup_SL {n : ℕ} (hn : 3 ≤ n) :
    ¬ IsSolvableGroup (SpecialLinearGroup (Fin n) K) :=
  have := nontrivial_SL (K := K) (n := n) (by omega)
  SimpleGroups.not_isSolvableGroup_of_isPerfectGroup (isPerfectGroup_SL hn)

/-- Let `K` be a finite field with at least four elements. Then `SL_2(K)` is not solvable. -/
theorem not_isSolvableGroup_SL2 [Fintype K] [DecidableEq K] (hK : 4 ≤ Fintype.card K) :
    ¬ IsSolvableGroup (SpecialLinearGroup (Fin 2) K) := by
  have := nontrivial_SL (K := K) (n := 2) le_rfl
  obtain ⟨a, ha, hasq⟩ : ∃ a : K, a ≠ 0 ∧ a ^ 2 ≠ 1 := by
    by_contra hne
    simp only [not_exists, not_and, not_not] at hne
    have hsub : (Finset.univ : Finset K) ⊆ {0, 1, -1} := fun a _ => by
      by_cases h0 : a = 0
      · simp [h0]
      · have h := hne a h0
        have : (a - 1) * (a + 1) = 0 := by linear_combination h
        rcases mul_eq_zero.1 this with h1 | h1
        · simp [sub_eq_zero.1 h1]
        · simp [eq_neg_of_add_eq_zero_left h1]
    have := Finset.card_le_card hsub
    rw [Finset.card_univ] at this
    have := Finset.card_le_three (a := (0 : K)) (b := 1) (c := -1)
    omega
  exact SimpleGroups.not_isSolvableGroup_of_isPerfectGroup ⟨SL2.commutator_eq_top ha hasq⟩

/-- Let `n ≥ 2` and let `K` be a finite field. Then `SL_n(K)` is not nilpotent. -/
theorem not_isNilpotentGroup_SL [Fintype K] [DecidableEq K] {n : ℕ} (hn : 2 ≤ n) :
    ¬ IsNilpotentGroup (SpecialLinearGroup (Fin n) K) := by
  rcases Nat.lt_or_ge n 3 with h | h
  · obtain rfl : n = 2 := by omega
    rcases Nat.lt_or_ge (Fintype.card K) 4 with hK | hK
    · exact not_isNilpotentGroup_SL2_of_card_le_three (by omega)
    · exact SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup (not_isSolvableGroup_SL2 hK)
  · exact SimpleGroups.not_isNilpotentGroup_of_not_isSolvableGroup (not_isSolvableGroup_SL h)

/-- Let `SL_n(K)` be solvable. Then `GL_n(K)` is solvable: the kernel of the determinant is
`SL_n(K)`, and the image `K^×` is abelian. -/
theorem isSolvableGroup_GL_of_SL {n : ℕ} (h : IsSolvableGroup (SpecialLinearGroup (Fin n) K)) :
    IsSolvableGroup (GL (Fin n) K) := by
  have : Group.IsSolvable (SpecialLinearGroup (Fin n) K) := h
  have : Group.IsSolvable Kˣ := Group.isSolvable_of_comm mul_comm
  exact Group.isSolvable_of_ker_le_range SpecialLinearGroup.toGL GeneralLinearGroup.det
    (SpecialLinearGroup.range_toGL_eq_ker_det).ge

end General

section Torus

variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- The invertible diagonal matrix with the units `μ_i` on the diagonal. -/
def diagGL (μ : ι → Kˣ) : GL ι K :=
  ⟨diagonal fun i => (μ i : K), diagonal fun i => (((μ i)⁻¹ : Kˣ) : K),
    by rw [diagonal_mul_diagonal]; simp, by rw [diagonal_mul_diagonal]; simp⟩

/-- Conjugating the transvection `1 + c e_{ij}` by `diag(μ)` gives `1 + μ_i c μ_j^{-1} e_{ij}`. -/
theorem diagGL_conj (μ : ι → Kˣ) {i j : ι} (hij : i ≠ j) (c : K) :
    diagGL μ * GroupFamiliesMatrices.transvectionGL i j hij c * (diagGL μ)⁻¹ =
      GroupFamiliesMatrices.transvectionGL i j hij ((μ i : K) * c * (((μ j)⁻¹ : Kˣ) : K)) := by
  apply Units.ext
  show diagonal (fun k => (μ k : K)) * Matrix.transvection i j c *
      diagonal (fun k => (((μ k)⁻¹ : Kˣ) : K)) = Matrix.transvection i j _
  ext k l
  rw [mul_diagonal, diagonal_mul, GroupFamiliesMatrices.transvection_apply,
    GroupFamiliesMatrices.transvection_apply]
  by_cases hk : k = l
  · subst hk
    have : ¬ (i = k ∧ j = k) := fun h => hij (h.1.trans h.2.symm)
    simp [this]
  · obtain h | h := em (i = k ∧ j = l)
    · obtain ⟨rfl, rfl⟩ := h
      simp [hk]
    · simp [hk, h]

open Catalogue.Properties.GroupFamilies in
/-- The commutator of the transvection `1 + c e_{ij}` and `diag(μ)` is the transvection
`1 + c(1 - μ_i μ_j^{-1}) e_{ij}`. -/
theorem commutator_transvectionGL_diagGL (μ : ι → Kˣ) {i j : ι} (hij : i ≠ j) (c : K) :
    ⁅GroupFamiliesMatrices.transvectionGL i j hij c, diagGL μ⁆ =
      GroupFamiliesMatrices.transvectionGL i j hij (c * (1 - (μ i : K) * (((μ j)⁻¹ : Kˣ) : K))) := by
  have hinv : (GroupFamiliesMatrices.transvectionGL i j hij c)⁻¹ =
      GroupFamiliesMatrices.transvectionGL i j hij (-c) := Units.ext rfl
  rw [commutatorElement_def, mul_assoc, mul_assoc, ← mul_assoc (diagGL μ), hinv, diagGL_conj]
  apply Units.ext
  rw [Units.val_mul, GroupFamiliesMatrices.transvectionGL_val, GroupFamiliesMatrices.transvectionGL_val,
    GroupFamiliesMatrices.transvectionGL_val, transvection_mul_transvection_same i j hij]
  congr 1
  ring

open Catalogue.Properties.GroupFamilies in
/-- The iterated commutators of `1 + e_{ij}` and `diag(μ)` are the transvections
`1 + (1 - μ_i μ_j^{-1})^k e_{ij}`. -/
theorem iterComm_transvectionGL_diagGL (μ : ι → Kˣ) {i j : ι} (hij : i ≠ j) (k : ℕ) :
    iterComm (GroupFamiliesMatrices.transvectionGL i j hij (1 : K)) (diagGL μ) k =
      GroupFamiliesMatrices.transvectionGL i j hij ((1 - (μ i : K) * (((μ j)⁻¹ : Kˣ) : K)) ^ k) := by
  induction k with
  | zero => simp [iterComm]
  | succ k ih => rw [iterComm_succ, ih, commutator_transvectionGL_diagGL, pow_succ]

/-- The transvection `1 + c e_{ij}` is the identity only for `c = 0`. -/
theorem transvectionGL_eq_one_iff {i j : ι} (hij : i ≠ j) (c : K) :
    GroupFamiliesMatrices.transvectionGL i j hij c = 1 ↔ c = 0 := by
  constructor
  · intro h
    have := congrArg (fun g : GL ι K => (g : Matrix ι ι K) i j) h
    simpa [GroupFamiliesMatrices.transvection_apply, hij] using this
  · rintro rfl
    exact Units.ext (transvection_zero i j)

end Torus

end Catalogue.Properties.GroupFamiliesLinear
