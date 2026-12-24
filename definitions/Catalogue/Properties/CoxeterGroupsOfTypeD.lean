import Catalogue.CoxeterGroupsOfTypeD
import Catalogue.Properties.WreathProducts

/-! The properties of the Coxeter groups `W(D_n)` of order `2^{n-1} n!`, for `n ≥ 2`, that the record
O000720 asserts: `W(D_n)` is abelian, nilpotent, and supersolvable exactly when `n = 2`, solvable
exactly when `n ≤ 4`, and never cyclic, simple, or perfect. In Lean `W(D_n)` is the subgroup of
`W(B_n) = C_2 ≀ S_n` of the signed permutations `(ε; σ)` with `ε_1 ⋯ ε_n = 1`. The projection
`(ε; σ) ↦ σ` maps it onto `S_n`, with kernel the even sign vectors; the statements for `n = 2` and
for the failure of supersolvability at `n = 3` are checked by computation. -/

namespace Catalogue.CoxeterGroupsOfTypeD

open Catalogue.Properties Catalogue.Properties.GroupFamilies Equiv SemidirectProduct

variable (n : ℕ)

/-- The projection `(ε; σ) ↦ σ` of `W(D_n)` into `S_n`. -/
abbrev proj : CoxeterGroupsOfTypeD n →* Perm (Fin n) :=
  (WreathProduct.proj (CyclicGroups 2) n).comp (evenSigns n).subtype

/-- The permutation `(1; σ)` without sign changes lies in `W(D_n)`. -/
theorem inr_mem (σ : Perm (Fin n)) : (inr σ : HyperoctahedralGroups n) ∈ evenSigns n := by
  show ∏ i, (inr σ : HyperoctahedralGroups n).left i = 1
  simp

/-- The projection of `W(D_n)` onto `S_n` is surjective. -/
theorem proj_surjective : Function.Surjective (proj n) := fun σ =>
  ⟨⟨inr σ, inr_mem n σ⟩, by
    show rightHom (inr σ : HyperoctahedralGroups n) = σ
    exact rightHom_inr σ⟩

/-- Let `n ≥ 3`. Then `W(D_n)` is not abelian, since it maps onto `S_n`. -/
theorem not_isCommutative (hn : 3 ≤ n) : ¬ IsCommutative (CoxeterGroupsOfTypeD n) := fun h =>
  SymmetricGroups.not_isCommutative n hn (isCommutative_of_comm fun a b => by
    obtain ⟨x, rfl⟩ := proj_surjective n a
    obtain ⟨y, rfl⟩ := proj_surjective n b
    rw [← map_mul, ← map_mul, IsCommutative.comm h x y])

/-- The group `W(D_2)` of order four is abelian, checked by computation. -/
theorem isCommutative_two : IsCommutative (CoxeterGroupsOfTypeD 2) :=
  isCommutative_of_comm (by decide)

/-- The group `W(D_2)` is not cyclic: its four elements satisfy `x^2 = 1`, checked by computation. -/
theorem not_isCyclicGroup_two : ¬ IsCyclicGroup (CoxeterGroupsOfTypeD 2) :=
  not_isCyclicGroup_of_pow_eq_one two_pos (by decide)
    (by rw [Nat.card_eq_fintype_card, show Fintype.card (CoxeterGroupsOfTypeD 2) = 4 by decide];
        norm_num)

/-- Let `n ≥ 2`. Then `W(D_n)` is not cyclic. -/
theorem not_isCyclicGroup (hn : 2 ≤ n) : ¬ IsCyclicGroup (CoxeterGroupsOfTypeD n) := by
  rcases Nat.lt_or_ge n 3 with h | h
  · obtain rfl : n = 2 := by omega
    exact not_isCyclicGroup_two
  · exact not_isCyclicGroup_of_not_isCommutative (not_isCommutative n h)

/-- The group `W(D_2)` is nilpotent. -/
theorem isNilpotentGroup_two : IsNilpotentGroup (CoxeterGroupsOfTypeD 2) :=
  isNilpotentGroup_of_comm (IsCommutative.comm isCommutative_two)

/-- Let `n ≥ 3`. Then `W(D_n)` is not nilpotent, since it maps onto `S_n`. -/
theorem not_isNilpotentGroup (hn : 3 ≤ n) : ¬ IsNilpotentGroup (CoxeterGroupsOfTypeD n) := fun h =>
  SymmetricGroups.not_isNilpotentGroup n hn (IsNilpotentGroup.of_surjective _ (proj_surjective n) h)

/-- The group `W(D_2)` is supersolvable. -/
theorem isSupersolvableGroup_two : IsSupersolvableGroup (CoxeterGroupsOfTypeD 2) :=
  isSupersolvableGroup_of_comm_of_fintype (IsCommutative.comm isCommutative_two)

/-- The group `W(D_3)` is not supersolvable: every element `g ≠ 1` has a conjugate that is not a power
of `g`, checked by computation, so `W(D_3)` has no nontrivial cyclic normal subgroup. -/
theorem not_isSupersolvableGroup_three : ¬ IsSupersolvableGroup (CoxeterGroupsOfTypeD 3) :=
  have : Nontrivial (CoxeterGroupsOfTypeD 3) := Fintype.one_lt_card_iff_nontrivial.1 (by decide)
  not_isSupersolvableGroup_of_forall (by decide +kernel)

/-- Let `n ≥ 3`. Then `W(D_n)` is not supersolvable: for `n = 3` by computation, and for `n ≥ 4`
since it maps onto `S_n`. -/
theorem not_isSupersolvableGroup (hn : 3 ≤ n) : ¬ IsSupersolvableGroup (CoxeterGroupsOfTypeD n) := by
  rcases Nat.lt_or_ge n 4 with h | h
  · obtain rfl : n = 3 := by omega
    exact not_isSupersolvableGroup_three
  · exact fun hs => SymmetricGroups.not_isSupersolvableGroup n h
      (IsSupersolvableGroup.of_surjective _ (proj_surjective n) hs)

/-- Let `2 ≤ n ≤ 4`. Then `W(D_n)` is solvable, as a subgroup of the solvable group `W(B_n)`. -/
theorem isSolvableGroup (hn2 : 2 ≤ n) (hn : n ≤ 4) : IsSolvableGroup (CoxeterGroupsOfTypeD n) :=
  IsSolvableGroup.of_injective (evenSigns n).subtype Subtype.val_injective
    (WreathProduct.isSolvableGroup _ n (isSolvableGroup_of_comm mul_comm) (by omega) hn)

/-- Let `n ≥ 5`. Then `W(D_n)` is not solvable, since it maps onto `S_n`. -/
theorem not_isSolvableGroup (hn : 5 ≤ n) : ¬ IsSolvableGroup (CoxeterGroupsOfTypeD n) := fun h =>
  SymmetricGroups.not_isSolvableGroup n hn (IsSolvableGroup.of_surjective _ (proj_surjective n) h)

/-- The sign change `s` of `C_2`, the element `ofAdd 1` of `Multiplicative (Fin 2)`. -/
abbrev s : CyclicGroups 2 := Multiplicative.ofAdd 1

/-- Let `n ≥ 2`. Then `W(D_n)` is not simple: the kernel of the projection onto `S_n` is a proper
normal subgroup that contains the sign change of the first two coordinates. -/
theorem not_isSimpleGroup (hn : 2 ≤ n) : ¬ IsSimpleGroup (CoxeterGroupsOfTypeD n) := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  let ε : Fin n → CyclicGroups 2 := Pi.mulSingle ⟨0, by omega⟩ s * Pi.mulSingle ⟨1, by omega⟩ s
  have hε : (inl ε : HyperoctahedralGroups n) ∈ evenSigns n := by
    show ∏ i, ε i = 1
    simp only [ε, Pi.mul_apply, Finset.prod_mul_distrib, Finset.prod_pi_mulSingle', Finset.mem_univ,
      ite_true]
    decide
  refine not_isSimpleGroup_of_hom (proj n) (g := ⟨inl ε, hε⟩)
    (g' := ⟨inr (swap ⟨0, by omega⟩ ⟨1, by omega⟩), inr_mem n _⟩) (fun h => ?_) ?_ ?_
  · have := congrArg (fun x : CoxeterGroupsOfTypeD n => x.1.left ⟨0, by omega⟩) h
    simp [ε, h01] at this
  · show rightHom (inl ε : HyperoctahedralGroups n) = 1
    exact rightHom_inl ε
  · show rightHom (inr (swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩) : HyperoctahedralGroups n) ≠ 1
    rw [rightHom_inr]
    intro h
    have := congrArg (fun σ : Perm (Fin n) => σ ⟨0, by omega⟩) h
    simp at this

/-- Let `n ≥ 2`. Then `W(D_n)` is not perfect, since the sign of the permutation maps it onto
`{±1}`. -/
theorem not_isPerfectGroup (hn : 2 ≤ n) : ¬ IsPerfectGroup (CoxeterGroupsOfTypeD n) :=
  not_isPerfectGroup_of_hom (Perm.sign.comp (proj n)) SymmetricGroups.units_int_comm
    (g := ⟨inr (swap ⟨0, by omega⟩ ⟨1, by omega⟩), inr_mem n _⟩) (by
      show Perm.sign (rightHom (inr (swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩) :
        HyperoctahedralGroups n)) ≠ 1
      rw [rightHom_inr]
      exact SymmetricGroups.sign_swap01 n hn)

end Catalogue.CoxeterGroupsOfTypeD
