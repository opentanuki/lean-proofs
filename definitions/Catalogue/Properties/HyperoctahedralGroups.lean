import Catalogue.HyperoctahedralGroups
import Catalogue.Properties.CoxeterGroupsOfTypeD
import Catalogue.Properties.CyclicGroups

/-! The properties of the hyperoctahedral groups `W(B_n) = C_2 ≀ S_n` of order `2^n n!`, for `n ≥ 1`,
that the record O000719 asserts: `W(B_n)` is abelian, cyclic, and simple exactly when `n = 1`,
nilpotent and supersolvable exactly when `n ≤ 2`, solvable exactly when `n ≤ 4`, and not perfect.
In Lean `W(B_n)` is the wreath product `C_2 ≀ S_n`, so the statements for large `n` are those of the
wreath products, the failure of supersolvability at `n = 3` comes from the subgroup `W(D_3)`, and
the product of the signs `(ε; σ) ↦ ε_1 ⋯ ε_n` maps it onto `C_2`. -/

namespace Catalogue.HyperoctahedralGroups

open Catalogue.Properties Catalogue.Properties.GroupFamilies Equiv SemidirectProduct

variable (n : ℕ)

/-- The group `W(B_n)` has order `2^n n!`. -/
theorem natCard : Nat.card (HyperoctahedralGroups n) = 2 ^ n * n.factorial := by
  rw [HyperoctahedralGroups, WreathProduct.natCard, CyclicGroups.natCard]

/-- The group `W(B_1)` of order two is abelian. -/
theorem isCommutative_one : IsCommutative (HyperoctahedralGroups 1) :=
  isCommutative_of_comm (by decide)

/-- Let `n ≥ 2`. Then the sign change `ε` of the first coordinate does not commute with the
transposition `(1 2)`. -/
theorem mul_ne (hn : 2 ≤ n) :
    (inl (Pi.mulSingle ⟨0, by omega⟩ CoxeterGroupsOfTypeD.s) : HyperoctahedralGroups n) *
        inr (swap ⟨0, by omega⟩ ⟨1, by omega⟩) ≠
      inr (swap ⟨0, by omega⟩ ⟨1, by omega⟩) * inl (Pi.mulSingle ⟨0, by omega⟩ CoxeterGroupsOfTypeD.s) := by
  intro h
  have := congrArg (fun x : HyperoctahedralGroups n => x.left ⟨0, by omega⟩) h
  simp only [SemidirectProduct.mul_left, left_inl, left_inr, right_inl, right_inr, one_mul, mul_one,
    map_one, CoxeterGroupsOfTypeD.arrow_apply, Pi.one_apply, Pi.mul_apply] at this
  simp [Perm.inv_def, swap_apply_left] at this

/-- Let `n ≥ 2`. Then `W(B_n)` is not abelian. -/
theorem not_isCommutative (hn : 2 ≤ n) : ¬ IsCommutative (HyperoctahedralGroups n) :=
  not_isCommutative_of_mul_ne (mul_ne n hn)

/-- The group `W(B_1)` of order two is cyclic. -/
theorem isCyclicGroup_one : IsCyclicGroup (HyperoctahedralGroups 1) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  isCyclic_of_prime_card (p := 2) (by rw [natCard]; rfl)

/-- Let `n ≥ 2`. Then `W(B_n)` is not cyclic. -/
theorem not_isCyclicGroup (hn : 2 ≤ n) : ¬ IsCyclicGroup (HyperoctahedralGroups n) :=
  not_isCyclicGroup_of_not_isCommutative (not_isCommutative n hn)

/-- Let `n ≤ 2`. Then `W(B_n)`, of order `2` or `8`, is a `2`-group. -/
theorem isPGroup (hn : n ≤ 2) : IsPGroup 2 (HyperoctahedralGroups n) := by
  interval_cases n
  · exact IsPGroup.of_card (n := 0) (by rw [natCard]; rfl)
  · exact IsPGroup.of_card (n := 1) (by rw [natCard]; rfl)
  · exact IsPGroup.of_card (n := 3) (by rw [natCard]; rfl)

/-- Let `1 ≤ n ≤ 2`. Then `W(B_n)` is nilpotent, since it is a finite `2`-group. -/
theorem isNilpotentGroup (_hn1 : 1 ≤ n) (hn : n ≤ 2) : IsNilpotentGroup (HyperoctahedralGroups n) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  isNilpotentGroup_of_isPGroup (isPGroup n hn)

/-- Let `n ≥ 3`. Then `W(B_n)` is not nilpotent, since it maps onto `S_n`. -/
theorem not_isNilpotentGroup (hn : 3 ≤ n) : ¬ IsNilpotentGroup (HyperoctahedralGroups n) :=
  WreathProduct.not_isNilpotentGroup _ n hn

/-- Let `1 ≤ n ≤ 2`. Then `W(B_n)` is supersolvable, since it is a finite `2`-group. -/
theorem isSupersolvableGroup (_hn1 : 1 ≤ n) (hn : n ≤ 2) : IsSupersolvableGroup (HyperoctahedralGroups n) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  isSupersolvableGroup_of_isPGroup (isPGroup n hn)

/-- Let `n ≥ 3`. Then `W(B_n)` is not supersolvable: for `n = 3` it contains `W(D_3)`, which is not
supersolvable, and for `n ≥ 4` it maps onto `S_n`. -/
theorem not_isSupersolvableGroup (hn : 3 ≤ n) : ¬ IsSupersolvableGroup (HyperoctahedralGroups n) := by
  rcases Nat.lt_or_ge n 4 with h | h
  · obtain rfl : n = 3 := by omega
    exact fun hs => CoxeterGroupsOfTypeD.not_isSupersolvableGroup_three
      (IsSupersolvableGroup.of_injective (CoxeterGroupsOfTypeD.evenSigns 3).subtype
        Subtype.val_injective hs)
  · exact WreathProduct.not_isSupersolvableGroup _ n h

/-- Let `1 ≤ n ≤ 4`. Then `W(B_n)` is solvable. -/
theorem isSolvableGroup (hn1 : 1 ≤ n) (hn : n ≤ 4) : IsSolvableGroup (HyperoctahedralGroups n) :=
  WreathProduct.isSolvableGroup _ n (isSolvableGroup_of_comm mul_comm) hn1 hn

/-- Let `n ≥ 5`. Then `W(B_n)` is not solvable. -/
theorem not_isSolvableGroup (hn : 5 ≤ n) : ¬ IsSolvableGroup (HyperoctahedralGroups n) :=
  WreathProduct.not_isSolvableGroup _ n hn

/-- The group `W(B_1)` of order two is simple. -/
theorem isSimpleGroup_one : IsSimpleGroup (HyperoctahedralGroups 1) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  isSimpleGroup_of_prime_card (p := 2) (by rw [natCard]; rfl)

/-- Let `n ≥ 2`. Then `W(B_n)` is not simple: the base group `C_2^n`, the kernel of the projection
onto `S_n`, is a proper nontrivial normal subgroup. -/
theorem not_isSimpleGroup (hn : 2 ≤ n) : ¬ IsSimpleGroup (HyperoctahedralGroups n) := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  refine not_isSimpleGroup_of_hom (WreathProduct.proj (CyclicGroups 2) n)
    (g := inl (Pi.mulSingle ⟨0, by omega⟩ CoxeterGroupsOfTypeD.s))
    (g' := inr (swap ⟨0, by omega⟩ ⟨1, by omega⟩)) (fun h => ?_) (rightHom_inl _) ?_
  · have := congrArg (fun x : HyperoctahedralGroups n => x.left ⟨0, by omega⟩) h
    simp at this
  · rw [WreathProduct.proj, rightHom_inr]
    intro h
    have := congrArg (fun σ : Perm (Fin n) => σ ⟨0, by omega⟩) h
    simp at this

/-- Let `n ≥ 1`. Then `W(B_n)` is not perfect, since the product of the signs maps it onto `C_2`. -/
theorem not_isPerfectGroup (hn : 1 ≤ n) : ¬ IsPerfectGroup (HyperoctahedralGroups n) :=
  not_isPerfectGroup_of_hom (WreathProduct.prodHom (CyclicGroups 2) n) mul_comm
    (g := inl (Pi.mulSingle ⟨0, by omega⟩ CoxeterGroupsOfTypeD.s)) (by
      simp only [WreathProduct.prodHom, MonoidHom.coe_mk, OneHom.coe_mk, left_inl,
        Finset.prod_pi_mulSingle', Finset.mem_univ, ite_true]
      decide)

end Catalogue.HyperoctahedralGroups
