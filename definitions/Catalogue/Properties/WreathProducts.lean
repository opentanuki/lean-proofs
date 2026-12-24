import Catalogue.WreathProductGroupAlgebras
import Catalogue.Properties.SymmetricGroups

/-! The properties of the wreath products `G ≀ S_n ≔ G^n ⋊ S_n` that the record O000718 asserts: the
group is solvable when `n ≤ 4` and `G` is solvable, not solvable when `n ≥ 5`, not abelian when
`n ≥ 3`, not perfect when `n ≥ 2`, and not simple when `n ≥ 3`. In Lean `G ≀ S_n` is
`Catalogue.WreathProduct G n`, Mathlib's semidirect product. Its projection `proj` onto `S_n` is a
surjective homomorphism with kernel the base group `G^n`, and its composite `signHom` with the sign
maps it onto `{±1}`; for an abelian group `G` the product `prodHom` of the coordinates
`(g; σ) ↦ g_1 ⋯ g_n` is a homomorphism onto `G`. These statements hold for every group `G`. -/

namespace Catalogue.WreathProduct

open Catalogue.Properties Catalogue.Properties.GroupFamilies Equiv SemidirectProduct

variable (G : Type*) [Group G] (n : ℕ)

/-- The projection `(g; σ) ↦ σ` of `G ≀ S_n` onto `S_n`. -/
abbrev proj : WreathProduct G n →* Perm (Fin n) := rightHom

/-- The projection onto `S_n` is surjective. -/
theorem proj_surjective : Function.Surjective (proj G n) := rightHom_surjective

/-- The sign `(g; σ) ↦ sgn σ` of `G ≀ S_n`, a homomorphism onto `{±1}`. -/
abbrev signHom : WreathProduct G n →* ℤˣ := Perm.sign.comp (proj G n)

/-- Let `G` be a finite solvable group and `1 ≤ n ≤ 4`. Then `G ≀ S_n` is solvable: the base group `G^n` is solvable
and the quotient `S_n` is solvable. -/
theorem isSolvableGroup [Finite G] (hG : IsSolvableGroup G) (hn1 : 1 ≤ n) (hn : n ≤ 4) :
    IsSolvableGroup (WreathProduct G n) := by
  have : Group.IsSolvable (Fin n → G) := isSolvableGroup_pi hG
  have : Group.IsSolvable (Perm (Fin n)) := SymmetricGroups.isSolvableGroup n hn1 hn
  exact Group.isSolvable_of_ker_le_range inl (proj G n) (range_inl_eq_ker_rightHom).ge

/-- Let `G` be a finite group and `n ≥ 5`. Then `G ≀ S_n` is not solvable, since it maps onto `S_n`. -/
theorem not_isSolvableGroup [Finite G] (hn : 5 ≤ n) : ¬ IsSolvableGroup (WreathProduct G n) := fun h =>
  SymmetricGroups.not_isSolvableGroup n hn (IsSolvableGroup.of_surjective _ (proj_surjective G n) h)

/-- Let `G` be a finite group and `n ≥ 3`. Then `G ≀ S_n` is not abelian, since it maps onto `S_n`. -/
theorem not_isCommutative [Finite G] (hn : 3 ≤ n) : ¬ IsCommutative (WreathProduct G n) := fun h =>
  SymmetricGroups.not_isCommutative n hn (isCommutative_of_comm fun a b => by
    obtain ⟨x, rfl⟩ := proj_surjective G n a
    obtain ⟨y, rfl⟩ := proj_surjective G n b
    rw [← map_mul, ← map_mul, IsCommutative.comm h x y])

/-- Let `G` be a finite group and `n ≥ 3`. Then `G ≀ S_n` is not nilpotent, since it maps onto `S_n`. -/
theorem not_isNilpotentGroup [Finite G] (hn : 3 ≤ n) : ¬ IsNilpotentGroup (WreathProduct G n) := fun h =>
  SymmetricGroups.not_isNilpotentGroup n hn (IsNilpotentGroup.of_surjective _ (proj_surjective G n) h)

/-- Let `G` be a finite group and `n ≥ 4`. Then `G ≀ S_n` is not supersolvable, since it maps onto `S_n`. -/
theorem not_isSupersolvableGroup [Finite G] (hn : 4 ≤ n) : ¬ IsSupersolvableGroup (WreathProduct G n) :=
  fun h => SymmetricGroups.not_isSupersolvableGroup n hn
    (IsSupersolvableGroup.of_surjective _ (proj_surjective G n) h)

/-- Let `G` be a finite group and `n ≥ 2`. Then `G ≀ S_n` is not perfect, since the sign maps it onto `{±1}`. -/
theorem not_isPerfectGroup [Finite G] (hn : 2 ≤ n) : ¬ IsPerfectGroup (WreathProduct G n) :=
  not_isPerfectGroup_of_hom (signHom G n) SymmetricGroups.units_int_comm
    (g := inr (swap ⟨0, by omega⟩ ⟨1, by omega⟩)) (by
      simp only [signHom, MonoidHom.comp_apply, rightHom_inr]
      exact SymmetricGroups.sign_swap01 n hn)

/-- Let `G` be a finite group and `n ≥ 3`. Then `G ≀ S_n` is not simple: the kernel of the sign is a proper normal subgroup that
contains `(1; c) ≠ 1` for the `3`-cycle `c ≔ (1 2)(2 3)`. -/
theorem not_isSimpleGroup [Finite G] (hn : 3 ≤ n) : ¬ IsSimpleGroup (WreathProduct G n) := by
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  have h12 : (⟨1, by omega⟩ : Fin n) ≠ ⟨2, by omega⟩ := by simp [Fin.ext_iff]
  refine not_isSimpleGroup_of_hom (signHom G n)
    (g := inr (swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩ * swap ⟨1, by omega⟩ ⟨2, by omega⟩))
    (g' := inr (swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩)) (fun h => ?_) ?_ ?_
  · have := congrArg (fun x : WreathProduct G n => x.right ⟨0, by omega⟩) h
    simp [Perm.mul_apply, swap_apply_of_ne_of_ne, Fin.ext_iff] at this
  · simp only [signHom, MonoidHom.comp_apply, rightHom_inr]
    rw [map_mul, Perm.sign_swap h01, Perm.sign_swap h12]; decide
  · simp only [signHom, MonoidHom.comp_apply, rightHom_inr]
    exact SymmetricGroups.sign_swap01 n (by omega)

/-- Let `G` be finite. Then `G ≀ S_n` has order `|G|^n n!`. -/
theorem natCard [Fintype G] : Nat.card (WreathProduct G n) = Nat.card G ^ n * n.factorial := by
  rw [Nat.card_congr SemidirectProduct.equivProd, Nat.card_prod, Nat.card_fun, Nat.card_fin,
    SymmetricGroups.natCard]

/-- For an abelian group `G`, the product of the coordinates `(g; σ) ↦ g_1 ⋯ g_n`, a homomorphism
onto `G`. -/
def prodHom (G : Type*) [CommGroup G] (n : ℕ) : WreathProduct G n →* G where
  toFun w := ∏ i, w.left i
  map_one' := by simp
  map_mul' v w := by
    simp only [SemidirectProduct.mul_left, Pi.mul_apply, Finset.prod_mul_distrib]
    congr 1
    exact Equiv.prod_comp (v.right⁻¹) (fun i => w.left i)

end Catalogue.WreathProduct
