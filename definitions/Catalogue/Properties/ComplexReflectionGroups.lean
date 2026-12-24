import Catalogue.ComplexReflectionGroups
import Catalogue.Properties.WreathProducts
import Catalogue.Properties.CyclicGroups

/-! The properties of the complex reflection groups `G(m, p, n)`, for a divisor `p` of `m`, that the
record O000728 asserts: `G(m, p, 1)` is abelian and cyclic, `G(m, p, n)` is not abelian for `n ≥ 3`,
solvable exactly when `n ≤ 4`, and not perfect for `n ≥ 2`. In Lean `G(m, p, n)` is the subgroup of
the wreath product `C_m ≀ S_n` of the pairs `(a; σ)` with `a_1 + ⋯ + a_n ≡ 0 (mod p)`. It contains the
permutations `(0; σ)`, so the projection `(a; σ) ↦ σ` maps it onto `S_n`. -/

namespace Catalogue.ComplexReflectionGroups

open Catalogue.Properties Catalogue.Properties.GroupFamilies Equiv SemidirectProduct

variable (m p n : ℕ) [NeZero m] [Fact (p ∣ m)]

/-- The projection `(a; σ) ↦ σ` of `G(m, p, n)` into `S_n`. -/
abbrev proj : ComplexReflectionGroups m p n →* Perm (Fin n) :=
  (WreathProduct.proj (CyclicGroups m) n).comp (subgroup m p n).subtype

/-- The permutation `(0; σ)` lies in `G(m, p, n)`. -/
theorem inr_mem (σ : Perm (Fin n)) : (inr σ : WreathProduct (CyclicGroups m) n) ∈ subgroup m p n := by
  show exponentSum m p n (inr σ) = 0
  simp [exponentSum]

/-- The projection of `G(m, p, n)` onto `S_n` is surjective. -/
theorem proj_surjective : Function.Surjective (proj m p n) := fun σ =>
  ⟨⟨inr σ, inr_mem m p n σ⟩, by
    show rightHom (inr σ : WreathProduct (CyclicGroups m) n) = σ
    exact rightHom_inr σ⟩

/-- The group `G(m, p, 1)` is abelian: its elements are the pairs `(a; 1)`, multiplied by
`(a; 1)(b; 1) = (ab; 1)`. -/
theorem isCommutative_one : IsCommutative (ComplexReflectionGroups m p 1) := by
  refine isCommutative_of_comm fun x y => Subtype.ext ?_
  have hx : x.1.right = 1 := Subsingleton.elim _ _
  have hy : y.1.right = 1 := Subsingleton.elim _ _
  refine SemidirectProduct.ext ?_ ?_
  · simp only [Subgroup.coe_mul, SemidirectProduct.mul_left, hx, hy, map_one, MulAut.one_apply]
    exact mul_comm _ _
  · exact Subsingleton.elim _ _

/-- The group `G(m, p, 1)` is cyclic: the map `(a; 1) ↦ a_1` embeds it into the cyclic group `C_m`. -/
theorem isCyclicGroup_one : IsCyclicGroup (ComplexReflectionGroups m p 1) := by
  have : IsCyclic (CyclicGroups m) := CyclicGroups.isCyclicGroup m
  let f : ComplexReflectionGroups m p 1 →* CyclicGroups m :=
    { toFun := fun x => x.1.left 0
      map_one' := rfl
      map_mul' := fun x y => by
        have hx : x.1.right = 1 := Subsingleton.elim _ _
        simp only [Subgroup.coe_mul, SemidirectProduct.mul_left, hx, map_one, MulAut.one_apply,
          Pi.mul_apply] }
  refine isCyclic_of_injective f fun x y h => Subtype.ext (SemidirectProduct.ext ?_ ?_)
  · funext i
    fin_cases i
    exact h
  · exact Subsingleton.elim _ _

/-- Let `n ≥ 3`. Then `G(m, p, n)` is not abelian, since it maps onto `S_n`. -/
theorem not_isCommutative (hn : 3 ≤ n) : ¬ IsCommutative (ComplexReflectionGroups m p n) := fun h =>
  SymmetricGroups.not_isCommutative n hn (isCommutative_of_comm fun a b => by
    obtain ⟨x, rfl⟩ := proj_surjective m p n a
    obtain ⟨y, rfl⟩ := proj_surjective m p n b
    rw [← map_mul, ← map_mul, IsCommutative.comm h x y])

/-- Let `1 ≤ n ≤ 4`. Then `G(m, p, n)` is solvable, as a subgroup of the solvable group `C_m ≀ S_n`. -/
theorem isSolvableGroup (hn1 : 1 ≤ n) (hn : n ≤ 4) : IsSolvableGroup (ComplexReflectionGroups m p n) :=
  IsSolvableGroup.of_injective (subgroup m p n).subtype Subtype.val_injective
    (WreathProduct.isSolvableGroup _ n (isSolvableGroup_of_comm mul_comm) hn1 hn)

/-- Let `n ≥ 5`. Then `G(m, p, n)` is not solvable, since it maps onto `S_n`. -/
theorem not_isSolvableGroup (hn : 5 ≤ n) : ¬ IsSolvableGroup (ComplexReflectionGroups m p n) :=
  fun h => SymmetricGroups.not_isSolvableGroup n hn
    (IsSolvableGroup.of_surjective _ (proj_surjective m p n) h)

/-- Let `n ≥ 2`. Then `G(m, p, n)` is not perfect, since the sign of the permutation maps it onto
`{±1}`. -/
theorem not_isPerfectGroup (hn : 2 ≤ n) : ¬ IsPerfectGroup (ComplexReflectionGroups m p n) :=
  not_isPerfectGroup_of_hom (Perm.sign.comp (proj m p n)) SymmetricGroups.units_int_comm
    (g := ⟨inr (swap ⟨0, by omega⟩ ⟨1, by omega⟩), inr_mem m p n _⟩) (by
      show Perm.sign (rightHom (inr (swap (⟨0, by omega⟩ : Fin n) ⟨1, by omega⟩) :
        WreathProduct (CyclicGroups m) n)) ≠ 1
      rw [rightHom_inr]
      exact SymmetricGroups.sign_swap01 n hn)

end Catalogue.ComplexReflectionGroups
