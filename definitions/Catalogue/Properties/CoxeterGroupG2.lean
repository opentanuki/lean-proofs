import Catalogue.CoxeterGroupG2
import Catalogue.Properties.Support.CoxeterGroupsData
import Catalogue.Properties.Support.GroupFamilies
import Catalogue.Properties.Support.SimpleGroups
import Mathlib.GroupTheory.Coxeter.Length
import Catalogue.DihedralGroupAlgebras
import Mathlib.Tactic.Group

/-! The properties of the Coxeter group `W(G_2)` that the record O000725 asserts: it is solvable and supersolvable, and neither abelian, cyclic, nilpotent, simple, nor perfect; it is the dihedral group of order twelve. In Lean
`W(G_2)` is Mathlib's presented group `CoxeterMatrix.G₂.Group`. The sign `lengthParity`, which maps
every simple reflection to the generator of `ℤ/2`, rules out perfectness and, with a nontrivial
element of even length, simplicity. The images `perm` of the simple reflections as permutations of
the `6` cosets of a maximal parabolic subgroup satisfy the Coxeter relations, checked by
computation, so they define a homomorphism into `S_{6}`, which shows that two simple reflections
do not commute and that iterated commutators never reach the identity. -/

namespace Catalogue.CoxeterGroupG2

open Catalogue.Properties Catalogue.Properties.GroupFamilies Catalogue.Properties.CoxeterGroupsData
  OpenTanuki.GroupTheory

/-- The Coxeter system of `W(G_2)`. -/
abbrev cs : CoxeterSystem CoxeterMatrix.G₂ CoxeterGroupG2 := CoxeterMatrix.G₂.toCoxeterSystem

/-- The simple reflections `s_1, …, s_2` of `W(G_2)`, numbered from `0`. -/
abbrev s (i : Fin 2) : CoxeterGroupG2 := cs.simple i

/-- The permutations of the cosets of a maximal parabolic subgroup satisfy the Coxeter relations of
type `G_2`, checked by computation. -/
theorem isLiftable : CoxeterMatrix.G₂.IsLiftable g2 := by
  intro i j
  revert i j
  decide +kernel

/-- The homomorphism from `W(G_2)` to `S_{6}` that maps each simple reflection to its permutation of
the cosets of a maximal parabolic subgroup. -/
def perm : CoxeterGroupG2 →* Equiv.Perm (Fin 6) := cs.lift ⟨g2, isLiftable⟩

/-- The image of the simple reflection `s_i` is its permutation of the cosets. -/
theorem perm_s (i : Fin 2) : perm (s i) = g2 i := cs.lift_apply_simple isLiftable i

/-- The simple reflections `s_1` and `s_2` do not commute, since their permutations do not
commute. -/
theorem s_mul_ne : s 0 * s 1 ≠ s 1 * s 0 := fun h => by
  have := congrArg perm h
  rw [map_mul, map_mul, perm_s, perm_s] at this
  revert this
  decide +kernel

/-- The group `W(G_2)` is not abelian, since the simple reflections `s_1` and `s_2` do not
commute. -/
theorem not_isCommutative : ¬ IsCommutative CoxeterGroupG2 := not_isCommutative_of_mul_ne s_mul_ne

/-- The group `W(G_2)` is not cyclic. -/
theorem not_isCyclicGroup : ¬ IsCyclicGroup CoxeterGroupG2 :=
  not_isCyclicGroup_of_not_isCommutative not_isCommutative

/-- The group `W(G_2)` is not perfect, since the sign maps it onto `ℤ/2`. -/
theorem not_isPerfectGroup : ¬ IsPerfectGroup CoxeterGroupG2 :=
  not_isPerfectGroup_of_hom cs.lengthParity mul_comm (g := s 0) (by
    rw [CoxeterSystem.lengthParity_simple]; decide)

/-- The group `W(G_2)` is not simple: the kernel of the sign is a proper normal subgroup that contains
the element `s_1 s_2 ≠ 1`. -/
theorem not_isSimpleGroup : ¬ IsSimpleGroup CoxeterGroupG2 := by
  refine not_isSimpleGroup_of_hom cs.lengthParity (g := s 0 * s 1) (g' := s 0) (fun h => ?_) ?_ ?_
  · have := congrArg perm h
    rw [map_mul, perm_s, perm_s, map_one] at this
    revert this
    decide +kernel
  · rw [map_mul, CoxeterSystem.lengthParity_simple, CoxeterSystem.lengthParity_simple]; decide
  · rw [CoxeterSystem.lengthParity_simple]; decide

/-- The group `W(G_2)` is not nilpotent: for `g ≔ (s_1s_2) ^ 2` and `h ≔ s_1`, the images of the iterated
commutators `[g, h, …, h]` in `S_{6}` repeat with period two without reaching the identity, checked
by computation. -/
theorem not_isNilpotentGroup : ¬ IsNilpotentGroup CoxeterGroupG2 := by
  have hper := iterComm_ne_one_of_periodic (G := Equiv.Perm (Fin 6))
    (g := perm ((s 0 * s 1) ^ 2)) (h := perm (s 0)) (m := 2) two_pos
    (by simp only [map_mul, map_pow, perm_s]; decide +kernel)
    (by simp only [map_mul, map_pow, perm_s]; decide +kernel)
  refine not_isNilpotentGroup_of_iterComm (g := (s 0 * s 1) ^ 2) (h := s 0) fun k hk => ?_
  have := iterComm_map perm ((s 0 * s 1) ^ 2) (s 0) k
  rw [hk, map_one] at this
  exact hper k this

/-! ### `W(G_2)` is the dihedral group of order twelve -/

/-- The rotation `c ≔ s_1 s_2` of `W(G_2)`. -/
abbrev c : CoxeterGroupG2 := s 0 * s 1

/-- The relation `(s_1 s_2)^6 = 1`. -/
theorem c_pow_six : c ^ 6 = 1 := cs.simple_mul_simple_pow 0 1

/-- The simple reflections are involutions. -/
theorem s_mul_self (i : Fin 2) : s i * s i = 1 := cs.simple_mul_simple_self i

/-- The simple reflections are their own inverses. -/
theorem s_inv (i : Fin 2) : (s i)⁻¹ = s i := cs.inv_simple i

/-- Conjugating `c` by `s_1` gives `c⁻¹`, so `s_1 c^k = c^{-k} s_1`. -/
theorem s0_mul_zpow (k : ℤ) : s 0 * c ^ k = c ^ (-k) * s 0 := by
  have h : s 0 * c * (s 0)⁻¹ = c⁻¹ := by
    rw [s_inv, mul_inv_rev, s_inv, s_inv]
    simp only [← mul_assoc, s_mul_self, one_mul]
  have hk : s 0 * c ^ k * (s 0)⁻¹ = c ^ (-k) := by rw [← conj_zpow, h, inv_zpow']
  calc s 0 * c ^ k = s 0 * c ^ k * (s 0)⁻¹ * s 0 := by group
    _ = c ^ (-k) * s 0 := by rw [hk]

/-- Every element of `W(G_2)` is `c^k` or `c^k s_1` for an integer `k`. -/
theorem dichotomy (w : CoxeterGroupG2) : (∃ k : ℤ, w = c ^ k) ∨ ∃ k : ℤ, w = c ^ k * s 0 := by
  refine cs.simple_induction_right (p := fun w => (∃ k : ℤ, w = c ^ k) ∨ ∃ k : ℤ, w = c ^ k * s 0) w
    (Or.inl ⟨0, by simp⟩) fun w i hw => ?_
  have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi with rfl | rfl
  · rcases hw with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · exact Or.inr ⟨k, rfl⟩
    · exact Or.inl ⟨k, by rw [mul_assoc, s_mul_self, mul_one]⟩
  · rcases hw with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine Or.inr ⟨k - 1, ?_⟩
      have h1 : s 1 = s 0 * c := by
        rw [← mul_assoc, s_mul_self, one_mul]
      have h2 : s 0 * c = c ^ (-1 : ℤ) * s 0 := by
        rw [← zpow_one c, s0_mul_zpow, zpow_one]
      show c ^ k * cs.simple 1 = c ^ (k - 1) * s 0
      rw [show cs.simple 1 = s 1 from rfl, h1, h2, ← mul_assoc, ← zpow_add, ← sub_eq_add_neg]
    · refine Or.inl ⟨k + 1, ?_⟩
      show c ^ k * s 0 * cs.simple 1 = c ^ (k + 1)
      rw [zpow_add_one, mul_assoc]

/-- The cyclic subgroup `⟨c⟩` of `W(G_2)` is normal. -/
instance zpowers_c_normal : (Subgroup.zpowers c).Normal := by
  refine ⟨fun n hn g => ?_⟩
  obtain ⟨m, rfl⟩ := hn
  simp only
  rcases dichotomy g with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨m, by simp only; group⟩
  · refine ⟨-m, ?_⟩
    simp only
    rw [mul_inv_rev, cs.inv_simple, mul_assoc, mul_assoc, ← mul_assoc (s 0), s0_mul_zpow m,
      mul_assoc, ← mul_assoc (s 0) (s 0), cs.simple_mul_simple_self, one_mul]
    group

/-- The quotient of `W(G_2)` by `⟨c⟩` is cyclic, generated by the image of `s_1`. -/
instance zpowers_c_quotient_isCyclic : IsCyclic (CoxeterGroupG2 ⧸ Subgroup.zpowers c) := by
  refine isCyclic_quotient_of_forall _ (s 0) fun x => ?_
  rcases dichotomy x with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨0, by simp⟩
  · refine ⟨1, ⟨-k, ?_⟩⟩
    simp only [zpow_one, cs.inv_simple]
    rw [← mul_assoc, s0_mul_zpow k, mul_assoc, cs.simple_mul_simple_self, mul_one]

/-- The group `W(G_2)` is supersolvable: the cyclic normal subgroup `⟨s_1 s_2⟩` has a cyclic
quotient. -/
theorem isSupersolvableGroup : IsSupersolvableGroup CoxeterGroupG2 :=
  isSupersolvableGroup_of_cyclic_normal_cyclic_quotient (Subgroup.zpowers c)

/-- The group `W(G_2)` is solvable. -/
theorem isSolvableGroup : IsSolvableGroup CoxeterGroupG2 :=
  IsSupersolvableGroup.isSolvableGroup isSupersolvableGroup

/-- The reflections `sr 0` and `sr 1` of the dihedral group `D_6` satisfy the Coxeter relations of type
`G_2`, checked by computation. -/
theorem dihedral_isLiftable :
    CoxeterMatrix.G₂.IsLiftable ![DihedralGroup.sr (0 : ZMod 6), DihedralGroup.sr 1] := by
  intro i j
  revert i j
  decide

/-- The homomorphism from `W(G_2)` to the dihedral group `D_6` of order twelve with `s_1 ↦ sr 0` and
`s_2 ↦ sr 1`. -/
def toDihedral : CoxeterGroupG2 →* DihedralGroup 6 := cs.lift ⟨_, dihedral_isLiftable⟩

/-- The image of `c^k` is the rotation `r k`. -/
theorem toDihedral_c_zpow (k : ℤ) : toDihedral (c ^ k) = DihedralGroup.r k := by
  rw [map_zpow, map_mul, toDihedral, cs.lift_apply_simple, cs.lift_apply_simple]
  simp [DihedralGroup.sr_mul_sr]

/-- The homomorphism from `W(G_2)` to `D_6` is bijective. -/
theorem toDihedral_bijective : Function.Bijective toDihedral := by
  have hs0 : toDihedral (s 0) = DihedralGroup.sr 0 := cs.lift_apply_simple _ 0
  refine ⟨(injective_iff_map_eq_one _).2 fun w hw => ?_, fun x => ?_⟩
  · rcases dichotomy w with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [toDihedral_c_zpow, ← DihedralGroup.r_zero, DihedralGroup.r.injEq,
        ZMod.intCast_zmod_eq_zero_iff_dvd] at hw
      obtain ⟨m, rfl⟩ := hw
      rw [zpow_mul, zpow_natCast, c_pow_six, one_zpow]
    · rw [map_mul, toDihedral_c_zpow, hs0, DihedralGroup.r_mul_sr, DihedralGroup.one_def] at hw
      exact absurd hw (by intro h; cases h)
  · rcases x with j | j
    · exact ⟨c ^ (j.val : ℤ), by rw [toDihedral_c_zpow]; simp⟩
    · exact ⟨c ^ (-(j.val : ℤ)) * s 0, by
        rw [map_mul, toDihedral_c_zpow, hs0, DihedralGroup.r_mul_sr]; simp⟩

/-- The Coxeter group `W(G_2)` is the dihedral group `D_6` of order twelve. -/
noncomputable def dihedralEquiv : CoxeterGroupG2 ≃* DihedralGroup 6 :=
  MulEquiv.ofBijective toDihedral toDihedral_bijective

/-- Let `R` be a commutative ring. Then the dihedral group algebra `R[D_6]` of record O000358 is the
group algebra of the Coxeter group `W(G_2)` of record O000725. -/
theorem dihedralGroupAlgebras_algebraOf (R : Type*) [CommRing R] :
    Nonempty (DihedralGroupAlgebras 6 R ≃ₐ[R] MonoidAlgebra R CoxeterGroupG2) :=
  ⟨MonoidAlgebra.domCongr R R dihedralEquiv.symm⟩

end Catalogue.CoxeterGroupG2
