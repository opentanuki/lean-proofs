import Catalogue.CoxeterGroupF4
import Catalogue.Properties.Support.CoxeterGroupsData
import Catalogue.Properties.Support.GroupFamilies
import Catalogue.Properties.Support.SimpleGroups
import Mathlib.GroupTheory.Coxeter.Length

/-! The properties of the Coxeter group `W(F_4)` that the record O000724 asserts: it is neither abelian, cyclic, nilpotent, simple, nor perfect. In Lean
`W(F_4)` is Mathlib's presented group `CoxeterMatrix.F₄.Group`. The sign `lengthParity`, which maps
every simple reflection to the generator of `ℤ/2`, rules out perfectness and, with a nontrivial
element of even length, simplicity. The images `perm` of the simple reflections as permutations of
the `24` cosets of a maximal parabolic subgroup satisfy the Coxeter relations, checked by
computation, so they define a homomorphism into `S_{24}`, which shows that two simple reflections
do not commute and that iterated commutators never reach the identity. -/

namespace Catalogue.CoxeterGroupF4

open Catalogue.Properties Catalogue.Properties.GroupFamilies Catalogue.Properties.CoxeterGroupsData
  OpenTanuki.GroupTheory

/-- The Coxeter system of `W(F_4)`. -/
abbrev cs : CoxeterSystem CoxeterMatrix.F₄ CoxeterGroupF4 := CoxeterMatrix.F₄.toCoxeterSystem

/-- The simple reflections `s_1, …, s_4` of `W(F_4)`, numbered from `0`. -/
abbrev s (i : Fin 4) : CoxeterGroupF4 := cs.simple i

/-- The permutations of the cosets of a maximal parabolic subgroup satisfy the Coxeter relations of
type `F_4`, checked by computation. -/
theorem isLiftable : CoxeterMatrix.F₄.IsLiftable f4 := by
  intro i j
  revert i j
  decide +kernel

/-- The homomorphism from `W(F_4)` to `S_{24}` that maps each simple reflection to its permutation of
the cosets of a maximal parabolic subgroup. -/
def perm : CoxeterGroupF4 →* Equiv.Perm (Fin 24) := cs.lift ⟨f4, isLiftable⟩

/-- The image of the simple reflection `s_i` is its permutation of the cosets. -/
theorem perm_s (i : Fin 4) : perm (s i) = f4 i := cs.lift_apply_simple isLiftable i

/-- The simple reflections `s_1` and `s_2` do not commute, since their permutations do not
commute. -/
theorem s_mul_ne : s 0 * s 1 ≠ s 1 * s 0 := fun h => by
  have := congrArg perm h
  rw [map_mul, map_mul, perm_s, perm_s] at this
  revert this
  decide +kernel

/-- The group `W(F_4)` is not abelian, since the simple reflections `s_1` and `s_2` do not
commute. -/
theorem not_isCommutative : ¬ IsCommutative CoxeterGroupF4 := not_isCommutative_of_mul_ne s_mul_ne

/-- The group `W(F_4)` is not cyclic. -/
theorem not_isCyclicGroup : ¬ IsCyclicGroup CoxeterGroupF4 :=
  not_isCyclicGroup_of_not_isCommutative not_isCommutative

/-- The group `W(F_4)` is not perfect, since the sign maps it onto `ℤ/2`. -/
theorem not_isPerfectGroup : ¬ IsPerfectGroup CoxeterGroupF4 :=
  not_isPerfectGroup_of_hom cs.lengthParity mul_comm (g := s 0) (by
    rw [CoxeterSystem.lengthParity_simple]; decide)

/-- The group `W(F_4)` is not simple: the kernel of the sign is a proper normal subgroup that contains
the element `s_1 s_2 ≠ 1`. -/
theorem not_isSimpleGroup : ¬ IsSimpleGroup CoxeterGroupF4 := by
  refine not_isSimpleGroup_of_hom cs.lengthParity (g := s 0 * s 1) (g' := s 0) (fun h => ?_) ?_ ?_
  · have := congrArg perm h
    rw [map_mul, perm_s, perm_s, map_one] at this
    revert this
    decide +kernel
  · rw [map_mul, CoxeterSystem.lengthParity_simple, CoxeterSystem.lengthParity_simple]; decide
  · rw [CoxeterSystem.lengthParity_simple]; decide

/-- The group `W(F_4)` is not nilpotent: for `g ≔ s_1s_2` and `h ≔ s_1`, the images of the iterated
commutators `[g, h, …, h]` in `S_{24}` repeat with period two without reaching the identity, checked
by computation. -/
theorem not_isNilpotentGroup : ¬ IsNilpotentGroup CoxeterGroupF4 := by
  have hper := iterComm_ne_one_of_periodic (G := Equiv.Perm (Fin 24))
    (g := perm (s 0 * s 1)) (h := perm (s 0)) (m := 2) two_pos
    (by simp only [map_mul, perm_s]; decide +kernel)
    (by simp only [map_mul, perm_s]; decide +kernel)
  refine not_isNilpotentGroup_of_iterComm (g := s 0 * s 1) (h := s 0) fun k hk => ?_
  have := iterComm_map perm (s 0 * s 1) (s 0) k
  rw [hk, map_one] at this
  exact hper k this

end Catalogue.CoxeterGroupF4
