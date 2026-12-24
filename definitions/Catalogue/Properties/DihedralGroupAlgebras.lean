import Catalogue.DihedralGroupAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras

/-! The properties of the dihedral group algebras `R[D_N]` that the record O000358 asserts, where
`D_N` is the dihedral group of order `2N`, Mathlib's `DihedralGroup N`, with the rotations `r_i` and
the reflections `s r_i`.

* Over every commutative ring `R`, `R[D_N]` is unital (`isUnital`) and associative
  (`isAssociative`), and for `1 ≤ N ≤ 2` it is commutative (`isCommutative`), since `D_1` and
  `D_2` are abelian.
* Over every nonzero commutative ring `R`, `R[D_N]` is not commutative for `N ≥ 3`
  (`not_isCommutative`), since the rotation `r` and the reflection `s` do not commute
  (`rotation_reflection_not_commute`).
* Over a field `F` in which `2N ≠ 0`, `F[D_N]` is semisimple, by Maschke's theorem
  (`isSemisimple`), and for `N ≥ 1` over a field in which `2N = 0` it is not semisimple
  (`not_isSemisimple`).
* Over every field `F`, `F[D_N]` is Frobenius for `N ≥ 1` (`isFrobenius`).

The record takes `N ≥ 1`; the definition also accepts `N = 0`, for which `DihedralGroup 0` is the
infinite dihedral group. -/

namespace Catalogue.DihedralGroupAlgebras

open Properties GroupAndRepresentationAlgebras

/-- For every `N` and every commutative ring `R`, the group algebra `R[D_N]` is unital, with
identity `e_1`. -/
theorem isUnital (N : ℕ) (R : Type*) [CommRing R] :
    Properties.IsUnital (DihedralGroupAlgebras N R) :=
  monoidAlgebra_isUnital R _

/-- For every `N` and every commutative ring `R`, the group algebra `R[D_N]` is associative. -/
theorem isAssociative (N : ℕ) (R : Type*) [CommRing R] :
    IsAssociative (DihedralGroupAlgebras N R) :=
  monoidAlgebra_isAssociative R _

/-- For `1 ≤ N ≤ 2` every two elements of the dihedral group `D_N` commute. -/
theorem dihedral_commute {N : ℕ} (h1 : 1 ≤ N) (h2 : N ≤ 2) (g h : DihedralGroup N) :
    g * h = h * g := by
  interval_cases N <;> revert g h <;> decide

/-- For every `N` with `1 ≤ N ≤ 2` and every commutative ring `R`, the group algebra `R[D_N]` is
commutative, since `D_1` and `D_2` are abelian. -/
theorem isCommutative {N : ℕ} (h1 : 1 ≤ N) (h2 : N ≤ 2) (R : Type*) [CommRing R] :
    IsCommutative (DihedralGroupAlgebras N R) :=
  monoidAlgebra_isCommutative R _ (dihedral_commute h1 h2)

/-- For every `N ≥ 3` the rotation `r := r_1` and the reflection `s := s r_0` of `D_N` do not
commute: `rs = s r_{-1}` and `sr = s r_1`, and `-1 ≠ 1` modulo `N`. -/
theorem rotation_reflection_not_commute {N : ℕ} (hN : 3 ≤ N) :
    DihedralGroup.r (1 : ZMod N) * DihedralGroup.sr 0 ≠
      DihedralGroup.sr 0 * DihedralGroup.r (1 : ZMod N) := by
  rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, Ne, DihedralGroup.sr.injEq, zero_sub,
    zero_add]
  intro h
  have h2 : ((2 : ℕ) : ZMod N) = 0 := by
    have h' : (1 : ZMod N) + 1 = 0 := by
      nth_rewrite 1 [← h]
      exact neg_add_cancel 1
    rw [← h']
    norm_num
  rw [ZMod.natCast_eq_zero_iff] at h2
  exact absurd (Nat.le_of_dvd two_pos h2) (by omega)

/-- For every `N ≥ 3` and every nonzero commutative ring `R`, the group algebra `R[D_N]` is not
commutative, since `e_r e_s = e_{rs}` and `e_s e_r = e_{sr}` are different basis elements. -/
theorem not_isCommutative {N : ℕ} (hN : 3 ≤ N) (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsCommutative (DihedralGroupAlgebras N R) :=
  monoidAlgebra_not_isCommutative R _ (rotation_reflection_not_commute hN)

/-- For every `N` and every field `F` in which `2N` is invertible, that is, `2N ≠ 0`, the group
algebra `F[D_N]` is semisimple, by Maschke's theorem for the group `D_N` of order `2N`. -/
theorem isSemisimple (N : ℕ) (F : Type*) [Field F] (hN : ((2 * N : ℕ) : F) ≠ 0) :
    IsSemisimple (DihedralGroupAlgebras N F) := by
  have : NeZero N := ⟨by rintro rfl; exact hN (by simp)⟩
  exact monoidAlgebra_isSemisimple F _ (by rwa [DihedralGroup.card])

/-- For every `N ≥ 1` and every field `F` in which `2N = 0`, that is, whose characteristic divides
`2N`, the group algebra `F[D_N]` is not semisimple. -/
theorem not_isSemisimple (N : ℕ) [NeZero N] (F : Type*) [Field F] (hN : ((2 * N : ℕ) : F) = 0) :
    ¬IsSemisimple (DihedralGroupAlgebras N F) :=
  monoidAlgebra_not_isSemisimple F _ (by rwa [DihedralGroup.card])

/-- For every `N ≥ 1` and every field `F`, the group algebra `F[D_N]` is Frobenius, with the linear
form taking the coefficient of `e_1`. -/
theorem isFrobenius (N : ℕ) [NeZero N] (F : Type*) [Field F] :
    IsFrobenius F (DihedralGroupAlgebras N F) :=
  monoidAlgebra_isFrobenius F _

end Catalogue.DihedralGroupAlgebras
