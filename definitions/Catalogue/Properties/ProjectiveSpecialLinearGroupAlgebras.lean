import Catalogue.ProjectiveSpecialLinearGroupAlgebras
import Catalogue.Properties.Families.GroupAndRepresentationAlgebras
import Catalogue.Properties.Groups
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.Tactic.LinearCombination

/-! The properties that the record O000546 asserts of the group algebras `R[A_n(q)]`: each is unital and
associative over every commutative ring, semisimple over a field in which the order of the group is
not zero, by Maschke's theorem, and Frobenius over every field. The group is finite because the field `K` of its matrices is finite, which the last two statements assume.
Each statement is the corresponding lemma of the family of group and representation algebras for
`R[G] = MonoidAlgebra R G`. -/

namespace Catalogue.ProjectiveSpecialLinearGroupAlgebras

open Properties GroupAndRepresentationAlgebras

/-- Let `R` be a commutative ring. Then the group algebra `R[A_n(q)]` is unital, with identity `e_1`. -/
theorem isUnital (n : ℕ) (K : Type*) [Field K] (R : Type*) [CommRing R] : Properties.IsUnital (ProjectiveSpecialLinearGroupAlgebras n K R) :=
  monoidAlgebra_isUnital R _

/-- Let `R` be a commutative ring. Then the group algebra `R[A_n(q)]` is associative. -/
theorem isAssociative (n : ℕ) (K : Type*) [Field K] (R : Type*) [CommRing R] : IsAssociative (ProjectiveSpecialLinearGroupAlgebras n K R) :=
  monoidAlgebra_isAssociative R _

/-- Let `K` be a finite field, such as the field `𝔽_q` of the record, and let `F` be a field in which the order of the group `A_n(q)` is not zero. Then the group algebra
`F[A_n(q)]` is semisimple, by Maschke's theorem. -/
theorem isSemisimple (n : ℕ) (K : Type*) [Field K] [Finite K] (F : Type*) [Field F] (h : (Nat.card (ProjectiveSpecialLinearGroups n K) : F) ≠ 0) :
    IsSemisimple (ProjectiveSpecialLinearGroupAlgebras n K F) := by
  have : Fintype (ProjectiveSpecialLinearGroups n K) := Fintype.ofFinite _
  exact monoidAlgebra_isSemisimple F _ (by rwa [Nat.card_eq_fintype_card] at h)

/-- Let `K` be a finite field, such as the field `𝔽_q` of the record, and let `F` be a field. Then the group algebra `F[A_n(q)]` is Frobenius, with the linear form taking
the coefficient of `e_1`. -/
theorem isFrobenius (n : ℕ) (K : Type*) [Field K] [Finite K] (F : Type*) [Field F] : IsFrobenius F (ProjectiveSpecialLinearGroupAlgebras n K F) :=
  monoidAlgebra_isFrobenius F _

/-- Let `n ≥ 1` and let `K` be a field. Then the images in `A_n(K) = PSL_{n+1}(K)` of the
transvections `E := 1 + e_{01}` and `F := 1 + e_{10}` do not commute: otherwise `FE = r·EF` for a
scalar `r`, and the entries `(0, 1)` and `(0, 0)` would give `1 = r` and `1 = 2r`. -/
theorem exists_not_commute (n : ℕ) (hn : 1 ≤ n) (K : Type*) [Field K] :
    ∃ g h : ProjectiveSpecialLinearGroups n K, g * h ≠ h * g := by
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let E : Matrix.SpecialLinearGroup (Fin (n + 1)) K :=
    ⟨Matrix.transvection i0 i1 1, Matrix.det_transvection_of_ne i0 i1 h01 1⟩
  let F : Matrix.SpecialLinearGroup (Fin (n + 1)) K :=
    ⟨Matrix.transvection i1 i0 1, Matrix.det_transvection_of_ne i1 i0 h01.symm 1⟩
  refine ⟨QuotientGroup.mk E, QuotientGroup.mk F, fun e => ?_⟩
  rw [← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul, QuotientGroup.eq] at e
  obtain ⟨r, -, hr⟩ := Matrix.SpecialLinearGroup.mem_center_iff.mp e
  have key : ((F * E : Matrix.SpecialLinearGroup (Fin (n + 1)) K) : Matrix _ _ K) =
      ((E * F : Matrix.SpecialLinearGroup (Fin (n + 1)) K) : Matrix _ _ K) *
        Matrix.scalar (Fin (n + 1)) r := by
    rw [hr, ← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel_left]
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul] at key
  have e01 := congrFun (congrFun key i0) i1
  have e00 := congrFun (congrFun key i0) i0
  simp only [E, F, Matrix.transvection, Matrix.mul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.single_apply, Matrix.scalar_apply, Matrix.diagonal_apply] at e01 e00
  simp [Finset.sum_add_distrib, add_mul, mul_add, Finset.sum_ite_eq, Finset.sum_ite_eq', h01,
    h01.symm] at e01 e00
  rw [← e01] at e00
  exact one_ne_zero (by linear_combination -e00 : (1 : K) = 0)

/-- Let `n ≥ 1` and let `K` be a field. Then the group `A_n(K) = PSL_{n+1}(K)` is not abelian. -/
theorem group_not_isCommutative (n : ℕ) (hn : 1 ≤ n) (K : Type*) [Field K] :
    ¬IsCommutative (ProjectiveSpecialLinearGroups n K) := by
  obtain ⟨g, h, hgh⟩ := exists_not_commute n hn K
  exact fun hc => hgh ((isCommutative_iff.1 hc) g h)

/-- Let `n ≥ 1` and let `K` be a field. Then the group `A_n(K) = PSL_{n+1}(K)` is not cyclic, since a
cyclic group is abelian. -/
theorem group_not_isCyclicGroup (n : ℕ) (hn : 1 ≤ n) (K : Type*) [Field K] :
    ¬IsCyclicGroup (ProjectiveSpecialLinearGroups n K) := by
  intro hc
  obtain ⟨g, h, hgh⟩ := exists_not_commute n hn K
  have : IsCyclic (ProjectiveSpecialLinearGroups n K) := hc
  exact hgh (IsCyclic.commGroup.mul_comm g h)

/-- Let `n ≥ 1`, let `K` be a field, and let `R` be a nonzero commutative ring. Then the group algebra
`R[A_n(K)]` is not commutative. -/
theorem not_isCommutative (n : ℕ) (hn : 1 ≤ n) (K : Type*) [Field K] (R : Type*) [CommRing R]
    [Nontrivial R] : ¬IsCommutative (ProjectiveSpecialLinearGroupAlgebras n K R) := by
  obtain ⟨g, h, hgh⟩ := exists_not_commute n hn K
  exact monoidAlgebra_not_isCommutative R _ hgh

end Catalogue.ProjectiveSpecialLinearGroupAlgebras
