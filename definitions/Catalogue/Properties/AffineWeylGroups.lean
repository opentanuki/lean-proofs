import Catalogue.AffineWeylGroups
import Catalogue.Properties.CoxeterGroups

/-! The properties of the affine Weyl groups that the record O000881 asserts.

* The affine Weyl group of every irreducible reduced root system `Φ` is not abelian
  (`not_isCommutative`): in the extended Dynkin diagram the affine node `0` is joined to another
  node `t`, so that the entry `M_{0t}` of the Coxeter matrix is not `2`, and the Coxeter group is
  not abelian by `Catalogue.CoxeterGroups.not_isCommutative`.

The claim that the affine Weyl groups are infinite is not proved here. -/

namespace Catalogue.AffineWeylGroups

open Catalogue.Properties SplitSimpleLieAlgebras

theorem affineCoxeterMatrix_zero (Φ : CartanType) (t : Fin (Φ.rank + 1)) (ht : (0 : Fin _) ≠ t) :
    LieGroups.affineCoxeterMatrix Φ 0 t = LieGroups.affineEdge Φ 0 t := by
  simp [LieGroups.affineCoxeterMatrix, ht]

/-- Let `Φ` be an irreducible reduced root system. Then the affine node `0` of the extended Dynkin
diagram of `Φ` is joined to another node `t`: the entry `M_{0t}` of the affine Coxeter matrix is
not `2`. -/
theorem exists_affineCoxeterMatrix_ne_two (Φ : CartanType) :
    ∃ t : Fin (Φ.rank + 1), (0 : Fin _) ≠ t ∧ LieGroups.affineCoxeterMatrix Φ 0 t ≠ 2 := by
  cases Φ with
  | A l hl =>
    refine ⟨⟨1, by simp [CartanType.rank]; omega⟩, by simp [Fin.ext_iff], ?_⟩
    rw [affineCoxeterMatrix_zero _ _ (by simp [Fin.ext_iff])]
    simp only [LieGroups.affineEdge]
    split_ifs <;> first | omega | simp_all
  | B l hl =>
    by_cases h2 : l = 2
    · subst h2
      refine ⟨⟨1, by simp [CartanType.rank]⟩, by simp [Fin.ext_iff], ?_⟩
      rw [affineCoxeterMatrix_zero _ _ (by simp [Fin.ext_iff])]
      simp [LieGroups.affineEdge]
    · refine ⟨⟨2, by simp [CartanType.rank]; omega⟩, by simp [Fin.ext_iff], ?_⟩
      rw [affineCoxeterMatrix_zero _ _ (by simp [Fin.ext_iff])]
      simp only [LieGroups.affineEdge]
      split_ifs <;> first | omega | simp_all
  | C l hl =>
    refine ⟨⟨1, by simp [CartanType.rank]; omega⟩, by simp [Fin.ext_iff], ?_⟩
    rw [affineCoxeterMatrix_zero _ _ (by simp [Fin.ext_iff])]
    simp only [LieGroups.affineEdge]
    split_ifs <;> omega
  | D l hl =>
    refine ⟨⟨2, by simp [CartanType.rank]; omega⟩, by simp [Fin.ext_iff], ?_⟩
    rw [affineCoxeterMatrix_zero _ _ (by simp [Fin.ext_iff])]
    simp only [LieGroups.affineEdge]
    split_ifs <;> first | omega | simp_all
  | E6 =>
    exact ⟨2, by decide, by rw [affineCoxeterMatrix_zero _ _ (by decide)]; decide⟩
  | E7 =>
    exact ⟨1, by decide, by rw [affineCoxeterMatrix_zero _ _ (by decide)]; decide⟩
  | E8 =>
    exact ⟨8, by decide, by rw [affineCoxeterMatrix_zero _ _ (by decide)]; decide⟩
  | F4 =>
    exact ⟨1, by decide, by rw [affineCoxeterMatrix_zero _ _ (by decide)]; decide⟩
  | G2 =>
    exact ⟨1, by decide, by rw [affineCoxeterMatrix_zero _ _ (by decide)]; decide⟩

/-- Let `Φ` be an irreducible reduced root system. Then the affine Weyl group of `Φ` is not
abelian, since the affine node `0` of the extended Dynkin diagram is joined to another node `t`,
so that `s_0 s_t` has order `M_{0t} ≥ 3` or infinite order and `s_0 s_t ≠ s_t s_0`. -/
theorem not_isCommutative (Φ : CartanType) : ¬ IsCommutative (AffineWeylGroups Φ) := by
  obtain ⟨t, ht0, ht⟩ := exists_affineCoxeterMatrix_ne_two Φ
  exact CoxeterGroups.not_isCommutative _ ht0 ht

end Catalogue.AffineWeylGroups
