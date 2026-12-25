import OpenTanuki.Standard.MonoidAlgebraBounds
import OpenTanuki.Algebra.LocalRank
import Catalogue.GeneralizedDihedralGroupAlgebras
import Catalogue.CheinLoopAlgebras
import Catalogue.Se3LieAlgebra

/-! The naive tensor rank bounds on three catalogue families of different kinds, each stated
about the catalogue declaration of the map.

* The group algebras `R[Dih(A)]` of the generalized dihedral groups, a `MonoidAlgebra` with the
  declared basis `GeneralizedDihedralGroupAlgebras.basis` of size `2 M` for an enumeration
  `e : A ≃ Fin M`: multiplication, the commutator, the conjugation action, and the group
  commutator map.
* The algebras `R[M(G, 2)]` of the Chein loops, unital but not associative, with the declared
  basis `CheinLoopAlgebras.basis` of size `m + m` for an enumeration `e : G ≃ Fin m`:
  multiplication and the two divisions.
* The Lie algebra `se(3)`, a `StructAlg` given by structure constants, with the declared basis
  `Se3LieAlgebra.basis` of size `6`: its bracket. -/

namespace Tests.NaiveRankPipeline

open OpenTanuki Catalogue Module

/-! ### Generalized dihedral group algebras -/

section Dihedral

variable (A : Type*) [AddCommGroup A] [Fintype A] {M : ℕ} (e : A ≃ Fin M)
include e

omit [AddCommGroup A] [Fintype A] in
/-- The group `Dih(A)` has `2 M` elements. -/
theorem card_dihedral : Nat.card (GeneralizedDihedralGroups A) = 2 * M := by
  rw [Nat.card_congr (GeneralizedDihedralGroupAlgebras.order A e), Nat.card_fin]

/-- Over every field, multiplication in `F[Dih(A)]` has tensor rank at least `2 M`, because the
algebra is unital of dimension `2 M`. -/
theorem dihedral_mul_lower (F : Type*) [Field F] :
    2 * M ≤ bilinearRank (generalizedDihedralGroupAlgebraMultiplication A F) := by
  have h := finrank_le_algebraRank F (GeneralizedDihedralGroupAlgebras A F)
  rw [finrank_eq_of_basis (GeneralizedDihedralGroupAlgebras.basis A F e)] at h
  exact h

/-- Over every commutative ring with the strong rank condition, multiplication in `R[Dih(A)]`
has tensor rank at most `(2 M)²`. -/
theorem dihedral_mul_upper (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (generalizedDihedralGroupAlgebraMultiplication A R) ≤ 2 * M * (2 * M) := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := GeneralizedDihedralGroupAlgebras A R)
  rw [finrank_eq_of_basis (GeneralizedDihedralGroupAlgebras.basis A R e)] at h
  exact h

/-- Over every field, the commutator of `F[Dih(A)]` has tensor rank at least `2 M - k`, where `k`
is the number of conjugacy classes of `Dih(A)`. -/
theorem dihedral_commutator_lower (F : Type*) [Field F] :
    2 * M - Nat.card (ConjClasses (GeneralizedDihedralGroups A)) ≤
      bilinearRank (generalizedDihedralGroupAlgebraCommutator A F) := by
  have h := card_sub_card_conjClasses_le_bilinearRank_commutator F (GeneralizedDihedralGroups A)
  rw [card_dihedral A e] at h
  exact h

/-- Over every field, the conjugation action of `F[Dih(A)]` has tensor rank at least `2 M`,
because conjugation by the identity is a bijection of the group. -/
theorem dihedral_conjugationAction_lower (F : Type*) [Field F] :
    2 * M ≤ bilinearRank (generalizedDihedralGroupAlgebraConjugationAction A F) := by
  have h := card_le_bilinearRank_of_single_surjective F (fun g h => g * h * g⁻¹)
    (generalizedDihedralGroupAlgebraConjugationAction A F)
    (fun g h => GroupTheory.conjAction_apply g h) 1
    (fun k => ⟨k, by simp only [one_mul, inv_one, mul_one]⟩)
  rw [card_dihedral A e] at h
  exact h

omit e in
/-- Over every field, the group commutator map of `F[Dih(A)]` has tensor rank at least the number
of commutators `g⁻¹ h⁻¹ g h` in `Dih(A)`. -/
theorem dihedral_groupCommutator_lower (F : Type*) [Field F] [DecidableEq A] :
    (Finset.univ.image fun p : GeneralizedDihedralGroups A × GeneralizedDihedralGroups A =>
      p.1⁻¹ * p.2⁻¹ * p.1 * p.2).card ≤
      bilinearRank (generalizedDihedralGroupAlgebraGroupCommutator A F) :=
  card_image_le_bilinearRank_of_single F (fun g h => g⁻¹ * h⁻¹ * g * h)
    (generalizedDihedralGroupAlgebraGroupCommutator A F)
    (fun g h => SimpleGroupAlgebras.groupCommutatorMap_single _ F g h)

end Dihedral

/-! ### Chein loop algebras -/

section Chein

variable (G : Type*) [Group G] [Fintype G] {m : ℕ} (e : G ≃ Fin m)
include e

omit [Fintype G] in
/-- The Chein loop `M(G, 2)` has `m + m` elements. -/
theorem card_chein : Nat.card (CheinLoops G) = m + m := by
  rw [Nat.card_congr (CheinLoops.equiv e), Nat.card_fin]

/-- Over every field, multiplication in `F[M(G, 2)]` has tensor rank at least `m + m`: the
algebra is unital of dimension `m + m`, although it is not associative when `G` is not
abelian. -/
theorem chein_mul_lower (F : Type*) [Field F] :
    m + m ≤ bilinearRank (cheinLoopAlgebraMultiplication G F) := by
  have h := finrank_le_algebraRank F (CheinLoopAlgebras G F)
  rw [finrank_eq_of_basis (CheinLoopAlgebras.basis G F e)] at h
  exact h

/-- Over every commutative ring with the strong rank condition, multiplication in `R[M(G, 2)]`
has tensor rank at most `(m + m)²`. -/
theorem chein_mul_upper (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (cheinLoopAlgebraMultiplication G R) ≤ (m + m) * (m + m) := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := CheinLoopAlgebras G R)
  rw [finrank_eq_of_basis (CheinLoopAlgebras.basis G R e)] at h
  exact h

/-- Over every field, the left division of `F[M(G, 2)]` has tensor rank at least `m + m`: the
basis element of the identity is a left unit, since `1 \ b = b`. -/
theorem chein_leftDivision_lower (F : Type*) [Field F] :
    m + m ≤ bilinearRank (cheinLoopAlgebraLeftDivision G F) := by
  have h := card_le_bilinearRank_of_single_surjective F Structures.Quasigroup.ldiv
    (cheinLoopAlgebraLeftDivision G F)
    (fun a b => bilinearExtension_single F Structures.Quasigroup.ldiv a b) 1
    (fun k => ⟨1 * k, Structures.Quasigroup.ldiv_mul 1 k⟩)
  rw [card_chein G e] at h
  exact h

/-- Over every field, the right division of `F[M(G, 2)]` has tensor rank at least `m + m`. -/
theorem chein_rightDivision_lower (F : Type*) [Field F] :
    m + m ≤ bilinearRank (cheinLoopAlgebraRightDivision G F) := by
  have h := card_le_bilinearRank_of_single_surjective F Structures.Quasigroup.rdiv
    (cheinLoopAlgebraRightDivision G F)
    (fun a b => bilinearExtension_single F Structures.Quasigroup.rdiv a b) 1
    (fun k => ⟨Structures.Quasigroup.ldiv k 1, by
      calc Structures.Quasigroup.rdiv 1 (Structures.Quasigroup.ldiv k 1)
          = Structures.Quasigroup.rdiv (k * Structures.Quasigroup.ldiv k 1)
              (Structures.Quasigroup.ldiv k 1) := by rw [Structures.Quasigroup.mul_ldiv]
        _ = k := Structures.Quasigroup.mul_rdiv k _⟩)
  rw [card_chein G e] at h
  exact h

end Chein

/-! ### The Lie algebra se(3) -/

/-- Six pairs of basis indices whose brackets are the six basis vectors:
`[J_2, J_3] = J_1`, `[J_3, J_1] = J_2`, `[J_1, J_2] = J_3`, `[J_2, P_3] = P_1`,
`[J_3, P_1] = P_2`, and `[J_1, P_2] = P_3`. -/
def se3Pairs : Fin 6 → Fin 6 × Fin 6 := ![(1, 2), (2, 0), (0, 1), (1, 5), (2, 3), (0, 4)]

/-- Over `ℤ`, the bracket of the pair `se3Pairs k` is the basis vector `k`. -/
theorem se3Pairs_tensor : ∀ k c : Fin 6,
    Se3LieAlgebra.tensor ℤ (se3Pairs k).1 (se3Pairs k).2 c = if k = c then 1 else 0 := by
  decide

/-- Over every commutative ring, the bracket of the pair `se3Pairs k` is the basis vector `k`. -/
theorem se3_basis_mul (R : Type*) [CommRing R] (k : Fin 6) :
    Se3LieAlgebra.basis R (se3Pairs k).1 * Se3LieAlgebra.basis R (se3Pairs k).2 =
      Se3LieAlgebra.basis R k := by
  show (StructAlg.basis _ * StructAlg.basis _ : Se3LieAlgebra R) = StructAlg.basis k
  refine StructAlg.ext fun c => ?_
  rw [StructAlg.basis_mul_basis_apply, Se3LieAlgebra.tensor_cast, se3Pairs_tensor,
    StructAlg.basis_apply, one_mul]
  split_ifs <;> simp

/-- Over every field, the bracket of `se(3)` has tensor rank at least `6`: every basis vector is
a bracket, so the brackets span the whole algebra. -/
theorem se3_lower (F : Type*) [Field F] : 6 ≤ bilinearRank (se3LieBracket F) := by
  have hspan : Submodule.span F
      (Set.range fun p : Se3LieAlgebra F × Se3LieAlgebra F => p.1 * p.2) = ⊤ := by
    refine eq_top_iff.mpr ?_
    rw [← (Se3LieAlgebra.basis F).span_eq, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact Submodule.subset_span
      ⟨(Se3LieAlgebra.basis F (se3Pairs k).1, Se3LieAlgebra.basis F (se3Pairs k).2),
        se3_basis_mul F k⟩
  have h := finrank_span_mul_le_algebraRank (F := F) (A := Se3LieAlgebra F)
  rw [hspan, finrank_top, finrank_eq_of_basis (Se3LieAlgebra.basis F)] at h
  exact h

/-- Over every commutative ring with the strong rank condition, the bracket of `se(3)` has tensor
rank at most `18`, the number of pairs of basis vectors whose bracket is not zero. -/
theorem se3_upper (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (se3LieBracket R) ≤ 18 := by
  have hcard : (Finset.univ.filter fun p : Fin 6 × Fin 6 =>
      ∃ c, Se3LieAlgebra.tensor ℤ p.1 p.2 c ≠ 0).card = 18 := by
    decide
  rw [← hcard]
  show algebraRank R (Se3LieAlgebra R) ≤ _
  refine algebraRank_le_card_support (Se3LieAlgebra.basis R) _ fun i j hij => ?_
  have hzero (c : Fin 6) : Se3LieAlgebra.tensor ℤ i j c = 0 := by
    by_contra hc
    exact hij (Finset.mem_filter.mpr ⟨Finset.mem_univ _, c, hc⟩)
  show (StructAlg.basis i * StructAlg.basis j : Se3LieAlgebra R) = 0
  refine StructAlg.ext fun c => ?_
  rw [StructAlg.basis_mul_basis_apply, Se3LieAlgebra.tensor_cast, hzero c, map_zero, mul_zero,
    StructAlg.zero_apply]

end Tests.NaiveRankPipeline

/-! ### The Phase 1 result template

The two theorems below are the `main` theorems of the lower and upper bound templates, verbatim
except for the namespace, so that the template is checked whenever this module is built. -/

namespace Tests.NaiveRankPipeline.TemplateLower

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in `F[Dih(A)]`, for a finite abelian group `A` with an
enumeration `e : A ≃ Fin M`, has tensor rank at least `2 M`. -/
theorem main (A : Type*) [AddCommGroup A] [Fintype A] {M : ℕ} (e : A ≃ Fin M) (F : Type*)
    [Field F] : 2 * M ≤ bilinearRank (generalizedDihedralGroupAlgebraMultiplication A F) := by
  have h := finrank_le_algebraRank F (GeneralizedDihedralGroupAlgebras A F)
  rw [finrank_eq_of_basis (GeneralizedDihedralGroupAlgebras.basis A F e)] at h
  exact h

end Tests.NaiveRankPipeline.TemplateLower

namespace Tests.NaiveRankPipeline.TemplateUpper

open OpenTanuki Catalogue Module

/-- Over every commutative ring `R` with the strong rank condition, multiplication in `R[Dih(A)]`,
for a finite abelian group `A` with an enumeration `e : A ≃ Fin M`, has tensor rank at most
`(2 M)²`. -/
theorem main (A : Type*) [AddCommGroup A] [Fintype A] {M : ℕ} (e : A ≃ Fin M) (R : Type*)
    [CommRing R] [StrongRankCondition R] :
    bilinearRank (generalizedDihedralGroupAlgebraMultiplication A R) ≤ 2 * M * (2 * M) := by
  have h := algebraRank_le_finrank_mul_finrank (R := R) (A := GeneralizedDihedralGroupAlgebras A R)
  rw [finrank_eq_of_basis (GeneralizedDihedralGroupAlgebras.basis A R e)] at h
  exact h

end Tests.NaiveRankPipeline.TemplateUpper

/-! Axiom check: each theorem of the naive rank layer and of this module depends only on
`propext`, `Classical.choice`, and `Quot.sound`. -/

#print axioms OpenTanuki.bilinearRank_le_finrank_mul_finrank
#print axioms OpenTanuki.bilinearRank_le_finrank_mul_finrank_output
#print axioms OpenTanuki.bilinearRank_le_finrank_output_mul_finrank
#print axioms OpenTanuki.bilinearRank_le_min_finrank
#print axioms OpenTanuki.bilinearRank_le_card_of_eq_sum
#print axioms OpenTanuki.bilinearRank_le_card_support
#print axioms OpenTanuki.finrank_eq_of_basis
#print axioms OpenTanuki.tensorRank_le_card_support_pairs
#print axioms OpenTanuki.finrank_range_le_bilinearRank
#print axioms OpenTanuki.finrank_range_flip_le_bilinearRank
#print axioms OpenTanuki.finrank_span_values_le_bilinearRank
#print axioms OpenTanuki.card_le_bilinearRank_of_basis_values
#print axioms OpenTanuki.finrank_range_lift_le_bilinearRank
#print axioms OpenTanuki.finrank_sub_finrank_ker_le_bilinearRank
#print axioms OpenTanuki.finrank_sub_finrank_ker_flip_le_bilinearRank
#print axioms OpenTanuki.finrank_le_bilinearRank_of_injective
#print axioms OpenTanuki.finrank_le_bilinearRank_of_injective_flip
#print axioms OpenTanuki.finrank_le_bilinearRank_of_surjective_lift
#print axioms OpenTanuki.finrank_le_bilinearRank_of_left_unit
#print axioms OpenTanuki.finrank_le_bilinearRank_of_right_unit
#print axioms OpenTanuki.finrank_le_bilinearRank_of_unit
#print axioms OpenTanuki.mem_ker_sub_flip_iff
#print axioms OpenTanuki.finrank_sub_finrank_le_bilinearRank_sub_flip
#print axioms OpenTanuki.finrank_le_bilinearRank_smul_add_flip
#print axioms OpenTanuki.finrank_le_bilinearRank_add_flip
#print axioms OpenTanuki.algebraRank_le_finrank_mul_finrank
#print axioms OpenTanuki.algebraRank_le_card_support
#print axioms OpenTanuki.finrank_le_algebraRank_of_left_unit
#print axioms OpenTanuki.finrank_le_algebraRank_of_right_unit
#print axioms OpenTanuki.finrank_le_algebraRank_of_isUnital
#print axioms OpenTanuki.two_finrank_sub_one_le_algebraRank_of_injective
#print axioms OpenTanuki.finrank_sub_finrank_le_algebraRank
#print axioms OpenTanuki.finrank_sub_finrank_le_algebraRank_of_right
#print axioms OpenTanuki.finrank_span_mul_le_algebraRank
#print axioms OpenTanuki.finrank_le_bilinearRank_mul_add_flip
#print axioms OpenTanuki.finrank_le_algebraRank
#print axioms OpenTanuki.finrank_sub_finrank_center_le_bilinearRank_commutator
#print axioms OpenTanuki.natCard_maximalTwoSidedIdeal_of_isLocalRing
#print axioms OpenTanuki.algebraRank_alderStrassen_of_natCard_eq_one
#print axioms OpenTanuki.algebraRank_alderStrassen_local
#print axioms OpenTanuki.finrank_monoidAlgebra
#print axioms OpenTanuki.algebraRank_monoidAlgebra_le_card_mul_card
#print axioms OpenTanuki.card_le_algebraRank_monoidAlgebra
#print axioms OpenTanuki.card_image_le_bilinearRank_of_single
#print axioms OpenTanuki.card_le_bilinearRank_of_single_surjective
#print axioms OpenTanuki.coeff_conj_of_mem_center
#print axioms OpenTanuki.finrank_center_monoidAlgebra_le
#print axioms OpenTanuki.card_sub_card_conjClasses_le_bilinearRank_commutator
#print axioms Tests.NaiveRankPipeline.card_dihedral
#print axioms Tests.NaiveRankPipeline.dihedral_mul_lower
#print axioms Tests.NaiveRankPipeline.dihedral_mul_upper
#print axioms Tests.NaiveRankPipeline.dihedral_commutator_lower
#print axioms Tests.NaiveRankPipeline.dihedral_conjugationAction_lower
#print axioms Tests.NaiveRankPipeline.dihedral_groupCommutator_lower
#print axioms Tests.NaiveRankPipeline.card_chein
#print axioms Tests.NaiveRankPipeline.chein_mul_lower
#print axioms Tests.NaiveRankPipeline.chein_mul_upper
#print axioms Tests.NaiveRankPipeline.chein_leftDivision_lower
#print axioms Tests.NaiveRankPipeline.chein_rightDivision_lower
#print axioms Tests.NaiveRankPipeline.se3Pairs_tensor
#print axioms Tests.NaiveRankPipeline.se3_basis_mul
#print axioms Tests.NaiveRankPipeline.se3_lower
#print axioms Tests.NaiveRankPipeline.se3_upper
#print axioms Tests.NaiveRankPipeline.TemplateLower.main
#print axioms Tests.NaiveRankPipeline.TemplateUpper.main
