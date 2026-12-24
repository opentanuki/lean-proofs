import Catalogue.Properties.Support.SimpleGroups
import OpenTanuki.GroupTheory.Word
import Catalogue.SymplecticGroupsOverFiniteFields
import Catalogue.Properties.Support.GroupFamiliesClassical
import Catalogue.Properties.GeneralLinearGroupsOverFiniteFields

/-! The properties of the symplectic groups `Sp_{2n}(q)` that the record O000733 asserts and that are
proved here: for `n ≥ 1` the group is not abelian and not nilpotent, `Sp_2(q)` is solvable for
`q ≤ 3`, and `Sp_{2n}(q)` is not solvable for `n ≥ 2`. In Lean
`Sp_{2n}(K)` is Mathlib's `Matrix.symplecticGroup (Fin n) K` of the matrices `A` with `A J Aᵀ = J`,
where `J = [[0, -1], [1, 0]]` in blocks. For a symmetric `n × n` matrix `S`, the block matrices
`[[1, S], [0, 1]]` and `[[1, 0], [S, 1]]` are symplectic, and for `S = e_{11}` they do not commute.
The block matrices `[[A, 0], [0, (A^{-1})ᵀ]]` embed `GL_n(K)` into `Sp_{2n}(K)`, and for `n = 1`
the group `Sp_2(K)` contains `SL_2(K)` and lies in `GL_2(K)`. For `Sp_4` over the fields with two and
three elements, perfect subgroups found with GAP, the computer algebra system for computational group
theory, are certified by commutator words. -/

namespace Catalogue.SymplecticGroupsOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies Matrix

variable (n : ℕ) (K : Type) [Field K]

/-- The block matrix `[[1, S], [0, 1]]` for `S = e_{11}`. -/
def upper (hn : 1 ≤ n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fromBlocks 1 (single ⟨0, hn⟩ ⟨0, hn⟩ 1) 0 1

/-- The block matrix `[[1, 0], [S, 1]]` for `S = e_{11}`. -/
def lower (hn : 1 ≤ n) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K :=
  fromBlocks 1 0 (single ⟨0, hn⟩ ⟨0, hn⟩ 1) 1

/-- The matrix `[[1, e_{11}], [0, 1]]` is symplectic. -/
theorem upper_mem (hn : 1 ≤ n) : upper n K hn ∈ symplecticGroup (Fin n) K := by
  rw [SymplecticGroup.mem_iff, upper, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [Matrix.transpose_single]

/-- The matrix `[[1, 0], [e_{11}, 1]]` is symplectic. -/
theorem lower_mem (hn : 1 ≤ n) : lower n K hn ∈ symplecticGroup (Fin n) K := by
  rw [SymplecticGroup.mem_iff, lower, J, fromBlocks_transpose, fromBlocks_multiply, fromBlocks_multiply]
  simp [Matrix.transpose_single]

/-- Let `n ≥ 1`. Then the symplectic matrices `[[1, e_{11}], [0, 1]]` and `[[1, 0], [e_{11}, 1]]` do
not commute: the upper left blocks of their products in the two orders are `1 + e_{11}` and `1`. -/
theorem mul_ne (hn : 1 ≤ n) :
    (⟨upper n K hn, upper_mem n K hn⟩ : SymplecticGroupsOverFiniteFields n K) * ⟨lower n K hn, lower_mem n K hn⟩ ≠
      ⟨lower n K hn, lower_mem n K hn⟩ * ⟨upper n K hn, upper_mem n K hn⟩ := by
  intro h
  have := congrArg (fun g : SymplecticGroupsOverFiniteFields n K =>
    (g : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) K) (Sum.inl ⟨0, hn⟩) (Sum.inl ⟨0, hn⟩)) h
  simp [upper, lower, fromBlocks_multiply] at this

/-- Let `n ≥ 1`. Then `Sp_{2n}(K)` is not abelian. -/
theorem not_isCommutative (hn : 1 ≤ n) : ¬ IsCommutative (SymplecticGroupsOverFiniteFields n K) :=
  not_isCommutative_of_mul_ne (mul_ne n K hn)

open GroupFamiliesClassical

/-- The embedding `A ↦ [[A, 0], [0, (A^{-1})ᵀ]]` of `GL_n(K)` into `Sp_{2n}(K)`. -/
def emb : GL (Fin n) K →* SymplecticGroupsOverFiniteFields n K where
  toFun g := ⟨blockMatrix g, blockMatrix_mem_symplecticGroup g⟩
  map_one' := Subtype.ext blockMatrix_one
  map_mul' g h := Subtype.ext (blockMatrix_mul g h)

/-- The embedding of `GL_n(K)` into `Sp_{2n}(K)` is injective. -/
theorem emb_injective : Function.Injective (emb n K) := fun _ _ e =>
  blockHom_injective (Units.ext (congrArg Subtype.val e))

/-- The inclusion of `SL_2(K)` into `Sp_2(K)`, reindexing `Fin 2` as `Fin 1 ⊕ Fin 1`. -/
def embSL : SpecialLinearGroup (Fin 2) K →* SymplecticGroupsOverFiniteFields 1 K where
  toFun B := ⟨reindexAlgEquiv K K e2.symm B.val, by
    rw [coe_reindexAlgEquiv]; exact reindex_mem_symplecticGroup B.val B.det_coe⟩
  map_one' := Subtype.ext (by simp only [SpecialLinearGroup.coe_one, map_one]; rfl)
  map_mul' B C := Subtype.ext (by simp only [SpecialLinearGroup.coe_mul, map_mul]; rfl)

/-- The inclusion of `SL_2(K)` into `Sp_2(K)` is injective. -/
theorem embSL_injective : Function.Injective (embSL K) := fun _ _ e =>
  Subtype.ext ((reindexAlgEquiv K K e2.symm).injective (congrArg Subtype.val e))

/-- The inclusion of `Sp_2(K)` into `GL_2(K)`, reindexing `Fin 1 ⊕ Fin 1` as `Fin 2`. -/
def toGL2 : SymplecticGroupsOverFiniteFields 1 K →* GL (Fin 2) K :=
  (Units.map ((reindexAlgEquiv K K e2).toAlgHom.toMonoidHom.comp
    (symplecticGroup (Fin 1) K).subtype)).comp toUnits.toMonoidHom

/-- The inclusion of `Sp_2(K)` into `GL_2(K)` is injective. -/
theorem toGL2_injective : Function.Injective (toGL2 K) :=
  (Units.map_injective (((reindexAlgEquiv K K e2).injective.comp Subtype.val_injective))).comp
    toUnits.injective

/-- Let `n ≥ 1` and let `K` be a finite field. Then `Sp_{2n}(K)` is not nilpotent: for `n = 1` it
contains `SL_2(K)`, and for `n ≥ 2` it contains `GL_n(K)`, neither of which is nilpotent. -/
theorem not_isNilpotentGroup [Fintype K] [DecidableEq K] (hn : 1 ≤ n) :
    ¬ IsNilpotentGroup (SymplecticGroupsOverFiniteFields n K) := by
  obtain rfl | hn2 : n = 1 ∨ 2 ≤ n := by omega
  · exact fun h => GroupFamiliesLinear.not_isNilpotentGroup_SL (K := K) (n := 2) le_rfl
      (IsNilpotentGroup.of_injective (embSL K) (embSL_injective K) h)
  · exact fun h => GeneralLinearGroupsOverFiniteFields.not_isNilpotentGroup n K hn2
      (IsNilpotentGroup.of_injective (emb n K) (emb_injective n K) h)

/-- Let `K` be a finite field with at most three elements. Then `Sp_2(K)` is solvable, as a subgroup of
the solvable group `GL_2(K)`. -/
theorem isSolvableGroup_one [Fintype K] (hK : Fintype.card K ≤ 3) :
    IsSolvableGroup (SymplecticGroupsOverFiniteFields 1 K) :=
  IsSolvableGroup.of_injective (toGL2 K) (toGL2_injective K)
    (GeneralLinearGroupsOverFiniteFields.isSolvableGroup_two K hK)

/-- Let `n ≥ 3`. Then `Sp_{2n}(K)` is not solvable, since it contains `GL_n(K)`. -/
theorem not_isSolvableGroup_of_three_le (hn : 3 ≤ n) :
    ¬ IsSolvableGroup (SymplecticGroupsOverFiniteFields n K) := fun h =>
  GeneralLinearGroupsOverFiniteFields.not_isSolvableGroup n K hn
    (IsSolvableGroup.of_injective (emb n K) (emb_injective n K) h)

/-- Let `K` be a finite field with at least four elements. Then `Sp_4(K)` is not solvable, since it
contains `GL_2(K)`, which contains the nonsolvable group `SL_2(K)`. -/
theorem not_isSolvableGroup_two [Fintype K] [DecidableEq K] (hK : 4 ≤ Fintype.card K) :
    ¬ IsSolvableGroup (SymplecticGroupsOverFiniteFields 2 K) := fun h =>
  GroupFamiliesLinear.not_isSolvableGroup_SL2 hK
    (IsSolvableGroup.of_injective ((emb 2 K).comp SpecialLinearGroup.toGL)
      ((emb_injective 2 K).comp SpecialLinearGroup.toGL_injective) h)

end Catalogue.SymplecticGroupsOverFiniteFields

/-! ### `Sp_4(2)` and `Sp_4(3)` -/

namespace Catalogue.SymplecticGroupsOverFiniteFields

open Catalogue.Properties Catalogue.Properties.GroupFamilies OpenTanuki.GroupTheory Matrix

variable (n : ℕ) (K : Type) [Field K]

/-- A `4 × 4` matrix reindexed to the rows and columns `Fin 2 ⊕ Fin 2`. -/
def ofFin4 {R : Type*} (A : Matrix (Fin 4) (Fin 4) R) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  reindex finSumFinEquiv.symm finSumFinEquiv.symm A

/-- A generator of the perfect subgroup of `Sp_4(2)` found with GAP. -/
def sp4F2g0 : symplecticGroup (Fin 2) (ZMod 2) :=
  ⟨ofFin4 !![1, 0, 1, 1; 0, 1, 1, 0; 0, 0, 1, 0; 0, 0, 0, 1], by rw [SymplecticGroup.mem_iff]; decide +kernel⟩

/-- A generator of the perfect subgroup of `Sp_4(2)` found with GAP. -/
def sp4F2g1 : symplecticGroup (Fin 2) (ZMod 2) :=
  ⟨ofFin4 !![0, 0, 1, 0; 0, 1, 0, 1; 1, 1, 0, 1; 0, 1, 1, 0], by rw [SymplecticGroup.mem_iff]; decide +kernel⟩

/-- The generators of the derived subgroup, isomorphic to `A_6` of `Sp_4(2)`. -/
def sp4F2gens : List (symplecticGroup (Fin 2) (ZMod 2)) := [sp4F2g0, sp4F2g1]

/-- Words `x, y` in the generators with `g = [x, y]` for each generator `g`. -/
def sp4F2words : List (List (GroupWord 2 × GroupWord 2)) :=
  [[([(1, false), (0, false), (1, true), (0, false), (0, false), (1, false), (0, true)], [(1, true), (0, true), (1, true), (1, true), (0, false), (1, true), (0, false), (1, false), (0, false), (1, false), (1, false), (1, false), (0, false)])], [([(0, false), (1, true), (0, true), (0, true), (1, true), (0, false), (1, false), (0, false)], [(0, true), (1, true), (0, false), (1, false), (0, false), (1, false), (1, false), (0, false), (1, true)])]]

/-- The generators of the subgroup are commutators of the listed words, checked by computation. -/
theorem sp4F2_check : commutatorCheck sp4F2gens sp4F2words = true := by decide +kernel

/-- The group `Sp_4(𝔽_2)` is not solvable: the subgroup generated by the listed matrices is perfect
and nontrivial. -/
theorem not_isSolvableGroup_sp4F2 : ¬ IsSolvableGroup (symplecticGroup (Fin 2) (ZMod 2)) := by
  intro hs
  have hperf := isPerfectGroup_closure_of_commutatorCheck sp4F2gens sp4F2words sp4F2_check
  have : Nontrivial (Subgroup.closure {x | x ∈ sp4F2gens}) := by
    refine ⟨⟨⟨sp4F2g0, Subgroup.subset_closure (by simp [sp4F2gens])⟩, 1, fun h => ?_⟩⟩
    have := congrArg (fun x : Subgroup.closure {x | x ∈ sp4F2gens} =>
      ((x : symplecticGroup (Fin 2) (ZMod 2)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 2))) h
    revert this
    decide +kernel
  exact SimpleGroups.not_isSolvableGroup_of_isPerfectGroup hperf
    (IsSolvableGroup.of_injective (Subgroup.subtype _) Subtype.val_injective hs)

/-- A generator of the perfect subgroup of `Sp_4(3)` found with GAP. -/
def sp4F3g0 : symplecticGroup (Fin 2) (ZMod 3) :=
  ⟨ofFin4 !![0, 1, 1, 0; 0, 0, 2, 0; 0, 0, 0, 1; 1, 0, 0, 1], by rw [SymplecticGroup.mem_iff]; decide +kernel⟩

/-- A generator of the perfect subgroup of `Sp_4(3)` found with GAP. -/
def sp4F3g1 : symplecticGroup (Fin 2) (ZMod 3) :=
  ⟨ofFin4 !![1, 0, 0, 0; 0, 2, 0, 0; 0, 0, 1, 0; 0, 0, 0, 2], by rw [SymplecticGroup.mem_iff]; decide +kernel⟩

/-- The generators of the whole group of `Sp_4(3)`. -/
def sp4F3gens : List (symplecticGroup (Fin 2) (ZMod 3)) := [sp4F3g0, sp4F3g1]

/-- Words `x, y` in the generators with `g = [x, y]` for each generator `g`. -/
def sp4F3words : List (List (GroupWord 2 × GroupWord 2)) :=
  [[([(0, false), (1, true), (0, true), (1, false), (0, true), (1, true), (1, true), (0, true)], [(0, true), (1, true), (0, true), (0, true), (0, true), (1, true), (0, false), (1, true), (0, true), (0, true), (0, true), (1, true), (0, false), (1, false), (0, true), (1, false), (0, true), (1, false), (0, false), (0, false), (1, false), (0, true), (1, false), (0, true), (0, true), (0, true), (1, false), (0, false), (0, false), (0, false), (0, false), (0, false), (1, true), (0, false), (1, true)])], [([(1, false), (0, false), (1, false), (0, true), (1, true), (1, true), (1, true), (0, false)], [(0, true), (0, true), (1, true), (0, true), (0, true), (1, true), (0, false), (1, true), (0, true), (0, true), (1, true), (0, true), (0, true), (0, true), (0, true), (0, true), (1, true), (0, true), (1, true), (0, true), (0, true), (0, true), (1, true), (0, false), (0, false), (0, false), (1, true), (0, true), (0, true)])]]

/-- The generators of the subgroup are commutators of the listed words, checked by computation. -/
theorem sp4F3_check : commutatorCheck sp4F3gens sp4F3words = true := by decide +kernel

/-- The group `Sp_4(𝔽_3)` is not solvable: the subgroup generated by the listed matrices is perfect
and nontrivial. -/
theorem not_isSolvableGroup_sp4F3 : ¬ IsSolvableGroup (symplecticGroup (Fin 2) (ZMod 3)) := by
  intro hs
  have hperf := isPerfectGroup_closure_of_commutatorCheck sp4F3gens sp4F3words sp4F3_check
  have : Nontrivial (Subgroup.closure {x | x ∈ sp4F3gens}) := by
    refine ⟨⟨⟨sp4F3g0, Subgroup.subset_closure (by simp [sp4F3gens])⟩, 1, fun h => ?_⟩⟩
    have := congrArg (fun x : Subgroup.closure {x | x ∈ sp4F3gens} =>
      ((x : symplecticGroup (Fin 2) (ZMod 3)) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) (ZMod 3))) h
    revert this
    decide +kernel
  exact SimpleGroups.not_isSolvableGroup_of_isPerfectGroup hperf
    (IsSolvableGroup.of_injective (Subgroup.subtype _) Subtype.val_injective hs)

/-- A ring homomorphism maps symplectic matrices to symplectic matrices. -/
def mapSp {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) :
    symplecticGroup (Fin 2) R →* symplecticGroup (Fin 2) S where
  toFun A := ⟨φ.mapMatrix A, by
    rw [SymplecticGroup.mem_iff]
    have hJ : φ.mapMatrix (J (Fin 2) R) = J (Fin 2) S := by
      ext (i | i) (j | j) <;> simp [J, one_apply]
    have h := SymplecticGroup.mem_iff.1 A.2
    rw [← hJ, RingHom.mapMatrix_apply, RingHom.mapMatrix_apply, ← transpose_map, ← RingHom.mapMatrix_apply,
      ← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, ← map_mul, h]⟩
  map_one' := Subtype.ext (map_one φ.mapMatrix)
  map_mul' A B := Subtype.ext (map_mul φ.mapMatrix A.1 B.1)

/-- The map of symplectic matrices along an injective ring homomorphism is injective. -/
theorem mapSp_injective {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (hφ : Function.Injective φ) :
    Function.Injective (mapSp φ) := fun _ _ h =>
  Subtype.ext (Matrix.map_injective hφ (congrArg Subtype.val h))

/-- Let `K` be a finite field with two or three elements. Then `Sp_4(K)` is not solvable, since it
contains a copy of `Sp_4(𝔽_2)` or `Sp_4(𝔽_3)`. -/
theorem not_isSolvableGroup_two_small [Fintype K] (hK : Fintype.card K ≤ 3) :
    ¬ IsSolvableGroup (SymplecticGroupsOverFiniteFields 2 K) := by
  intro h
  rcases GroupFamiliesLinear.card_eq_two_or_three hK with h2 | h3
  · let e := ZMod.ringEquivOfPrime K Nat.prime_two h2
    exact not_isSolvableGroup_sp4F2 (IsSolvableGroup.of_injective (mapSp e.toRingHom)
      (mapSp_injective _ e.injective) h)
  · let e := ZMod.ringEquivOfPrime K Nat.prime_three h3
    exact not_isSolvableGroup_sp4F3 (IsSolvableGroup.of_injective (mapSp e.toRingHom)
      (mapSp_injective _ e.injective) h)

/-- Let `n ≥ 2` and let `K` be a finite field. Then `Sp_{2n}(K)` is not solvable: for `n ≥ 3` it
contains `GL_n(K)`, for `n = 2` and `|K| ≥ 4` it contains `SL_2(K)`, and `Sp_4(𝔽_2)` and `Sp_4(𝔽_3)`
contain perfect subgroups certified by commutator words. -/
theorem not_isSolvableGroup [Fintype K] [DecidableEq K] (hn : 2 ≤ n) :
    ¬ IsSolvableGroup (SymplecticGroupsOverFiniteFields n K) := by
  obtain rfl | hn3 : n = 2 ∨ 3 ≤ n := by omega
  · rcases Nat.lt_or_ge (Fintype.card K) 4 with hK | hK
    · exact not_isSolvableGroup_two_small K (by omega)
    · exact not_isSolvableGroup_two K hK
  · exact not_isSolvableGroup_of_three_le n K hn3

end Catalogue.SymplecticGroupsOverFiniteFields
