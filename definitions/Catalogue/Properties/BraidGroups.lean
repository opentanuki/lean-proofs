import Catalogue.BraidGroups
import Catalogue.Properties.Families.InfiniteFinitelyGeneratedGroups

/-! The properties of the braid groups `B_n` that the record O000878 asserts.

* `B_n` is infinite for `n ≥ 2` (`infinite`), since the homomorphism to the integers that sends
  every generator to `1` is onto.
* `B_n` is cyclic and abelian for `n ≤ 2` (`isCyclicGroup`, `isCommutative`), and not abelian for
  `n ≥ 3` (`not_isCommutative`), since the images of `σ_1` and `σ_2` in `S_n` do not commute.
* `B_n` is not solvable for `n ≥ 3` (`not_isSolvableGroup`): for `n ≥ 5` it maps onto `S_n`, and
  for `n = 3, 4` the homomorphism to `SL_2(ℤ)` that sends `σ_i` to `[[1, 1], [0, 1]]` for odd `i`
  and to `[[1, 0], [-1, 1]]` for even `i` sends `σ_1^2` and `σ_2^{-2}` to `[[1, 2], [0, 1]]` and
  `[[1, 0], [2, 1]]`, which generate a free subgroup of rank `2`.

The generators `σ_1, …, σ_{n-1}` are numbered from `0` in Lean. -/

namespace Catalogue.BraidGroups

open Catalogue.Properties Catalogue.Properties.InfiniteGroups

/-- The matrix `T ≔ [[1, 1], [0, 1]]` of `SL_2(ℤ)`. -/
def braidT : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The matrix `L ≔ [[1, 0], [-1, 1]]` of `SL_2(ℤ)`. -/
def braidL : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; -1, 1], by simp [Matrix.det_fin_two]⟩

/-- The matrices `T` and `L` satisfy the braid relation `TLT = LTL`. -/
theorem braidT_braidL : braidT * braidL * braidT = braidL * braidT * braidL := by
  refine Subtype.ext ?_
  change (!![1, 1; 0, 1] * !![1, 0; -1, 1] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) =
    !![1, 0; -1, 1] * !![1, 1; 0, 1] * !![1, 0; -1, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

theorem braidT_sq : braidT ^ 2 = pingPongMatrix 0 := by
  rw [pow_two]
  refine Subtype.ext ?_
  change (!![1, 1; 0, 1] * !![1, 1; 0, 1] : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 2; 0, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- The matrix `[[1, 0], [1, 1]]` of `SL_2(ℤ)`, the inverse of `L`. -/
def braidLInv : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

theorem braidL_inv_sq : braidL⁻¹ ^ 2 = pingPongMatrix 1 := by
  have hinv : braidL⁻¹ = braidLInv := by
    refine inv_eq_of_mul_eq_one_right (Subtype.ext ?_)
    change (!![1, 0; -1, 1] * !![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) = 1
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  rw [hinv, pow_two]
  refine Subtype.ext ?_
  change (!![1, 0; 1, 1] * !![1, 0; 1, 1] : Matrix (Fin 2) (Fin 2) ℤ) = !![1, 0; 2, 1]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

/-- The images `T` of the generators with an even index and `L` of those with an odd index (in
the numbering from `0`). -/
def parityImage (m : ℕ) (i : Fin m) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  if (i : ℕ) % 2 = 0 then braidT else braidL

/-- Let `m ≤ 3`. Then the images `parityImage m` satisfy the braid relations of the Coxeter matrix
of type `A_m`: adjacent generators go to `T` and `L`, and generators that are not adjacent have
indices of the same parity. -/
theorem braidRelations_parity {m : ℕ} (hm : m ≤ 3) :
    BraidRelations (CoxeterMatrix.A m) (parityImage m) := by
  intro i j hij _
  simp only [CoxeterMatrix.A, Matrix.of_apply, hij, ↓reduceIte]
  have hij' : (i : ℕ) ≠ j := fun h => hij (Fin.ext h)
  have hi := i.isLt
  have hj := j.isLt
  split_ifs with h
  · simp only [LieGroups.alternatingProduct, mul_one, ← mul_assoc, parityImage]
    split_ifs <;> first | omega | exact braidT_braidL | exact braidT_braidL.symm
  · simp only [LieGroups.alternatingProduct, mul_one]
    have : parityImage m i = parityImage m j := by
      simp only [parityImage]
      split_ifs <;> first | rfl | omega
    rw [this]

/-- The homomorphism from the braid group of type `A_m`, `m ≤ 3`, to `SL_2(ℤ)` with the images
`parityImage m`. -/
def braidSL {m : ℕ} (hm : m ≤ 3) : ArtinGroups (CoxeterMatrix.A m) →* Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  artinLift _ _ (braidRelations_parity hm)

/-- Let `m ≥ 2`. The homomorphism from the free group on two generators to the Artin group of
type `A_m` that sends them to `σ_1^2` and `σ_2^{-2}`. -/
def braidFreeEmbedding {m : ℕ} (hm2 : 2 ≤ m) : FreeGroup (Fin 2) →* ArtinGroups (CoxeterMatrix.A m) :=
  FreeGroup.lift ![PresentedGroup.of ⟨0, by omega⟩ ^ 2, (PresentedGroup.of ⟨1, by omega⟩)⁻¹ ^ 2]

/-- Let `2 ≤ m ≤ 3`. Then the Artin group of type `A_m` is not solvable, since `σ_1^2` and
`σ_2^{-2}` generate a free subgroup of rank `2`. -/
theorem not_isSolvableGroup_small {m : ℕ} (hm2 : 2 ≤ m) (hm : m ≤ 3) :
    ¬ IsSolvableGroup (ArtinGroups (CoxeterMatrix.A m)) := by
  have h0 : parityImage m ⟨0, by omega⟩ = braidT := by simp [parityImage]
  have h1 : parityImage m ⟨1, by omega⟩ = braidL := by simp [parityImage]
  have hcomp : (braidSL hm).comp (braidFreeEmbedding hm2) = FreeGroup.lift pingPongMatrix := by
    refine FreeGroup.ext_hom _ _ (Fin.forall_fin_two.mpr ⟨?_, ?_⟩)
    · rw [MonoidHom.comp_apply, braidFreeEmbedding, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of, Matrix.cons_val_zero, map_pow, braidSL, artinLift_of, h0,
        braidT_sq]
    · rw [MonoidHom.comp_apply, braidFreeEmbedding, FreeGroup.lift_apply_of,
        FreeGroup.lift_apply_of, Matrix.cons_val_one, Matrix.cons_val_zero, map_pow, map_inv,
        braidSL, artinLift_of, h1, braidL_inv_sq]
  have hinj : Function.Injective (braidFreeEmbedding hm2) := by
    have h : Function.Injective ((braidSL hm).comp (braidFreeEmbedding hm2)) :=
      hcomp ▸ pingPong_injective
    exact Function.Injective.of_comp h
  intro h
  have : Group.IsSolvable (ArtinGroups (CoxeterMatrix.A m)) := h
  exact freeGroup_not_isSolvable (le_refl 2) (Group.isSolvable_of_isSolvable_injective hinj)

/-- Let `n ≥ 2`. Then the braid group `B_n` is infinite. -/
theorem infinite {n : ℕ} (hn : 2 ≤ n) : Infinite (BraidGroups n) := by
  have : Nonempty (Fin (n - 1)) := ⟨⟨0, by omega⟩⟩
  exact artinGroups_infinite _

/-- Let `n ≤ 2`. Then the braid group `B_n` is cyclic: it is generated by `σ_1` for `n = 2` and is
trivial for `n ≤ 1`. -/
theorem isCyclicGroup {n : ℕ} (hn : n ≤ 2) : IsCyclicGroup (BraidGroups n) := by
  have : Subsingleton (Fin (n - 1)) :=
    ⟨fun a b => Fin.ext (by have := a.isLt; have := b.isLt; omega)⟩
  exact isCyclic_of_closure_range _ (PresentedGroup.closure_range_of _)

/-- Let `n ≤ 2`. Then the braid group `B_n` is abelian. -/
theorem isCommutative {n : ℕ} (hn : n ≤ 2) : IsCommutative (BraidGroups n) := by
  have : IsCyclic (BraidGroups n) := isCyclicGroup hn
  exact IsCyclic.isMulCommutative

/-- Let `n ≥ 3`. Then the braid group `B_n` is not abelian, since the images of `σ_1` and `σ_2`
in the symmetric group `S_n` are the transpositions `(1 2)` and `(2 3)`, which do not commute. -/
theorem not_isCommutative {n : ℕ} (hn : 3 ≤ n) : ¬ IsCommutative (BraidGroups n) := by
  intro h
  have := congrArg (fun g => braidPerm (n - 1) g (Fin.castSucc ⟨0, by omega⟩))
    (h.is_comm.comm (PresentedGroup.of ⟨0, by omega⟩) (PresentedGroup.of ⟨1, by omega⟩))
  simp only [map_mul, braidPerm, artinLift_of, Equiv.Perm.mul_apply] at this
  simp [Equiv.swap_apply_def, Fin.ext_iff] at this

/-- Let `n ≥ 3`. Then the braid group `B_n` is not solvable. -/
theorem not_isSolvableGroup {n : ℕ} (hn : 3 ≤ n) : ¬ IsSolvableGroup (BraidGroups n) := by
  rcases Nat.lt_or_ge (n - 1) 4 with hm | hm
  · exact not_isSolvableGroup_small (by omega) (by omega)
  · intro h
    have : Group.IsSolvable (BraidGroups n) := h
    refine Equiv.Perm.not_isSolvable (Fin (n - 1 + 1)) ?_
      (Group.isSolvable_of_surjective (braidPerm_surjective (n - 1)))
    rw [Cardinal.mk_fin]
    exact_mod_cast (by omega : 5 ≤ n - 1 + 1)

end Catalogue.BraidGroups
