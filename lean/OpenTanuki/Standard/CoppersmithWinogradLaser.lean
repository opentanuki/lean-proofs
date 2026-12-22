import OpenTanuki.Standard.CoppersmithWinograd
import OpenTanuki.Standard.Laser
import OpenTanuki.Tensor.PowerIndex

/-! The blocks in a Kronecker power of the simple Coppersmith–Winograd tensor
are indexed by the positions of zero coordinates. A balanced induced matching
of partitions restricts the tensor to independent square matrix multiplications. -/

namespace OpenTanuki

open Finset Tensor

variable {F : Type*} [Field F] {q L d : ℕ}

/-- Every position is in exactly one of the three parts. -/
def IsPartitionTriple (A B C : Finset (Fin L)) : Prop :=
  ∀ i : Fin L, (i ∈ A ∧ i ∉ B ∧ i ∉ C) ∨ (i ∉ A ∧ i ∈ B ∧ i ∉ C) ∨ (i ∉ A ∧ i ∉ B ∧ i ∈ C)

instance (A B C : Finset (Fin L)) : Decidable (IsPartitionTriple A B C) :=
  inferInstanceAs (Decidable (∀ i : Fin L, (i ∈ A ∧ i ∉ B ∧ i ∉ C) ∨
    (i ∉ A ∧ i ∈ B ∧ i ∉ C) ∨ (i ∉ A ∧ i ∉ B ∧ i ∈ C)))

private def zeroPositions (w : Fin L → Fin (q + 1)) : Finset (Fin L) := univ.filter fun j => w j = 0

private theorem coppersmithWinograd_pow_support (q L : ℕ)
    {x y z : Fin ((q + 1) ^ L)}
    (h : (coppersmithWinograd (R := F) q).kronPow L x y z ≠ 0) :
    IsPartitionTriple (zeroPositions (powerIndex (q + 1) L x))
      (zeroPositions (powerIndex (q + 1) L y)) (zeroPositions (powerIndex (q + 1) L z)) := by
  let e := powerIndex (q + 1) L
  have he := kronPow_apply_powerIndex_symm (coppersmithWinograd (R := F) q) L (e x) (e y) (e z)
  simp only [Equiv.symm_apply_apply, e] at he
  rw [he] at h
  intro i
  have hi := prod_ne_zero_iff.mp h i (mem_univ i)
  simp only [coppersmithWinograd] at hi
  split at hi
  · rename_i hpos
    simpa [zeroPositions, and_assoc] using
      (show (e x i = 0 ∧ e y i ≠ 0 ∧ e z i ≠ 0) ∨
          (e x i ≠ 0 ∧ e y i = 0 ∧ e z i ≠ 0) ∨ (e x i ≠ 0 ∧ e y i ≠ 0 ∧ e z i = 0) from by
        rcases hpos with hA | hB | hC <;> aesop)
  · exact False.elim (hi rfl)

private def blockWord {S T : Finset (Fin L)} (s : S → Fin q) (t : T → Fin q) :
    Fin L → Fin (q + 1) :=
  fun j => if hs : j ∈ S then (s ⟨j, hs⟩).succ else if ht : j ∈ T then (t ⟨j, ht⟩).succ else 0

private theorem zeroPositions_blockWord {S T U : Finset (Fin L)} (s : S → Fin q) (t : T → Fin q)
    (h : ∀ j, j ∈ U ↔ j ∉ S ∧ j ∉ T) : zeroPositions (blockWord s t) = U := by
  ext j
  have hm : j ∈ zeroPositions (blockWord s t) ↔ blockWord s t j = 0 :=
    ⟨fun hj => (mem_filter.mp hj).2, fun hj => mem_filter.mpr ⟨mem_univ j, hj⟩⟩
  rw [hm, h]
  by_cases hs : j ∈ S
  · simp [blockWord, hs]
  · by_cases ht : j ∈ T <;> simp [blockWord, hs, ht]

private theorem blockWord_product {A B C : Finset (Fin L)} (hpart : IsPartitionTriple A B C)
    (x x' : B → Fin q) (y y' : C → Fin q) (z z' : A → Fin q) :
    (∏ j, coppersmithWinograd (R := F) q (blockWord x y j) (blockWord y' z j) (blockWord x' z' j)) =
      if x = x' ∧ y = y' ∧ z = z' then 1 else 0 := by
  classical
  let f (j : Fin L) := coppersmithWinograd (R := F) q
    (blockWord x y j) (blockWord y' z j) (blockWord x' z' j)
  have hA (j : A) : f j = if z j = z' j then 1 else 0 := by
    have h := hpart j
    have hB : j.val ∉ B := by aesop
    have hC : j.val ∉ C := by aesop
    simp [f, coppersmithWinograd, blockWord, j.property, hB, hC, eq_comm]
  have hB (j : B) : f j = if x j = x' j then 1 else 0 := by
    have h := hpart j
    have hA : j.val ∉ A := by aesop
    have hC : j.val ∉ C := by aesop
    simp [f, coppersmithWinograd, blockWord, j.property, hA, hC, eq_comm]
  have hC (j : C) : f j = if y j = y' j then 1 else 0 := by
    have h := hpart j
    have hA : j.val ∉ A := by aesop
    have hB : j.val ∉ B := by aesop
    simp [f, coppersmithWinograd, blockWord, j.property, hA, hB, eq_comm]
  change (∏ j, f j) = _
  by_cases he : x = x' ∧ y = y' ∧ z = z'
  · rw [ite_eq_left he]
    apply prod_eq_one
    intro j _
    rcases hpart j with hj | hj | hj
    · simpa [he.2.2] using hA ⟨j, hj.1⟩
    · simpa [he.1] using hB ⟨j, hj.2.1⟩
    · simpa [he.2.1] using hC ⟨j, hj.2.2⟩
  · rw [ite_eq_right he]
    by_contra hn
    apply he
    have hz (j : Fin L) := prod_ne_zero_iff.mp hn j (mem_univ j)
    refine ⟨funext fun j => ?_, funext fun j => ?_, funext fun j => ?_⟩
    · have hh := hz j
      rw [hB j] at hh
      by_contra hn'
      exact hh (ite_eq_right hn')
    · have hh := hz j
      rw [hC j] at hh
      by_contra hn'
      exact hh (ite_eq_right hn')
    · have hh := hz j
      rw [hA j] at hh
      by_contra hn'
      exact hh (ite_eq_right hn')

private noncomputable def partEquiv (q : ℕ) (A : Finset (Fin L)) (hA : A.card = d) :
    (A → Fin q) ≃ Fin (q ^ d) :=
  Fintype.equivFinOfCardEq (by simp [hA])

/-- A balanced induced matching of partitions in a Coppersmith–Winograd power
gives the indicated bound on the exponent of matrix multiplication. -/
theorem coppersmithWinograd_laser (F : Type*) [Field F] {q L d : ℕ} (hq : 0 < q)
    {ι : Type*} [Fintype ι] (A B C : ι → Finset (Fin L))
    (hA : ∀ i, (A i).card = d) (hB : ∀ i, (B i).card = d) (hC : ∀ i, (C i).card = d)
    (hm : IsInducedMatching IsPartitionTriple A B C) :
    (Fintype.card ι : ℝ) * (q : ℝ) ^ ((d : ℝ) * matMulExponent F) ≤ ((q + 2 : ℕ) : ℝ) ^ L := by
  classical
  let T := (coppersmithWinograd (R := F) q).kronPow L
  let e := powerIndex (q + 1) L
  let label (i : Fin ((q + 1) ^ L)) := zeroPositions (e i)
  let eA (i : ι) := (partEquiv q (A i) (hA i)).symm
  let eB (i : ι) := (partEquiv q (B i) (hB i)).symm
  let eC (i : ι) := (partEquiv q (C i) (hC i)).symm
  let x (i : ι) (j : Fin (q ^ d * q ^ d)) :=
    e.symm (blockWord (eB i (finProdFinEquiv.symm j).1) (eC i (finProdFinEquiv.symm j).2))
  let y (i : ι) (j : Fin (q ^ d * q ^ d)) :=
    e.symm (blockWord (eC i (finProdFinEquiv.symm j).1) (eA i (finProdFinEquiv.symm j).2))
  let z (i : ι) (j : Fin (q ^ d * q ^ d)) :=
    e.symm (blockWord (eB i (finProdFinEquiv.symm j).1) (eA i (finProdFinEquiv.symm j).2))
  have hpart (i : ι) : IsPartitionTriple (A i) (B i) (C i) := (hm.2.2.2 i i i).2 ⟨rfl, rfl⟩
  have hx (i : ι) (j : Fin (q ^ d * q ^ d)) : label (x i j) = A i := by
    simp only [label, x, Equiv.apply_symm_apply]
    apply zeroPositions_blockWord
    intro t
    rcases hpart i t with ht | ht | ht <;> simp [ht.1, ht.2.1, ht.2.2]
  have hy (i : ι) (j : Fin (q ^ d * q ^ d)) : label (y i j) = B i := by
    simp only [label, y, Equiv.apply_symm_apply]
    apply zeroPositions_blockWord
    intro t
    rcases hpart i t with ht | ht | ht <;> simp [ht.1, ht.2.1, ht.2.2]
  have hz (i : ι) (j : Fin (q ^ d * q ^ d)) : label (z i j) = C i := by
    simp only [label, z, Equiv.apply_symm_apply]
    apply zeroPositions_blockWord
    intro t
    rcases hpart i t with ht | ht | ht <;> simp [ht.1, ht.2.1, ht.2.2]
  have hblock (i : ι) : T.reindex (x i) (y i) (z i) = matMul (q ^ d) (q ^ d) (q ^ d) := by
    funext a b c
    obtain ⟨⟨a₁, a₂⟩, rfl⟩ := finProdFinEquiv.surjective a
    obtain ⟨⟨b₁, b₂⟩, rfl⟩ := finProdFinEquiv.surjective b
    obtain ⟨⟨c₁, c₂⟩, rfl⟩ := finProdFinEquiv.surjective c
    simp only [reindex, T, x, y, z, Equiv.symm_apply_apply, e, kronPow_apply_powerIndex_symm, matMul_apply]
    rw [blockWord_product (hpart i)]
    simp [eA, eB, eC]
  have hdeg := (coppersmithWinograd_hasPolynomialDegeneration F q).kronPow L
  have h := hdeg.borderRankLE.laser_of_inducedMatching
    (m := fun _ : ι => q ^ d) (n := fun _ : ι => q ^ d) (p := fun _ : ι => q ^ d)
    (fun _ => pow_pos hq _) (fun _ => pow_pos hq _) (fun _ => pow_pos hq _) label label label
    IsPartitionTriple (fun _ _ _ => coppersmithWinograd_pow_support q L) A B C hm x y z hx hy hz hblock
  have he : ((q ^ d * q ^ d * q ^ d : ℕ) : ℝ) ^ (matMulExponent F / 3) =
      (q : ℝ) ^ ((d : ℝ) * matMulExponent F) := by
    have hq' : ((q ^ d * q ^ d * q ^ d : ℕ) : ℝ) = (q : ℝ) ^ (3 * d) := by
      push_cast
      rw [pow_mul]
      ring
    rw [hq', ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 1
    push_cast
    ring
  simpa only [he, sum_const, card_univ, nsmul_eq_mul, Nat.cast_pow] using h

end OpenTanuki
