import OpenTanuki.Standard.CoppersmithWinogradLaser

/-! Six mutually isolated blocks in the sixth Kronecker power of the simple
Coppersmith–Winograd tensor with `q = 28` give `ω ≤ 14/5` over every field. -/

namespace OpenTanuki

open Finset

private def firstParts : Fin 6 → Finset (Fin 6) :=
  ![{3, 5}, {0, 1}, {0, 4}, {2, 4}, {2, 5}, {1, 3}]

private def secondParts : Fin 6 → Finset (Fin 6) :=
  ![{1, 2}, {4, 5}, {2, 3}, {0, 5}, {0, 1}, {2, 4}]

private def thirdParts : Fin 6 → Finset (Fin 6) :=
  ![{0, 4}, {2, 3}, {1, 5}, {1, 3}, {3, 4}, {0, 5}]

private theorem partSizes :
    (∀ j, (firstParts j).card = 2) ∧ (∀ j, (secondParts j).card = 2) ∧ (∀ j, (thirdParts j).card = 2) := by
  decide +kernel

private instance (i j : Fin 6) : Decidable (∀ l : Fin 6,
    IsPartitionTriple (firstParts i) (secondParts j) (thirdParts l) ↔ j = i ∧ l = i) :=
  inferInstance

private theorem crossPartitions (i : Fin 6) : ∀ j l,
    IsPartitionTriple (firstParts i) (secondParts j) (thirdParts l) ↔ j = i ∧ l = i := by
  fin_cases i <;> decide +kernel

private theorem partitionMatching : IsInducedMatching IsPartitionTriple firstParts secondParts thirdParts := by
  refine ⟨?_, ?_, ?_, crossPartitions⟩
  · change ∀ i j : Fin 6, firstParts i = firstParts j → i = j
    intro i
    fin_cases i <;> decide +kernel
  · change ∀ i j : Fin 6, secondParts i = secondParts j → i = j
    intro i
    fin_cases i <;> decide +kernel
  · change ∀ i j : Fin 6, thirdParts i = thirdParts j → i = j
    intro i
    fin_cases i <;> decide +kernel

/-- The sixth-power laser restriction of the simple Coppersmith–Winograd tensor
gives `ω ≤ 14/5`. -/
theorem matMulExponent_le_fourteen_fifths (F : Type*) [Field F] :
    matMulExponent F ≤ (14 : ℝ) / 5 := by
  have h : (6 : ℝ) * (28 : ℝ) ^ (2 * matMulExponent F) ≤ (30 : ℝ) ^ (6 : ℕ) := by
    simpa only [Fintype.card_fin, Nat.reduceAdd, Nat.cast_ofNat] using
      coppersmithWinograd_laser F (q := 28) (by decide) firstParts secondParts thirdParts
        partSizes.1 partSizes.2.1 partSizes.2.2 partitionMatching
  have hp : (((28 : ℝ) ^ ((28 : ℝ) / 5)) ^ (5 : ℕ)) = (28 : ℝ) ^ (28 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    convert Real.rpow_natCast (28 : ℝ) 28 using 2
    norm_num
  have hnum : (30 : ℝ) ^ (6 : ℕ) ≤ 6 * (28 : ℝ) ^ ((28 : ℝ) / 5) := by
    apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5 ≠ 0)).1
    rw [← pow_mul, mul_pow, hp]
    norm_num
  by_contra! hn
  have he : (28 : ℝ) ^ ((28 : ℝ) / 5) < (28 : ℝ) ^ (2 * matMulExponent F) :=
    (Real.rpow_lt_rpow_left_iff (by norm_num)).2 (by linarith)
  exact (hnum.trans_lt (mul_lt_mul_of_pos_left he (by norm_num))).not_ge h

/-- The finite laser restriction improves strictly on Strassen's exponent bound. -/
theorem matMulExponent_lt_logb_seven (F : Type*) [Field F] : matMulExponent F < Real.logb 2 7 := by
  refine (matMulExponent_le_fourteen_fifths F).trans_lt
    ((Real.lt_logb_iff_rpow_lt (by norm_num) (by norm_num)).2 ?_)
  apply (pow_lt_pow_iff_left₀ (by positivity) (by positivity) (by decide : 5 ≠ 0)).1
  have he : (((2 : ℝ) ^ ((14 : ℝ) / 5)) ^ (5 : ℕ)) = (2 : ℝ) ^ (14 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    convert Real.rpow_natCast (2 : ℝ) 14 using 2
    norm_num
  rw [he]
  norm_num

end OpenTanuki
