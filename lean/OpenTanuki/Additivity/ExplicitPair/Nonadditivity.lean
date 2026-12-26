import OpenTanuki.Additivity.ExplicitPair.CoreStripsCombined
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullRecurrence
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData
import OpenTanuki.Additivity.ExplicitPair.AgreementSystem

/-!
# The explicit pair: all strip profiles and the main theorem

Fix a side `s` and maps `L_0`, `L_1`, `L_2` over the algebraic closure `F` of `ℚ(z)`. The generic
modified core of side `s` with maps `L_i` has rank at least `27` over `F` as soon as an accepted
certificate of the recurrence of restored images, with a pair bound below the gains and the seeds
from quotient boxes, has the rank profile `(rank L_0, rank L_1, rank L_2)`
(`le_tensorRank_genericModifiedCore_of_checkSeededImage`).

The `1020` strip profiles split into two lists. The `754` profiles of
`ProfileCheck.combinedImageProfiles` have certificates with the combined pair bounds
(`StripBounds/CombinedImageData.lean`). The other `266` profiles, those of
`ProfileCheck.combinedUncoveredProfiles`, have certificates with the full pair bounds
`fullImagePair`, which add the joint bounds `augmented` and stay below the gains
(`StripBounds/FullRecurrence.lean`, `StripBounds/FullImageData.lean`). Hence every generic modified
core whose maps have a strip profile has rank at least `27` over `F`
(`le_tensorRank_genericModifiedCore_of_mem_stripProfiles`), and the generic form of assertion 1
holds (`genericAssertion₁`).

With assertion 2 (`Explicit.assertion₂`), this proves the main theorem without hypotheses
(`explicitTensor_main`). Over each of `ℚ`, `ℝ` and `ℂ`, each integer tensor `T_s` has rank in
`[2056, 2069]`, their direct sum has rank in `[4085, 4111]`, and
`R(T_0 ⊕ T_1) ≤ 4111 < 4112 ≤ R(T_0) + R(T_1)`. In particular the tensor rank over `ℂ` is not
additive on the pair `T_0, T_1` (`explicitTensor_not_additive`). The two tensors are given by closed
formulas with integer entries, so they form an explicit counterexample to Strassen's direct sum
conjecture.
-/

namespace OpenTanuki.Additivity.ExplicitPair

namespace Explicit

open Matrix OpenTanuki OpenTanuki.Additivity.ExplicitPair.StripBound

/-- Generic modified cores of the strip profiles not closed with combined pair bounds. Let `L_i` be
maps over the algebraic closure `F` of `ℚ(z)` whose rank profile `(rank L_0, rank L_1, rank L_2)`
is one of the `266` profiles of `ProfileCheck.combinedUncoveredProfiles`. Then the generic modified
core of either side with maps `L_i` has rank at least `27` over `F`. -/
theorem le_tensorRank_genericModifiedCore_of_mem_combinedUncoveredProfiles (s : Fin 2)
    (L₀ : Matrix (Fin 12) (Fin 12) GenericField) (L₁ : Matrix (Fin 12) (Fin 12) GenericField)
    (L₂ : Matrix (Fin 13) (Fin 13) GenericField)
    (h : (L₀.rank, L₁.rank, L₂.rank) ∈ ProfileCheck.combinedUncoveredProfiles) :
    27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂) := by
  obtain ⟨cert, hc, hp⟩ := ProfileCheck.exists_checkSeededImage_of_mem_combinedUncoveredProfiles h
  exact le_tensorRank_genericModifiedCore_of_checkSeededImage fullImagePair_belowGains s L₀ L₁ L₂
    hc hp

/-- Generic modified cores of all strip profiles. Let `L_i` be maps over the algebraic closure `F`
of `ℚ(z)` whose rank profile `(rank L_0, rank L_1, rank L_2)` is one of the `1020` strip profiles.
Then the generic modified core of either side with maps `L_i` has rank at least `27` over `F`. -/
theorem le_tensorRank_genericModifiedCore_of_mem_stripProfiles (s : Fin 2)
    (L₀ : Matrix (Fin 12) (Fin 12) GenericField) (L₁ : Matrix (Fin 12) (Fin 12) GenericField)
    (L₂ : Matrix (Fin 13) (Fin 13) GenericField)
    (h : (L₀.rank, L₁.rank, L₂.rank) ∈ ProfileCheck.stripProfiles) :
    27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂) :=
  le_tensorRank_of_mem_stripProfiles_of_combinedUncovered
    le_tensorRank_genericModifiedCore_of_mem_combinedUncoveredProfiles s L₀ L₁ L₂ h

/-- The generic form of assertion 1: every modified core with generic core entries has rank at
least `27` over the algebraic closure of `ℚ(z)`. -/
theorem genericAssertion₁ : GenericAssertion₁ :=
  genericAssertion₁_of_sortedStrips le_tensorRank_genericModifiedCore_of_mem_stripProfiles

end Explicit

/-- The main theorem. Over each of `ℚ`, `ℝ` and `ℂ`, each integer tensor `T_s` has rank in
`[2056, 2069]`, their direct sum has rank in `[4085, 4111]`, and
`R(T_0 ⊕ T_1) ≤ 4111 < 4112 ≤ R(T_0) + R(T_1)`. -/
theorem explicitTensor_main :
    (∀ s, 2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : ℚ)) ∧
        tensorRank (fun i j o => (explicitTensor s i j o : ℚ)) ≤ 2069) ∧
      (∀ s, 2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : ℝ)) ∧
        tensorRank (fun i j o => (explicitTensor s i j o : ℝ)) ≤ 2069) ∧
      (∀ s, 2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : ℂ)) ∧
        tensorRank (fun i j o => (explicitTensor s i j o : ℂ)) ≤ 2069) ∧
      (4085 ≤
          tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℚ)) ∧
        tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℚ)) ≤
          4111) ∧
      (4085 ≤
          tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℝ)) ∧
        tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℝ)) ≤
          4111) ∧
      (4085 ≤
          tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℂ)) ∧
        tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℂ)) ≤
          4111) ∧
      (tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℚ)) <
        tensorRank (fun i j o => (explicitTensor 0 i j o : ℚ)) +
          tensorRank (fun i j o => (explicitTensor 1 i j o : ℚ))) ∧
      (tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℝ)) <
        tensorRank (fun i j o => (explicitTensor 0 i j o : ℝ)) +
          tensorRank (fun i j o => (explicitTensor 1 i j o : ℝ))) ∧
      (tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℂ)) <
        tensorRank (fun i j o => (explicitTensor 0 i j o : ℂ)) +
          tensorRank (fun i j o => (explicitTensor 1 i j o : ℂ))) :=
  explicitTensor_main_of_genericAssertion₁ Explicit.genericAssertion₁

/-- Each integer tensor `T_s` has complex rank at least `2056`. -/
theorem explicitTensor_two_thousand_fifty_six_le (s : Fin 2) :
    2056 ≤ tensorRank (fun i j o => (explicitTensor s i j o : ℂ)) :=
  (explicitTensor_main.2.2.1 s).1

/-- The tensor rank over `ℂ` is not additive on the pair `T_0, T_1`:
`R(T_0 ⊕ T_1) < R(T_0) + R(T_1)`. -/
theorem explicitTensor_not_additive :
    tensorRank (fun i j o => ((explicitTensor 0).directSum (explicitTensor 1) i j o : ℂ)) <
      tensorRank (fun i j o => (explicitTensor 0 i j o : ℂ)) +
        tensorRank (fun i j o => (explicitTensor 1 i j o : ℂ)) :=
  explicitTensor_main.2.2.2.2.2.2.2.2

end OpenTanuki.Additivity.ExplicitPair
