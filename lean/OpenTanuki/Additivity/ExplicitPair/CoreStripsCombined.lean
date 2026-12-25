import OpenTanuki.Additivity.ExplicitPair.CoreStrips
import OpenTanuki.Additivity.ExplicitPair.StripBounds.CombinedRecurrence
import OpenTanuki.Additivity.ExplicitPair.StripBounds.CombinedImageData

/-!
# The explicit pair: strip profiles closed with combined pair bounds and seeds from quotient boxes

Fix a side `s` and maps `L_0`, `L_1`, `L_2` over the algebraic closure `F` of `ℚ(z)`, of rank
profile `p = (rank L_0, rank L_1, rank L_2)`, and write `D(p) = ∑ p_i (2 n_i - p_i)` with
`n = (12, 12, 13)`. The generic modified core of side `s` with maps `L_i` has rank at least `27`
over `F` as soon as the frozen derivative in the directions of all factors has rank greater than
`26 (37 - 2) + D(p)` (`le_tensorRank_genericModifiedCore_of_frozenFull`).

For a pair bound below the gains (`StripBounds/CombinedRecurrence.lean`), an accepted certificate
of the recurrence of restored images with that pair bound and the seeds from quotient boxes proves
this rank bound for its profile (`le_tensorRank_genericModifiedCore_of_checkSeededImage`). The
combined pair bounds stay below the gains, so the certificates of
`StripBounds/CombinedImageData.lean` give the rank bound `27` for the `754` strip profiles of
`ProfileCheck.combinedImageProfiles`
(`le_tensorRank_genericModifiedCore_of_mem_combinedImageProfiles`).

The other `266` strip profiles form the list `ProfileCheck.combinedUncoveredProfiles`. The rank
bound `27` for their generic modified cores implies the rank bound for all strip profiles
(`le_tensorRank_of_mem_stripProfiles_of_combinedUncovered`), hence the generic form of assertion 1
(`genericAssertion₁_of_combinedUncovered`).
-/

namespace OpenTanuki.Additivity.ExplicitPair.Explicit

open Matrix OpenTanuki OpenTanuki.Additivity.ExplicitPair.StripBound

/-- An accepted certificate of the recurrence of restored images with seeds from quotient boxes,
for a pair bound below the gains, closes its profile. Let `L_i` be maps over the algebraic closure
`F` of `ℚ(z)` whose rank profile is the profile of the certificate. Then the generic modified core
of either side with maps `L_i` has rank at least `27` over `F`. -/
theorem le_tensorRank_genericModifiedCore_of_checkSeededImage
    {pair : ProfileCheck.Profile → ℕ → ℕ → ℕ → ℕ → ℕ} (hB : PairBoundBelowGains pair)
    (s : Fin 2) (L₀ : Matrix (Fin 12) (Fin 12) GenericField)
    (L₁ : Matrix (Fin 12) (Fin 12) GenericField) (L₂ : Matrix (Fin 13) (Fin 13) GenericField)
    {cert : List (List ℕ)} (h : ProfileCheck.checkSeededImage pair cert = true)
    (hp : ProfileCheck.certProfile cert = (L₀.rank, L₁.rank, L₂.rank)) :
    27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂) :=
  le_tensorRank_genericModifiedCore_of_frozenFull s L₀ L₁ L₂
    (threshold_lt_rank_frozenFull_of_checkSeededImage hB s
      (Params.modeMaps (S := explicitShape) L₀ L₁ L₂) h hp)

/-- Generic modified cores of the strip profiles closed with combined pair bounds. Let `L_i` be
maps over the algebraic closure `F` of `ℚ(z)` whose rank profile `(rank L_0, rank L_1, rank L_2)`
is one of the `754` profiles of `ProfileCheck.combinedImageProfiles`. Then the generic modified
core of either side with maps `L_i` has rank at least `27` over `F`. -/
theorem le_tensorRank_genericModifiedCore_of_mem_combinedImageProfiles (s : Fin 2)
    (L₀ : Matrix (Fin 12) (Fin 12) GenericField) (L₁ : Matrix (Fin 12) (Fin 12) GenericField)
    (L₂ : Matrix (Fin 13) (Fin 13) GenericField)
    (h : (L₀.rank, L₁.rank, L₂.rank) ∈ ProfileCheck.combinedImageProfiles) :
    27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂) := by
  obtain ⟨cert, hc, hp⟩ := ProfileCheck.exists_checkSeededImage_of_mem_combinedImageProfiles h
  exact le_tensorRank_genericModifiedCore_of_checkSeededImage combinedPair_belowGains s L₀ L₁ L₂
    hc hp

/-- The strip profiles closed with combined pair bounds are `754` of the `1020` strip profiles,
and the other `266` are those of `ProfileCheck.combinedUncoveredProfiles`: the list of strip
profiles is a permutation of the concatenation of the two lists, of lengths `754` and `266`. -/
theorem combinedImageProfiles_cover :
    ProfileCheck.combinedImageProfiles.length = 754 ∧
      ProfileCheck.combinedUncoveredProfiles.length = 266 ∧
      ProfileCheck.stripProfiles.Perm
        (ProfileCheck.combinedImageProfiles ++ ProfileCheck.combinedUncoveredProfiles) :=
  ⟨ProfileCheck.combinedImageProfiles_length, ProfileCheck.combinedUncoveredProfiles_length,
    ProfileCheck.stripProfiles_perm_combined⟩

/-- The strip profiles up to those not closed with combined pair bounds. Suppose that every generic
modified core of either side whose maps have a rank profile in
`ProfileCheck.combinedUncoveredProfiles` has rank at least `27` over the algebraic closure `F` of
`ℚ(z)`. Then so does every generic modified core whose maps have a strip profile. -/
theorem le_tensorRank_of_mem_stripProfiles_of_combinedUncovered
    (hrest : ∀ (s : Fin 2) (L₀ : Matrix (Fin 12) (Fin 12) GenericField)
      (L₁ : Matrix (Fin 12) (Fin 12) GenericField) (L₂ : Matrix (Fin 13) (Fin 13) GenericField),
      (L₀.rank, L₁.rank, L₂.rank) ∈ ProfileCheck.combinedUncoveredProfiles →
      27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂))
    (s : Fin 2) (L₀ : Matrix (Fin 12) (Fin 12) GenericField)
    (L₁ : Matrix (Fin 12) (Fin 12) GenericField) (L₂ : Matrix (Fin 13) (Fin 13) GenericField)
    (h : (L₀.rank, L₁.rank, L₂.rank) ∈ ProfileCheck.stripProfiles) :
    27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂) := by
  rcases ProfileCheck.mem_combinedImageProfiles_or_mem_combinedUncoveredProfiles h with h | h
  · exact le_tensorRank_genericModifiedCore_of_mem_combinedImageProfiles s L₀ L₁ L₂ h
  · exact hrest s L₀ L₁ L₂ h

/-- The generic form of assertion 1 up to the strip profiles not closed with combined pair bounds.
If every generic modified core of either side whose maps have a rank profile in
`ProfileCheck.combinedUncoveredProfiles` has rank at least `27` over the algebraic closure of
`ℚ(z)`, then the generic form of assertion 1 holds. -/
theorem genericAssertion₁_of_combinedUncovered
    (hrest : ∀ (s : Fin 2) (L₀ : Matrix (Fin 12) (Fin 12) GenericField)
      (L₁ : Matrix (Fin 12) (Fin 12) GenericField) (L₂ : Matrix (Fin 13) (Fin 13) GenericField),
      (L₀.rank, L₁.rank, L₂.rank) ∈ ProfileCheck.combinedUncoveredProfiles →
      27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂)) :
    GenericAssertion₁ :=
  genericAssertion₁_of_sortedStrips (le_tensorRank_of_mem_stripProfiles_of_combinedUncovered hrest)

end OpenTanuki.Additivity.ExplicitPair.Explicit
