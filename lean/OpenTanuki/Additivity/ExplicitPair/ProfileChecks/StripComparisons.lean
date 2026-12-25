import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk00
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk01
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk02
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk03
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk04
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk05
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk06
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk07
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk08
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk09
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk10
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk11
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk12
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk13
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk14
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk15
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk16
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk17
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk18
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk19
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk20
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk21
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk22
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk23
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk24
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk25
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk26
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk27
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk28
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk29
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk30
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk31
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk32
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk33
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk34
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk35
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk36
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk37
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk38
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk39
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk40
import OpenTanuki.Additivity.ExplicitPair.ProfileChecks.StripData.Chunk41

/-!
# Profile checks: the strip comparisons for all strip profiles

The `1020` strip profiles are the profiles `p` with `p₀ ≤ p₁` that are neither projection profiles
nor pass the restricted tangent test with the Jacobian bound `1851`. For each of them a certificate
in the modules `StripData/Chunk*.lean` is accepted by `checkProfile`, so by `checkProfile_sound`
each strip profile passes the strip comparison whenever `J(n, q) ≥ 1851`,
`J((8, 11, 25), q) ≥ 2200` and `J((10, 10, 22), q) ≥ 2116` (`stripComparison_of_mem`). The
certificates use no retained mode for `1013` profiles, mode 1 for `(0, 8, 0)`, `(0, 9, 0)`,
`(0, 9, 1)` and `(1, 9, 0)`, and mode 2 for `(0, 0, 9)`, `(0, 0, 10)` and `(0, 1, 10)`.
-/

namespace OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-- The certificates of all strip profiles, in lexicographic order of the profiles. -/
noncomputable def stripCertificates : List (List (List ℕ)) :=
  stripChunk00 ++ stripChunk01 ++ stripChunk02 ++ stripChunk03 ++ stripChunk04 ++ stripChunk05 ++
  stripChunk06 ++ stripChunk07 ++ stripChunk08 ++ stripChunk09 ++ stripChunk10 ++ stripChunk11 ++
  stripChunk12 ++ stripChunk13 ++ stripChunk14 ++ stripChunk15 ++ stripChunk16 ++ stripChunk17 ++
  stripChunk18 ++ stripChunk19 ++ stripChunk20 ++ stripChunk21 ++ stripChunk22 ++ stripChunk23 ++
  stripChunk24 ++ stripChunk25 ++ stripChunk26 ++ stripChunk27 ++ stripChunk28 ++ stripChunk29 ++
  stripChunk30 ++ stripChunk31 ++ stripChunk32 ++ stripChunk33 ++ stripChunk34 ++ stripChunk35 ++
  stripChunk36 ++ stripChunk37 ++ stripChunk38 ++ stripChunk39 ++ stripChunk40 ++ stripChunk41

/-- The certificates are those of the strip profiles, in order. -/
theorem stripCertificates_profiles : stripCertificates.map certProfile = stripProfiles := by
  decide +kernel

/-- Every certificate is accepted. -/
theorem stripCertificates_check : stripCertificates.all checkProfile = true := by
  simp only [stripCertificates, List.all_append, stripChunk00_check, stripChunk01_check, stripChunk02_check, stripChunk03_check,
    stripChunk04_check, stripChunk05_check, stripChunk06_check, stripChunk07_check,
    stripChunk08_check, stripChunk09_check, stripChunk10_check, stripChunk11_check,
    stripChunk12_check, stripChunk13_check, stripChunk14_check, stripChunk15_check,
    stripChunk16_check, stripChunk17_check, stripChunk18_check, stripChunk19_check,
    stripChunk20_check, stripChunk21_check, stripChunk22_check, stripChunk23_check,
    stripChunk24_check, stripChunk25_check, stripChunk26_check, stripChunk27_check,
    stripChunk28_check, stripChunk29_check, stripChunk30_check, stripChunk31_check,
    stripChunk32_check, stripChunk33_check, stripChunk34_check, stripChunk35_check,
    stripChunk36_check, stripChunk37_check, stripChunk38_check, stripChunk39_check,
    stripChunk40_check, stripChunk41_check,
    Bool.and_self]

/-- Every strip profile passes the strip comparison whenever `J₀ ≥ 1851`, `J₁ ≥ 2200` and
`J₂ ≥ 2116`, where `J₀`, `J₁` and `J₂` are lower bounds for the transcendence degrees of the entries
of generic sums of `53` pure tensors in the formats `12 × 12 × 13`, `8 × 11 × 25` and
`10 × 10 × 22`. -/
theorem stripComparison_of_mem {J₀ J₁ J₂ : ℕ} (h₀ : 1851 ≤ J₀) (h₁ : 2200 ≤ J₁) (h₂ : 2116 ≤ J₂) :
    ∀ p ∈ stripProfiles, StripComparison J₀ J₁ J₂ p := by
  intro p hp
  rw [← stripCertificates_profiles] at hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  exact checkProfile_sound (List.all_eq_true.1 stripCertificates_check c hc) h₀ h₁ h₂

end OpenTanuki.Additivity.ExplicitPair.ProfileCheck
