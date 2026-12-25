import OpenTanuki.Additivity.ExplicitPair.StripBounds.CombinedImageData
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk00
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk01
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk02
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk03
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk04
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk05
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk06
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk07
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk08
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk09
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk10
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk11
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk12
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk13
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk14
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk15
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk16
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk17
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk18
import OpenTanuki.Additivity.ExplicitPair.StripBounds.FullImageData.Chunk19

/-!
# Strip bounds: certificates of the recurrence of restored images with full pair bounds

For each of the `266` strip profiles of `combinedUncoveredProfiles`, the recurrence of restored
images with the full pair bounds `fullImagePair` and the seeds from the quotient boxes exceeds
`26 (37 - 2) + D(p)`. The certificates, encoded as in `StripBounds/CombinedImageCheck.lean`, are
checked in the kernel in the modules `FullImageData/Chunk*.lean` (`fullImageCertificates_check`).
-/

namespace OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-- The certificates of the profiles of `combinedUncoveredProfiles`, in the same order. -/
noncomputable def fullImageCertificates : List (List (List ℕ)) :=
  fullImageChunk00 ++ fullImageChunk01 ++ fullImageChunk02 ++ fullImageChunk03 ++
  fullImageChunk04 ++ fullImageChunk05 ++ fullImageChunk06 ++ fullImageChunk07 ++
  fullImageChunk08 ++ fullImageChunk09 ++ fullImageChunk10 ++ fullImageChunk11 ++
  fullImageChunk12 ++ fullImageChunk13 ++ fullImageChunk14 ++ fullImageChunk15 ++
  fullImageChunk16 ++ fullImageChunk17 ++ fullImageChunk18 ++ fullImageChunk19

/-- The certificates are those of the strip profiles not covered with combined pair bounds, in
order. -/
theorem fullImageCertificates_profiles :
    fullImageCertificates.map certProfile = combinedUncoveredProfiles := by
  simp only [fullImageCertificates, List.map_append,
    fullImageChunk00_profiles, fullImageChunk01_profiles, fullImageChunk02_profiles,
    fullImageChunk03_profiles, fullImageChunk04_profiles, fullImageChunk05_profiles,
    fullImageChunk06_profiles, fullImageChunk07_profiles, fullImageChunk08_profiles,
    fullImageChunk09_profiles, fullImageChunk10_profiles, fullImageChunk11_profiles,
    fullImageChunk12_profiles, fullImageChunk13_profiles, fullImageChunk14_profiles,
    fullImageChunk15_profiles, fullImageChunk16_profiles, fullImageChunk17_profiles,
    fullImageChunk18_profiles, fullImageChunk19_profiles]
  decide +kernel

/-- Every certificate is accepted. -/
theorem fullImageCertificates_check :
    fullImageCertificates.all (checkSeededImage fullImagePair) = true := by
  simp only [fullImageCertificates, List.all_append,
    fullImageChunk00_check, fullImageChunk01_check, fullImageChunk02_check, fullImageChunk03_check,
    fullImageChunk04_check, fullImageChunk05_check, fullImageChunk06_check, fullImageChunk07_check,
    fullImageChunk08_check, fullImageChunk09_check, fullImageChunk10_check, fullImageChunk11_check,
    fullImageChunk12_check, fullImageChunk13_check, fullImageChunk14_check, fullImageChunk15_check,
    fullImageChunk16_check, fullImageChunk17_check, fullImageChunk18_check, fullImageChunk19_check,
    Bool.and_self]

/-- Every strip profile not covered with combined pair bounds has an accepted certificate with full
pair bounds. -/
theorem exists_checkSeededImage_of_mem_combinedUncoveredProfiles {p : Profile}
    (hp : p ∈ combinedUncoveredProfiles) :
    ∃ cert, checkSeededImage fullImagePair cert = true ∧ certProfile cert = p := by
  rw [← fullImageCertificates_profiles] at hp
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hp
  exact ⟨c, List.all_eq_true.1 fullImageCertificates_check c hc, rfl⟩

end OpenTanuki.Additivity.ExplicitPair.ProfileCheck
