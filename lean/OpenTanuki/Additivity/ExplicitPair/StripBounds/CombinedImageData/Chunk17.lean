import OpenTanuki.Additivity.ExplicitPair.StripBounds.CombinedImageCheck

/-! Certificates of the recurrence of restored images with combined pair bounds and seeds from the
quotient boxes, part 17 of 18: the profiles number 747 to 753 of
`combinedImageProfiles`. Each certificate gives the profile and the kind of its starting bound, the
start state, the closure steps and the path steps of the recurrence of restored images, and, for a
starting bound from the quotient boxes, those of the recurrence in quotient boxes, encoded as in
`StripBounds/CombinedImageCheck.lean`. -/

namespace OpenTanuki.Additivity.ExplicitPair.ProfileCheck

/-- The certificates of the profiles number 747 to 753. -/
noncomputable def combinedImageChunk17 : List (List (List ℕ)) :=
  [[[9, 12, 2, 3, 1, 2],
    [32],
    [64, 72, 128, 104, 160, 168, 3248, 704, 3280, 1216, 1320],
    [0, 0, 5, 5, 8, 13, 16, 16, 21, 26, 28, 34, 36, 36, 36, 41, 41, 41, 41, 41, 41],
    [2848],
    [5696],
    [0, 0, 0]],
  [[10, 10, 0, 3, 1, 2],
    [32],
    [64, 72, 96, 104, 128, 136, 160, 288, 60130402497, 168, 296, 85900599497, 320],
    [0, 0, 5, 8, 13, 16, 21, 21, 32, 32, 45, 45, 45, 45, 48, 48, 48, 48],
    [3344],
    [6688, 6728],
    [0, 0, 5, 5, 5]],
  [[10, 10, 1, 3, 1, 2],
    [32],
    [64, 72, 96, 104, 128, 136, 160, 168, 256, 68720328897, 320, 85900607713, 264, 103080198345,
      328, 120260870377, 4752, 4816, 146031039153, 4848, 163211178705, 4880, 180391318257, 680, 776,
      206161511113, 840, 223341658857, 832],
    [0, 0, 5, 8, 13, 16, 21, 24, 29, 29, 44, 44, 61, 61, 90, 109, 112, 112, 112],
    [3088],
    [6176, 6216],
    [0, 0, 5, 5, 5]],
  [[10, 10, 2, 3, 1, 2],
    [32],
    [64, 72, 96, 104, 160, 168, 224, 51540189377, 288, 68720468193, 320, 85900607745, 4304, 4368,
      111670792433, 4400, 128850931985, 1192, 1256, 154621109449, 1320, 171801257193, 1352,
      188981396745, 1344],
    [0, 0, 5, 8, 13, 13, 16, 16, 21, 21, 21, 44, 44, 44, 66, 66, 93, 93, 96, 96],
    [2832],
    [5664, 5704],
    [0, 0, 5, 5, 5]],
  [[10, 11, 0, 3, 1, 2],
    [32],
    [64, 72, 96, 104, 128, 136, 160, 288, 60130402497, 168, 296, 85900599497, 352],
    [0, 0, 5, 8, 13, 16, 21, 21, 32, 32, 45, 45, 45, 45, 45, 48, 48, 48, 48],
    [3344],
    [6688, 6728],
    [0, 0, 5, 5]],
  [[10, 11, 1, 3, 1, 2],
    [32],
    [64, 72, 96, 104, 128, 136, 160, 168, 256, 68720328897, 320, 85900607713, 352, 103080747265,
      3312, 4336, 128850923251, 4752, 4816, 154621104817, 4848, 171801244369, 4912, 188981392113,
      197570670835, 680, 776, 223341642441, 840, 240521790185, 864],
    [0, 0, 5, 8, 13, 16, 21, 24, 29, 29, 29, 52, 52, 98, 117, 117, 117, 120, 120, 120],
    [3088],
    [6176, 6216],
    [0, 0, 5, 5]],
  [[10, 12, 0, 3, 1, 4],
    [64],
    [128, 168, 296, 17180074185, 160, 328],
    [0, 0, 0, 0, 0, 0, 13, 16, 16, 16, 16, 21, 21, 21, 21, 21, 21, 21],
    [3360],
    [6720, 6728],
    [0, 0, 5, 5]]]

/-- The profiles of these certificates. -/
theorem combinedImageChunk17_profiles : combinedImageChunk17.map certProfile =
    [(9, 12, 2), (10, 10, 0), (10, 10, 1), (10, 10, 2), (10, 11, 0), (10, 11, 1), (10, 12, 0)] := by
  decide +kernel

/-- Every certificate of part 17 is accepted. -/
theorem combinedImageChunk17_check :
    combinedImageChunk17.all (checkSeededImage combinedPair) = true := by
  decide +kernel

end OpenTanuki.Additivity.ExplicitPair.ProfileCheck
