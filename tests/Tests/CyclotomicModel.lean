import OpenTanuki.FieldTheory.CyclotomicModel

/-! Kernel checks for multiplication, inversion, and conjugation in the Gaussian rationals. -/

namespace OpenTanuki.Tests

open FieldTheory

private def gaussianI : CycModel 4 := CycModel.root 4

set_option maxRecDepth 10000 in
example : gaussianI * gaussianI = -1 := by decide +kernel

set_option maxRecDepth 10000 in
example : (2 + gaussianI)⁻¹ = (2 / 5 : ℚ) • (1 : CycModel 4) - (1 / 5 : ℚ) • gaussianI := by
  decide +kernel

set_option maxRecDepth 10000 in
example : CycModel.conjugation 4 (2 + gaussianI) = 2 - gaussianI := by decide +kernel

example : CycModel.complexEmbedding 4 gaussianI = Complex.I :=
  CycModel.complexEmbedding_root_four

end OpenTanuki.Tests
