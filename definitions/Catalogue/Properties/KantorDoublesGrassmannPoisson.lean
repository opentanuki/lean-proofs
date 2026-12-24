import Catalogue.KantorDoublesGrassmannPoisson
import Catalogue.Properties.Support.Nonassociative

/-! The property of the Kantor doubles `J(Γ_n)` of the Grassmann-Poisson superalgebras that the
record O000240 asserts: `J(Γ_n)` is unital (`isUnital`), with identity `1 = e_∅ ∈ Γ_n`, since
`1 • b = b • 1 = b` and `1 • b̄ = b̄ • 1 = b̄`. The proof holds for every `n` and every field
`F`, of any characteristic. -/

namespace Catalogue.KantorDoublesGrassmannPoisson

open Properties

/-- For every `n` and every field `F`, the Kantor double `J(Γ_n)` is unital, with identity
`1 ∈ Γ_n`. -/
theorem isUnital (n : ℕ) (F : Type*) [Field F] :
    Properties.IsUnital (KantorDoublesGrassmannPoisson n F) := by
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  refine StructAlg.isUnital_of_tensor ⟨0, by positivity⟩ (fun j k => ?_) (fun j k => ?_)
  · simp [tensor, grassmannCoeff, hpos, Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  · simp [tensor, grassmannCoeff, hpos, length, Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)

end Catalogue.KantorDoublesGrassmannPoisson
