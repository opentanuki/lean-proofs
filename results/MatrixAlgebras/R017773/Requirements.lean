import MatrixAlgebras.R017773.FixedProducts
import MatrixAlgebras.R017773.Sections

/-! Projection requirements after discharging all plane estimates. -/
namespace MatrixAlgebras.R017773.Requirements
open MatrixAlgebras.R017773.Split MatrixAlgebras.R017773.Small MatrixAlgebras.R017773.Few

variable {K : Type*} [Field K] {d : SquareAlgorithm K 21}

/-- Stationary families and sampled data only. -/
def LocalSamples (d : SquareAlgorithm K 21) : Prop :=
  (parts d 2).card = 4 → ∀ X ∈ two d, ∀ S : Single d X,
    ∃ Q : Sampling.Pair S.E, Response.Regular Q

structure Data (d : SquareAlgorithm K 21) : Prop where
  families : ∀ a, StationaryRows.Families (atPart d a) ∧ StationaryRows.Families (flip (atPart d a))
  samples : ∀ a, LocalSamples (atPart d a) ∧ LocalSamples (flip (atPart d a))

theorem samples (h : LocalSamples d) : StationaryRows.Samples d := fun hc =>
  ⟨Sections.two le_rfl _, ⟨Sections.two le_rfl _,Sections.two le_rfl _⟩, h hc⟩

theorem stationary (h : Data d) : StationaryRows.Data d where
  families := h.families
  samples a := ⟨samples (h.samples a).1,samples (h.samples a).2⟩

/-- A separate upstream sufficient hypothesis in terms of stationary
tests, conductor products, and capacity on lines. -/
def Oriented (d : SquareAlgorithm K 21) : Prop :=
  Shortening.Capacity d ∧
  ∀ {X B}, X ∈ parts d 1 → IsSupport d B X → ∀ A : AtomData d B X,
    Shortening.ProjectedCapacity A ∧ Nonempty (FixedProducts.Tests A) ∧
    Nonempty (Conductor.Witness A)

def Upstream (d : SquareAlgorithm K 21) : Prop :=
  ∀ a, Oriented (atPart d a) ∧ Oriented (flip (atPart d a))

theorem upstream (h : Oriented d) : FixedProducts.Oriented d :=
  ⟨h.1,fun _ => ⟨Sections.two le_rfl _,⟨Sections.two le_rfl _,Sections.two le_rfl _⟩⟩,h.2⟩

theorem data (h : Upstream d) : Data d := by
  have ht := FixedProducts.data (d := d) fun a => ⟨upstream (h a).1,upstream (h a).2⟩
  exact ⟨ht.families,fun a => ⟨fun hc => ((ht.samples a).1 hc).2.2,
    fun hc => ((ht.samples a).2 hc).2.2⟩⟩

end MatrixAlgebras.R017773.Requirements
