import MatrixAlgebras.R017773.Bounds
import MatrixAlgebras.R017773.Alternatives
import MatrixAlgebras.R017773.Reduction
import MatrixAlgebras.R017773.Simultaneous

/-! Consequences of a hypothetical rank below 22 in characteristic zero.
The algorithms use OpenTanuki's unrestricted definition. -/
namespace MatrixAlgebras.R017773.Obstructions
open OpenTanuki Split Frontier TwoConductors Physical Matrix Finset

/-- The four remaining dimension patterns at one projection. -/
def Pattern (d : SquareAlgorithm ℂ 21) (v : Vec 3 ℂ) : Prop :=
  let a := Module.finrank ℂ (D d v)
  let e := Module.finrank ℂ (E d v)
  let z := Module.finrank ℂ (Z d v)
  (a = 0 ∧ e ≤ 1 ∧ z = 3) ∨
  (a = 1 ∧ 2 ≤ e ∧ e ≤ 4 ∧ z = 2 ∧ Middle d v) ∨
  (a = 2 ∧ e = 4 ∧ z = 1) ∨ (a = 3 ∧ e = 5 ∧ z = 0)

/-- In the absence of a third-slot atom, every fixed column line
contains the images of at most two first matrices. -/
def TwoOnLine (d : SquareAlgorithm ℂ 21) : Prop :=
  ∀ s : Vec 3 ℂ, s ≠ 0 → ∀ I : Finset (Fin 21),
    (∀ i ∈ I, ∀ z, U d i *ᵥ z ∈ ℂ ∙ s) → I.card ≤ 2

theorem two_on_line {d : SquareAlgorithm ℂ 21} (none : noAtom d) : TwoOnLine d := by
  intro s hs I h
  by_contra! big
  obtain ⟨J,sub,sz⟩ := exists_subset_card_eq (show 3 ≤ I.card from big)
  exact none ⟨J, TripleRigidity.columns hs J sz (fun i hi => h i (sub hi))⟩

/-- No third-slot atom and the conductor alternatives at every
projection satisfying the simultaneous genericity conditions. -/
def Restricted (d : SquareAlgorithm ℂ 21) : Prop :=
  noAtom d ∧ TwoOnLine d ∧ (∃ v, Ready d v) ∧ ∀ v, Ready d v → Pattern d v

def Six (d : SquareAlgorithm ℂ 21) : Prop :=
  ∀ a, Restricted (atPart d a) ∧ Restricted (Few.flip (atPart d a))

theorem restricted {d : SquareAlgorithm ℂ 21} (none : noAtom d) : Restricted d :=
  ⟨none, two_on_line none, ready d, fun _ h => Frontier.alternatives h none⟩

def Fails (d : SquareAlgorithm ℂ 21) : Prop :=
  (parts d 1).Nonempty ∧ ¬ RayDimension.Sample d

lemma fails_of_not_oriented {d : SquareAlgorithm ℂ 21} (h : ¬ RayDimension.Sample d) :
    Fails d := by
  refine ⟨?_, h⟩
  by_contra hn
  apply h
  intro X _ hx
  exact False.elim (hn ⟨X,hx⟩)

/-- Either the conductor restrictions hold in all six orientations, or
one orientation of the same algorithm has a middle-slot atom with an
unmet local projection condition. -/
theorem alternatives (d : SquareAlgorithm ℂ 21) :
    Six d ∨ ∃ a, Fails (atPart d a) ∨ Fails (Few.flip (atPart d a)) := by
  classical
  by_cases ha : ∃ a, (parts d a).Nonempty
  · right
    by_contra bad
    have rows : RayDimension.Samples d := by
      intro a
      constructor
      · by_contra h
        exact bad ⟨a, Or.inl (fails_of_not_oriented h)⟩
      · by_contra h
        exact bad ⟨a, Or.inr (fails_of_not_oriented h)⟩
    have bounds := RayDimension.data (RayDimension.of_all (RayDimension.of_every (RayDimension.of_samples rows)))
    have data : ProjectedStationary.Data d := ShortTotal.counts bounds
    have proj : Reduction.ProjectionData d :=
      ⟨ha, ProjectedStationary.projections data⟩
    exact Reduction.exclude d proj.data
  · left
    intro a
    constructor
    · apply restricted
      unfold noAtom
      rw [(Few.rotated_parts d a).2.1]
      exact fun h => ha ⟨_,h⟩
    · apply restricted
      unfold noAtom
      rw [Few.flip_target,(Few.rotated_parts d a).2.2]
      exact fun h => ha ⟨_,h⟩

/-- A counterexample over an arbitrary characteristic-zero field gives
a complex example with one of the two explicit obstructions. -/
theorem counterexample (K : Type*) [Field K] [CharZero K]
    (hr : tensorRank (Tensor.matMul (R := K) 3 3 3) < 22) :
    tensorRank (Tensor.matMul (R := ℂ) 3 3 3) = 21 ∧
    ∃ d : SquareAlgorithm ℂ 21, Six d ∨ Fails d := by
  have le : tensorRank (Tensor.matMul (R := ℂ) 3 3 3) ≤ 21 :=
    (complex_le_charZero K).trans (Nat.le_of_lt_succ hr)
  refine ⟨le_antisymm le TwentyOne.complex, ?_⟩
  obtain ⟨d⟩ := tensorRank_le_iff.mp le
  rcases alternatives d with hs | ⟨a, h | h⟩
  · exact ⟨d,Or.inl hs⟩
  · exact ⟨_,Or.inr h⟩
  · exact ⟨_,Or.inr h⟩

end MatrixAlgebras.R017773.Obstructions
