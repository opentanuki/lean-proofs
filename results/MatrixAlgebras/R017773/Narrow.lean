import MatrixAlgebras.R017773.Obstructions
import MatrixAlgebras.R017773.PlanarGrowth

/-! The planar case can be removed if the local projection argument
works for every length-21 algorithm, including a replacement. -/
namespace MatrixAlgebras.R017773.Narrow
open OpenTanuki Split Frontier TwoConductors Physical

def Pattern (d : SquareAlgorithm ℂ 21) (v : Vec 3 ℂ) : Prop :=
  let a := Module.finrank ℂ (D d v)
  let e := Module.finrank ℂ (E d v)
  let z := Module.finrank ℂ (Z d v)
  (a = 0 ∧ e ≤ 1 ∧ z = 3) ∨ (a = 2 ∧ e = 4 ∧ z = 1) ∨ (a = 3 ∧ e = 5 ∧ z = 0)

def Nonplanar (d : SquareAlgorithm ℂ 21) (v : Vec 3 ℂ) : Prop :=
  ∀ C ∈ D d v, C ≠ 0 → ¬ ProductGrowth.planar d v C

def Restricted (d : SquareAlgorithm ℂ 21) : Prop :=
  noAtom d ∧ Obstructions.TwoOnLine d ∧
    (∃ v, Ready d v) ∧ ∀ v, Ready d v → Pattern d v ∧ Nonplanar d v

variable (good : ∀ d : SquareAlgorithm ℂ 21, RayDimension.Sample d)

include good in
theorem no_atom (d : SquareAlgorithm ℂ 21) : noAtom d := by
  intro h
  have rows : RayDimension.Samples d := fun _ => ⟨good _,good _⟩
  have bounds := RayDimension.data (RayDimension.of_all (RayDimension.of_every (RayDimension.of_samples rows)))
  have data : ProjectedStationary.Data d := ShortTotal.counts bounds
  have proj : Reduction.ProjectionData d :=
    ⟨⟨2,h⟩, ProjectedStationary.projections data⟩
  exact Reduction.exclude d proj.data

include good in
theorem restrict (d : SquareAlgorithm ℂ 21) : Restricted d := by
  have none := no_atom good d
  refine ⟨none, Obstructions.two_on_line none, ready d, fun v h => ⟨?_,?_⟩⟩
  swap
  ·
    intro C hc hn plan
    obtain ⟨d',ha⟩ := of_planar h hc hn plan
    exact no_atom good d' ha
  rcases Frontier.alternatives h none with case0 | ⟨_,_,_,z,m⟩ | rest
  · exact Or.inl case0
  · obtain ⟨d',ha⟩ := planar_atom h z.ge m
    exact False.elim (no_atom good d' ha)
  · exact Or.inr rest

/-- In the second alternative all complex algorithms of length 21 satisfy
the three dimension patterns. This includes every rotation and reversal. -/
theorem counterexample (K : Type*) [Field K] [CharZero K]
    (hr : tensorRank (Tensor.matMul (R := K) 3 3 3) < 22) :
    tensorRank (Tensor.matMul (R := ℂ) 3 3 3) = 21 ∧
    ((∃ d : SquareAlgorithm ℂ 21, Obstructions.Fails d) ∨
      ∀ d : SquareAlgorithm ℂ 21, Restricted d) := by
  have eq := (Obstructions.counterexample K hr).1
  refine ⟨eq, ?_⟩
  by_cases bad : ∃ d : SquareAlgorithm ℂ 21, Obstructions.Fails d
  · exact Or.inl bad
  · right
    have all : ∀ d : SquareAlgorithm ℂ 21, RayDimension.Sample d := by
      intro d
      by_contra h
      exact bad ⟨d,Obstructions.fails_of_not_oriented h⟩
    exact restrict all

/-- The two inputs still needed to prove 22. It suffices to rule out the
three-pattern condition on at least one algorithm whenever length 21 exists. -/
theorem lower_bound (K : Type*) [Field K] [CharZero K]
    (local_projections : ∀ d : SquareAlgorithm ℂ 21, RayDimension.Sample d)
    (escape : ∀ _ : SquareAlgorithm ℂ 21, ∃ d : SquareAlgorithm ℂ 21, ¬ Restricted d) :
    22 ≤ tensorRank (Tensor.matMul (R := K) 3 3 3) := by
  by_contra! h
  obtain ⟨d⟩ := tensorRank_le_iff.mp (counterexample K h).1.le
  obtain ⟨d',bad⟩ := escape d
  exact bad (restrict local_projections d')

/-- The projection hypotheses in the reduction are now unconditional. -/
theorem every (d : SquareAlgorithm ℂ 21) : Restricted d :=
  restrict Reduction.sample d

end MatrixAlgebras.R017773.Narrow
