import MatrixAlgebras.R017773.Target
import MatrixAlgebras.R017773.PlaneTests
import MatrixAlgebras.R017773.Requirements
import MatrixAlgebras.R017773.RowFinish

/-! A complex algorithm of length 21 cannot contain an atom. The last
theorem reduces the lower bound to existence of an atom. -/

namespace MatrixAlgebras.R017773.Reduction
open OpenTanuki Split AtomGraph

/-- Remaining hypotheses for the incidence argument, using the actual supports
of an OpenTanuki decomposition. -/
structure Data (D : SquareAlgorithm ℂ 21) : Prop where
  atom : ∃ a, (parts D a).Nonempty
  stationary : Requirements.Data D

/-- No decomposition of length 21 satisfies all the stated incidence hypotheses. -/
theorem exclude (D : SquareAlgorithm ℂ 21) (h : Data D) : False := by
  have hs := Requirements.stationary h.stationary
  have hp := StationaryRows.projected hs
  exact PlaneTests.exclude (Small.rules hp h.atom (Sampling.few hp (StationaryRows.four hs)))
    (Sections.two le_rfl D) (Extras.extras (StationaryRows.three hs))

/-- The reduction allows replacement of the given decomposition by another
one of the same length, as in a minimization argument. -/
theorem complex_of_reduction
    (reduce : ∀ _ : SquareAlgorithm ℂ 21, ∃ D : SquareAlgorithm ℂ 21, Data D) :
    22 ≤ tensorRank (Tensor.matMul (R := ℂ) 3 3 3) := by
  apply complex_lower_bound_iff.mpr
  intro D
  obtain ⟨D', h⟩ := reduce D
  exact exclude D' h

/-- A sufficient condition stated at the individual atoms. No projected
line capacity, extension, shortening, or second conductor is required as
an input. The remaining local data are five disjoint tests and two
directions of projection satisfying the rank and separation conditions. -/
structure ProjectionData (D : SquareAlgorithm ℂ 21) : Prop where
  atom : ∃ a, (parts D a).Nonempty
  projections : ProjectedWitness.Data D

theorem ProjectionData.data {D : SquareAlgorithm ℂ 21} (h : ProjectionData D) : Data D := by
  let : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  exact ⟨h.atom, ProjectedWitness.requirements h.projections⟩

theorem complex_of_projections
    (reduce : ∀ _ : SquareAlgorithm ℂ 21, ∃ D : SquareAlgorithm ℂ 21, ProjectionData D) :
    22 ≤ tensorRank (Tensor.matMul (R := ℂ) 3 3 3) := by
  apply complex_of_reduction
  intro D
  obtain ⟨D', h⟩ := reduce D
  exact ⟨D', h.data⟩

/-- Only dimensions, support counts and the separation property at the
two chosen directions are needed to construct the local families. -/
structure CountData (D : SquareAlgorithm ℂ 21) : Prop where
  atom : ∃ a, (parts D a).Nonempty
  counts : ProjectedStationary.Data D

theorem complex_of_counts
    (reduce : ∀ _ : SquareAlgorithm ℂ 21, ∃ D : SquareAlgorithm ℂ 21, CountData D) :
    22 ≤ tensorRank (Tensor.matMul (R := ℂ) 3 3 3) := by
  let : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  apply complex_of_projections
  intro D
  obtain ⟨D', h⟩ := reduce D
  exact ⟨D',h.atom,ProjectedStationary.projections h.counts⟩

/-- Lower bounds for the conductor dimension and number of directions,
and an upper bound for the number of active labels, suffice. -/
structure BoundData (D : SquareAlgorithm ℂ 21) : Prop where
  atom : ∃ a, (parts D a).Nonempty
  bounds : ShortTotal.Data D

theorem complex_of_bounds
    (reduce : ∀ _ : SquareAlgorithm ℂ 21, ∃ D : SquareAlgorithm ℂ 21, BoundData D) :
    22 ≤ tensorRank (Tensor.matMul (R := ℂ) 3 3 3) := by
  let : Infinite ℂ := Infinite.of_injective (Nat.cast : ℕ → ℂ) Nat.cast_injective
  apply complex_of_counts
  intro D
  obtain ⟨D', h⟩ := reduce D
  exact ⟨D', h.atom, ShortTotal.counts h.bounds⟩

/-- The geometric reduction uses one projection per oriented atom.
The second sample and all the incidence data follow from the
hypotheses in RayDimension.Local. -/
structure GeometryData (D : SquareAlgorithm ℂ 21) : Prop where
  atom : ∃ a, (parts D a).Nonempty
  geometry : RayDimension.Data D

theorem complex_of_geometry
    (reduce : ∀ _ : SquareAlgorithm ℂ 21, ∃ D : SquareAlgorithm ℂ 21, GeometryData D) :
    22 ≤ tensorRank (Tensor.matMul (R := ℂ) 3 3 3) := by
  apply complex_of_bounds
  intro D
  obtain ⟨D', h⟩ := reduce D
  exact ⟨D', h.atom, RayDimension.data h.geometry⟩

/-- One projection per oriented atom, with first conductor dimension
at least five or second conductor dimension at most one. It suffices
for every nonzero projected row to have at least seven labels. -/
structure RowData (D : SquareAlgorithm ℂ 21) : Prop where
  atom : ∃ a, (parts D a).Nonempty
  rows : RayDimension.All D

theorem complex_of_rows
    (reduce : ∀ _ : SquareAlgorithm ℂ 21, ∃ D : SquareAlgorithm ℂ 21, RowData D) :
    22 ≤ tensorRank (Tensor.matMul (R := ℂ) 3 3 3) := by
  apply complex_of_geometry
  intro D
  obtain ⟨D', h⟩ := reduce D
  exact ⟨D', h.atom, RayDimension.of_all h.rows⟩

/-- A reduction using the five-label exception. The final reduction
below removes this exception. -/
structure LocalData (D : SquareAlgorithm ℂ 21) : Prop where
  atom : ∃ a, (parts D a).Nonempty
  localData : RayDimension.Every D

theorem complex_of_local
    (reduce : ∀ _ : SquareAlgorithm ℂ 21, ∃ D : SquareAlgorithm ℂ 21, LocalData D) :
    22 ≤ tensorRank (Tensor.matMul (R := ℂ) 3 3 3) := by
  apply complex_of_rows
  intro D
  obtain ⟨D', h⟩ := reduce D
  exact ⟨D', h.atom, RayDimension.of_every h.localData⟩

/-- A single projection at each oriented atom suffices. Its first
conductor has dimension at least five or its second conductor has
dimension at most one, and the projected products have rank at least
four with no row supported on one direction. -/
structure SampleData (D : SquareAlgorithm ℂ 21) : Prop where
  atom : ∃ a, (parts D a).Nonempty
  samples : RayDimension.Samples D

theorem complex_of_samples
    (reduce : ∀ _ : SquareAlgorithm ℂ 21, ∃ D : SquareAlgorithm ℂ 21, SampleData D) :
    22 ≤ tensorRank (Tensor.matMul (R := ℂ) 3 3 3) := by
  apply complex_of_local
  intro D
  obtain ⟨D', h⟩ := reduce D
  exact ⟨D', h.atom, RayDimension.of_samples h.samples⟩

/-- The conductor ranks follow from a single projection with product
rank at least four and no nonzero projected row on one direction. -/
structure RichData (D : SquareAlgorithm ℂ 21) : Prop where
  atom : ∃ a, (parts D a).Nonempty
  rich : AtomProjection.All D

theorem complex_of_rich
    (reduce : ∀ _ : SquareAlgorithm ℂ 21, ∃ D : SquareAlgorithm ℂ 21, RichData D) :
    22 ≤ tensorRank (Tensor.matMul (R := ℂ) 3 3 3) := by
  apply complex_of_samples
  intro D
  obtain ⟨D', h⟩ := reduce D
  exact ⟨D', h.atom, AtomProjection.samples h.rich⟩

/-- The single-orientation projection statement holds without additional
hypotheses on the algorithm. -/
theorem sample (d : SquareAlgorithm ℂ 21) : RayDimension.Sample d :=
  AtomProjection.sample (fun hx hs A => RowRank.rich A hx hs)

/-- Excluding a length-21 algorithm with an atom in any factor. -/
theorem no_atoms (d : SquareAlgorithm ℂ 21) : ¬ ∃ a, (parts d a).Nonempty := by
  intro h
  have rows := AtomProjection.samples (RowRank.all d)
  have bounds := RayDimension.data (RayDimension.of_all
    (RayDimension.of_every (RayDimension.of_samples rows)))
  have proj : ProjectionData d :=
    ⟨h,ProjectedStationary.projections (ShortTotal.counts bounds)⟩
  exact exclude d proj.data

theorem complex_of_atom
    (reduce : ∀ _ : SquareAlgorithm ℂ 21, ∃ d : SquareAlgorithm ℂ 21, ∃ a, (parts d a).Nonempty) :
    22 ≤ tensorRank (Tensor.matMul (R := ℂ) 3 3 3) := by
  apply complex_lower_bound_iff.mpr
  intro D
  obtain ⟨d,h⟩ := reduce D
  exact no_atoms d h

end MatrixAlgebras.R017773.Reduction
