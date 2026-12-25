import OpenTanuki.Additivity.ExplicitPair.CoreTangent
import OpenTanuki.Additivity.ExplicitPair.StripBounds.ImageRecurrence
import OpenTanuki.Additivity.ExplicitPair.StripBounds.OrdinaryImageData

/-!
# The explicit pair: strip profiles closed by the recurrence of restored images

Fix a side `s` and maps `L_0`, `L_1`, `L_2` over the algebraic closure `F` of `ℚ(z)`, of rank
profile `p = (rank L_0, rank L_1, rank L_2)`, and write `D(p) = ∑ p_i (2 n_i - p_i)` with
`n = (12, 12, 13)`. The frozen derivative of the generic modified core in the directions of all
factors (`Tensor/FullFrozenDerivative.lean`) gives the rank bound `27` as soon as its rank exceeds
`26 (37 - 2) + D(p)` (`le_tensorRank_genericModifiedCore_of_frozenFull`).

The recurrence of restored images with ordinary pair bounds, started from the projected tangent
seed `1851 + ∏ f_i - ∏ n_i`, stays below that rank (`StripBounds/ImageRecurrence.lean`). For the
`149` strip profiles of `ProfileCheck.ordinaryImageProfiles` its value exceeds
`26 (37 - 2) + D(p)`, by the certificates of `StripBounds/OrdinaryImageData.lean`. Hence every
generic modified core whose maps have one of these profiles has rank at least `27` over `F`
(`le_tensorRank_genericModifiedCore_of_mem_ordinaryImageProfiles`).
-/

namespace OpenTanuki.Additivity.ExplicitPair.Explicit

open Matrix OpenTanuki OpenTanuki.Additivity.ExplicitPair.StripBound

/-- The frozen-derivative test in the directions of all factors for the generic modified cores.
Let `L_i` be maps over the algebraic closure `F` of `ℚ(z)` with rank profile
`p = (rank L_0, rank L_1, rank L_2)`. If the frozen derivative of the generic modified core of
side `s` in the directions of all factors has rank greater than `26 (37 - 2) + D(p)`, where
`D(p) = ∑ p_i (2 n_i - p_i)`, then that modified core has rank at least `27` over `F`. -/
theorem le_tensorRank_genericModifiedCore_of_frozenFull (s : Fin 2)
    (L₀ : Matrix (Fin 12) (Fin 12) GenericField) (L₁ : Matrix (Fin 12) (Fin 12) GenericField)
    (L₂ : Matrix (Fin 13) (Fin 13) GenericField)
    (h : ProfileCheck.threshold (L₀.rank, L₁.rank, L₂.rank) <
      (frozenFull (genericParams.x s) (genericParams.x (opp s))
        (Params.modeMaps (S := explicitShape) L₀ L₁ L₂)).rank) :
    27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂) := by
  have e : genericModifiedCore s L₀ L₁ L₂ = modifiedSum (genericParams.x s)
      (genericParams.x (opp s)) (Params.modeMaps L₀ L₁ L₂) :=
    Params.modifiedCore_eq_modifiedSum genericParams s L₀ L₁ L₂
  rw [e]
  refine lt_tensorRank_modifiedSum_of_frozenFull (K := ℚ) _ _ (algebraicIndependent_sides s)
    (isAlgebraic_sides s) _ (fun i => (Params.modeMaps (S := explicitShape) L₀ L₁ L₂ i).rank)
    (fun _ => le_rfl) (fun _ => Matrix.rank_le_height _) ?_
  have hsum : 26 * (explicitShape.n 0 + explicitShape.n 1 + explicitShape.n 2 - 2) +
      ∑ i, (Params.modeMaps (S := explicitShape) L₀ L₁ L₂ i).rank *
        (explicitShape.n i + explicitShape.n i -
          (Params.modeMaps (S := explicitShape) L₀ L₁ L₂ i).rank) =
      ProfileCheck.threshold (L₀.rank, L₁.rank, L₂.rank) := by
    simp only [Fin.sum_univ_three, ProfileCheck.threshold, ProfileCheck.cost, ProfileCheck.sum3,
      ProfileCheck.Profile.get, ProfileCheck.width, List.getD_cons_zero, List.getD_cons_succ]
    rfl
  rw [hsum]
  exact h

/-- Generic modified cores of the strip profiles closed by the recurrence of restored images. Let
`L_i` be maps over the algebraic closure `F` of `ℚ(z)` whose rank profile
`(rank L_0, rank L_1, rank L_2)` is one of the `149` profiles of
`ProfileCheck.ordinaryImageProfiles`. Then the generic modified core of either side with maps
`L_i` has rank at least `27` over `F`. -/
theorem le_tensorRank_genericModifiedCore_of_mem_ordinaryImageProfiles (s : Fin 2)
    (L₀ : Matrix (Fin 12) (Fin 12) GenericField) (L₁ : Matrix (Fin 12) (Fin 12) GenericField)
    (L₂ : Matrix (Fin 13) (Fin 13) GenericField)
    (h : (L₀.rank, L₁.rank, L₂.rank) ∈ ProfileCheck.ordinaryImageProfiles) :
    27 ≤ tensorRank (genericModifiedCore s L₀ L₁ L₂) := by
  refine le_tensorRank_genericModifiedCore_of_frozenFull s L₀ L₁ L₂ ?_
  have hval := ProfileCheck.threshold_lt_value_of_mem_ordinaryImageProfiles h le_rfl
  exact lt_of_lt_of_le hval (value_ordinaryImageSystem_le_rank_frozenFull s
    (Params.modeMaps (S := explicitShape) L₀ L₁ L₂) le_rfl)

end OpenTanuki.Additivity.ExplicitPair.Explicit
