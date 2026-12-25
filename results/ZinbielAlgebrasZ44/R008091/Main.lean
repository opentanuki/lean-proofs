import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ZinbielAlgebrasZ44

/-! Over every field `F` and for every `α ∈ F`, the commutator `x y - y x` of the Zinbiel algebra
`Z⁴₄(α)` has tensor rank at least `2`. An element `x` that commutes with `e_1` and `e_2` has
`x_1 = x_2 = 0`, so the elements commuting with everything lie in the span of `e_3` and `e_4`, and
the commutator bound gives `4 - 2`. -/

namespace ZinbielAlgebrasZ44.R008091

open OpenTanuki Catalogue Module

/-- Over every field `F` and for every `α ∈ F`, the commutator of `Z⁴₄(α)` has tensor rank at least
`2`. -/
theorem main (F : Type*) [Field F] (α : F) :
    2 ≤ bilinearRank (zinbielZ44Commutator F α) := by
  let b := Catalogue.ZinbielAlgebrasZ44.basis F α
  let Z := Submodule.span F (Set.range ![b 2, b 3])
  have hZ : finrank F Z ≤ 2 := (finrank_range_le_card (R := F) ![b 2, b 3]).trans (by simp)
  have h := finrank_sub_finrank_le_bilinearRank_sub_flip
    (LinearMap.mul F (ZinbielAlgebrasZ44 F α)) Z fun x hx => by
      have h0 := congrFun (hx (b 0)) 3
      have h1 := congrFun (hx (b 1)) 3
      simp only [LinearMap.mul_apply'] at h0 h1
      rw [StructAlg.mul_apply, StructAlg.mul_apply] at h0 h1
      simp [b, Catalogue.ZinbielAlgebrasZ44.basis, StructAlg.basis_apply, Fin.sum_univ_four,
        ZinbielAlgebrasZ44.tensor] at h0 h1
      have hx' : x = x 2 • b 2 + x 3 • b 3 := by
        funext k
        simp only [b, Catalogue.ZinbielAlgebrasZ44.basis, StructAlg.add_apply, StructAlg.smul_apply,
          StructAlg.basis_apply]
        fin_cases k <;> simp [h1, ← h0]
      rw [hx']
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  rw [finrank_eq_of_basis b] at h
  change _ ≤ bilinearRank (LinearMap.mul F (ZinbielAlgebrasZ44 F α) -
    (LinearMap.mul F (ZinbielAlgebrasZ44 F α)).flip)
  omega

end ZinbielAlgebrasZ44.R008091
