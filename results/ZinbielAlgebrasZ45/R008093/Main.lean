import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ZinbielAlgebrasZ45

/-! Over every field `F` and for every `α ∈ F`, multiplication in the Zinbiel algebra `Z⁴₅(α)` has
tensor rank at least `2`. An element `x` with `x e_1 = x e_3 = 0` has `x_3 = 0` and `x_1 = α x_2`,
so the left annihilator lies in the span of `α e_1 + e_2` and `e_4`, and the first flattening has
rank at least `4 - 2`. -/

namespace ZinbielAlgebrasZ45.R008093

open OpenTanuki Catalogue Module

/-- Over every field `F` and for every `α ∈ F`, multiplication in `Z⁴₅(α)` has tensor rank at least
`2`. -/
theorem main (F : Type*) [Field F] (α : F) :
    2 ≤ bilinearRank (zinbielZ45Multiplication F α) := by
  let b := Catalogue.ZinbielAlgebrasZ45.basis F α
  let Z := Submodule.span F (Set.range ![α • b 0 + b 1, b 3])
  have hZ : finrank F Z ≤ 2 := (finrank_range_le_card (R := F) ![α • b 0 + b 1, b 3]).trans (by simp)
  have h := finrank_sub_finrank_le_algebraRank Z fun x hx => by
      have h0 := congrFun (hx (b 0)) 3
      have h2 := congrFun (hx (b 2)) 3
      rw [StructAlg.mul_apply] at h0 h2
      simp [b, Catalogue.ZinbielAlgebrasZ45.basis, StructAlg.basis_apply, Fin.sum_univ_four,
        ZinbielAlgebrasZ45.tensor] at h0 h2
      have e0 : x 0 = α * x 1 := by linear_combination h0
      have hx' : x = x 1 • (α • b 0 + b 1) + x 3 • b 3 := by
        funext k
        simp only [b, Catalogue.ZinbielAlgebrasZ45.basis, StructAlg.add_apply, StructAlg.smul_apply,
          StructAlg.basis_apply]
        fin_cases k <;> simp [e0, h2, mul_comm]
      rw [hx']
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  rw [finrank_eq_of_basis b] at h
  change _ ≤ algebraRank F (ZinbielAlgebrasZ45 F α)
  omega

end ZinbielAlgebrasZ45.R008093
