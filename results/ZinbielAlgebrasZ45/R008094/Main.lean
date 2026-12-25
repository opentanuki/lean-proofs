import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ZinbielAlgebrasZ45

/-! Over every field `F` and for every `α ∈ F` with `1 + α² ≠ 0`, multiplication in the Zinbiel
algebra `Z⁴₅(α)` has tensor rank at least `3`. An element `x` with `x e_1 = x e_2 = x e_3 = 0` has
`x_1 = α x_2`, `α x_1 + x_2 = 0`, and `x_3 = 0`, so `(1 + α²) x_2 = 0` and the left annihilator is
spanned by `e_4`. -/

namespace ZinbielAlgebrasZ45.R008094

open OpenTanuki Catalogue Module

/-- Over every field `F` and for every `α ∈ F` with `1 + α² ≠ 0`, multiplication in `Z⁴₅(α)` has
tensor rank at least `3`. -/
theorem main (F : Type*) [Field F] (α : F) (hα : 1 + α ^ 2 ≠ 0) :
    3 ≤ bilinearRank (zinbielZ45Multiplication F α) := by
  let b := Catalogue.ZinbielAlgebrasZ45.basis F α
  let Z := Submodule.span F (Set.range ![b 3])
  have hZ : finrank F Z ≤ 1 := (finrank_range_le_card (R := F) ![b 3]).trans (by simp)
  have h := finrank_sub_finrank_le_algebraRank Z fun x hx => by
      have h0 := congrFun (hx (b 0)) 3
      have h1 := congrFun (hx (b 1)) 3
      have h2 := congrFun (hx (b 2)) 3
      rw [StructAlg.mul_apply] at h0 h1 h2
      simp [b, Catalogue.ZinbielAlgebrasZ45.basis, StructAlg.basis_apply, Fin.sum_univ_four,
        ZinbielAlgebrasZ45.tensor] at h0 h1 h2
      have e1 : x 1 = 0 := by
        have : (1 + α ^ 2) * x 1 = 0 := by linear_combination h1 - α * h0
        exact (mul_eq_zero.mp this).resolve_left hα
      have e0 : x 0 = 0 := by linear_combination h0 + α * e1
      have hx' : x = x 3 • b 3 := by
        funext k
        simp only [b, Catalogue.ZinbielAlgebrasZ45.basis, StructAlg.smul_apply,
          StructAlg.basis_apply]
        fin_cases k <;> simp [e0, e1, h2]
      rw [hx']
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  rw [finrank_eq_of_basis b] at h
  change _ ≤ algebraRank F (ZinbielAlgebrasZ45 F α)
  omega

end ZinbielAlgebrasZ45.R008094
