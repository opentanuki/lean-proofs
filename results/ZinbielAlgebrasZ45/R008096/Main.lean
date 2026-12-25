import OpenTanuki.Algebra.NaiveBounds
import Catalogue.ZinbielAlgebrasZ45

/-! Over every field `F` with `2 ≠ 0` and for every nonzero `α ∈ F`, the commutator `x y - y x` of
the Zinbiel algebra `Z⁴₅(α)` has tensor rank at least `2`. The commutators with `e_2` and `e_1` have
the coordinates `2 α x_1` and `-2 α x_2` at `e_4`, so the elements commuting with everything lie in
the span of `e_3` and `e_4`, and the commutator bound gives `4 - 2`. -/

namespace ZinbielAlgebrasZ45.R008096

open OpenTanuki Catalogue Module

/-- Over every field `F` with `2 ≠ 0` and for every nonzero `α ∈ F`, the commutator of `Z⁴₅(α)` has
tensor rank at least `2`. -/
theorem main (F : Type*) [Field F] (α : F) (h2 : (2 : F) ≠ 0) (hα : α ≠ 0) :
    2 ≤ bilinearRank (zinbielZ45Commutator F α) := by
  let b := Catalogue.ZinbielAlgebrasZ45.basis F α
  let Z := Submodule.span F (Set.range ![b 2, b 3])
  have hZ : finrank F Z ≤ 2 := (finrank_range_le_card (R := F) ![b 2, b 3]).trans (by simp)
  have h := finrank_sub_finrank_le_bilinearRank_sub_flip
    (LinearMap.mul F (ZinbielAlgebrasZ45 F α)) Z fun x hx => by
      have h0 := congrFun (hx (b 0)) 3
      have h1 := congrFun (hx (b 1)) 3
      simp only [LinearMap.mul_apply'] at h0 h1
      rw [StructAlg.mul_apply, StructAlg.mul_apply] at h0 h1
      simp [b, Catalogue.ZinbielAlgebrasZ45.basis, StructAlg.basis_apply, Fin.sum_univ_four,
        ZinbielAlgebrasZ45.tensor] at h0 h1
      have h2α : (2 : F) * α ≠ 0 := mul_ne_zero h2 hα
      have e0 : x 0 = 0 := by
        have : (2 * α) * x 0 = 0 := by linear_combination h1
        exact (mul_eq_zero.mp this).resolve_left h2α
      have e1 : x 1 = 0 := by
        have : (2 * α) * x 1 = 0 := by linear_combination -h0
        exact (mul_eq_zero.mp this).resolve_left h2α
      have hx' : x = x 2 • b 2 + x 3 • b 3 := by
        funext k
        simp only [b, Catalogue.ZinbielAlgebrasZ45.basis, StructAlg.add_apply, StructAlg.smul_apply,
          StructAlg.basis_apply]
        fin_cases k <;> simp [e0, e1]
      rw [hx']
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
  rw [finrank_eq_of_basis b] at h
  change _ ≤ bilinearRank (LinearMap.mul F (ZinbielAlgebrasZ45 F α) -
    (LinearMap.mul F (ZinbielAlgebrasZ45 F α)).flip)
  omega

end ZinbielAlgebrasZ45.R008096
