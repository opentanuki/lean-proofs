import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.IntegralHeisenbergGroup

/-! Over every field, the product of the group algebra of the integral Heisenberg group on the
elements supported on the box of `n^3` triples has tensor rank at least `n^3`. The identity
`(0, 0, 0)` lies in the box and `(a, b, c)(0, 0, 0) = (a, b, c)`, so the first flattening has a
private witness for every triple. -/

namespace IntegralHeisenbergGroup.R010162

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, for positive `n`, the truncated product of the group algebra of `H_3(ℤ)`
on the box of side `n` has tensor rank at least `n ^ 3`. -/
theorem main (n : ℕ) (hn : 0 < n) (F : Type*) [Field F] :
    n ^ 3 ≤ bilinearRank (truncatedIntegralHeisenbergGroupAlgebraMultiplication n F) := by
  have h3 : n ^ 3 = n * n * n := by ring
  rw [h3]
  refine le_bilinearRank_tensorBilin_first _ (fun x =>
    (finProdFinEquiv (finProdFinEquiv (⟨0, hn⟩, ⟨0, hn⟩), ⟨0, hn⟩),
      finProdFinEquiv (finProdFinEquiv
        (⟨(finProdFinEquiv.symm (finProdFinEquiv.symm x).1).1, by omega⟩,
          ⟨(finProdFinEquiv.symm (finProdFinEquiv.symm x).1).2, by omega⟩),
        ⟨(finProdFinEquiv.symm x).2, by have := (finProdFinEquiv.symm x).2.isLt; nlinarith⟩)))
    (fun _ => 0) (fun x => ?_) (fun x x' hne hz => ?_)
  · obtain ⟨⟨ab, c⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective ab
    simp [IntegralHeisenbergGroup.truncatedTensor]
  · exfalso
    obtain ⟨⟨ab, c⟩, rfl⟩ := finProdFinEquiv.surjective x
    obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective ab
    obtain ⟨⟨ab', c'⟩, rfl⟩ := finProdFinEquiv.surjective x'
    obtain ⟨⟨a', b'⟩, rfl⟩ := finProdFinEquiv.surjective ab'
    simp only [IntegralHeisenbergGroup.truncatedTensor, Equiv.symm_apply_apply, ne_eq,
      ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hz
    apply hne
    simp only [add_zero, mul_zero] at hz
    obtain ⟨h1, h2, h3⟩ := hz
    rw [Fin.ext h1.symm, Fin.ext h2.symm, Fin.ext h3.symm]

end IntegralHeisenbergGroup.R010162
