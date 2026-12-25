import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.CliffordScalarProduct

/-! Over every field, the scalar product `⟨xy⟩_0` of the Clifford algebra `Cl_{p,q}` has tensor rank
at least `2^(p+q)`. Its Gram matrix in the basis of blades is diagonal with entries `±1`, so the
bilinear form is nondegenerate and `x ↦ ⟨x ·⟩_0` is injective. -/

namespace CliffordAlgebras.R010010

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the scalar product of `Cl_{p,q}(F)` has tensor rank at least
`2 ^ (p + q)`: pairing the blade `e_S` with itself gives `±1` and with every other blade gives `0`,
so the first flattening is injective. -/
theorem main (p q : ℕ) (F : Type*) [Field F] :
    2 ^ (p + q) ≤ bilinearRank (cliffordScalarProduct p q F) := by
  refine le_bilinearRank_tensorBilin_first _ (fun i => (i, 0)) (fun _ => 0) (fun i => ?_) ?_
  · simp
  · intro i i' hne hz
    simp [hne] at hz

end CliffordAlgebras.R010010
