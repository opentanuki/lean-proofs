import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.DegenerateCliffordAlgebras

/-! Over every field, the inner product of the degenerate Clifford algebra `Cl_{p,q,r}` has tensor
rank at least `2^(p+q+r)`. The scalar blade `e_∅` is a left unit of the inner product, so its values
span the whole algebra, whose dimension is `2^(p+q+r)`. -/

namespace DegenerateCliffordAlgebras.R010017

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the inner product of the degenerate Clifford algebra `Cl_{p,q,r}` over `F`
has tensor rank at least `2 ^ (p + q + r)`: the blade `e_∅` with index `0` is a left unit. -/
theorem main (p q r : ℕ) (F : Type*) [Field F] :
    2 ^ (p + q + r) ≤ bilinearRank (degenerateCliffordInnerProduct p q r F) := by
  have h := finrank_le_bilinearRank_of_left_unit (degenerateCliffordInnerProduct p q r F)
    (Pi.single ⟨0, Nat.two_pow_pos _⟩ 1) (tensorBilin_left_unit _ _ fun j o => by
      simp [Fin.ext_iff, DegenerateCliffordAlgebras.sign])
  rw [finrank_eq_of_basis (DegenerateCliffordAlgebras.basis p q r F)] at h
  exact h

end DegenerateCliffordAlgebras.R010017
