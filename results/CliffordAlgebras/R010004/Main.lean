import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.CliffordLeftContraction

/-! Over every field, the left contraction of the Clifford algebra `Cl_{p,q}` has tensor rank at
least `2^(p+q)`. The scalar blade `e_∅` is a left unit of the left contraction, so its values span
the whole algebra, whose dimension is `2^(p+q)`. -/

namespace CliffordAlgebras.R010004

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, the left contraction of the Clifford algebra `Cl_{p,q}` over `F` has
tensor rank at least `2 ^ (p + q)`: the blade `e_∅` with index `0` is a left unit. -/
theorem main (p q : ℕ) (F : Type*) [Field F] :
    2 ^ (p + q) ≤ bilinearRank (cliffordLeftContraction p q F) := by
  have h := finrank_le_bilinearRank_of_left_unit (cliffordLeftContraction p q F)
    (Pi.single ⟨0, Nat.two_pow_pos _⟩ 1) (tensorBilin_left_unit _ _ fun j o => by
      simp [Fin.ext_iff])
  rw [finrank_eq_of_basis (CliffordAlgebras.basis p q F)] at h
  exact h

end CliffordAlgebras.R010004
