import OpenTanuki.Standard.MonoidAlgebraBounds
import Catalogue.SteinerQuasigroupAlgebras

/-! Over every field, multiplication in the Steiner quasigroup algebra, for the Steiner quasigroup
of a Steiner triple system on `v` points, has tensor rank at least `v`. Left multiplication by a
fixed element permutes the quasigroup, so the products of basis elements span the whole algebra,
which has dimension `v`. -/

namespace SteinerQuasigroupAlgebras.R006032

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the Steiner quasigroup algebra, for `v ≥ 1`, has tensor
rank at least `v`. -/
theorem main {v : ℕ} (t : Structures.SteinerTable v) (hv : 1 ≤ v) (F : Type*) [Field F] :
    v ≤ bilinearRank (steinerQuasigroupAlgebraMultiplication t F) := by
  have hc : Nat.card (SteinerQuasigroups t) = v :=
    (finrank_monoidAlgebra F (SteinerQuasigroups t)).symm.trans
    (finrank_eq_of_basis (SteinerQuasigroupAlgebras.basis t F))
  have h := card_le_bilinearRank_of_single_surjective F (fun a b => a * b)
    (steinerQuasigroupAlgebraMultiplication t F)
    (fun a b => by
      rw [steinerQuasigroupAlgebraMultiplication, LinearMap.mul_apply',
        MonoidAlgebra.single_mul_single, one_mul]) ((SteinerQuasigroups.equiv t).symm ⟨0, hv⟩)
    (fun k => ⟨Structures.Quasigroup.ldiv ((SteinerQuasigroups.equiv t).symm ⟨0, hv⟩) k,
      Structures.Quasigroup.mul_ldiv ((SteinerQuasigroups.equiv t).symm ⟨0, hv⟩) k⟩)
  rw [hc] at h
  exact h

end SteinerQuasigroupAlgebras.R006032
