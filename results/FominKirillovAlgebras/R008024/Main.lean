import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Algebra.NaiveBounds
import Catalogue.Properties.FominKirillovAlgebras

/-! Over every field `F`, multiplication in the Fomin-Kirillov algebra `E_3` over `F` has tensor
rank at least `23`. The algebra is local of dimension `12`, so it has exactly one maximal two-sided
ideal, and the Alder-Strassen theorem bounds the rank by `2 n - 1` for an associative algebra of
dimension `n` with one maximal two-sided ideal. -/

namespace FominKirillovAlgebras.R008024

open OpenTanuki Catalogue Module

/-- Over every field `F`, multiplication in the Fomin-Kirillov algebra `E_3` over `F` has tensor
rank at least `23`. -/
theorem main (F : Type*) [Field F] :
    2 * 12 - 1 ≤ bilinearRank (fominKirillovMultiplication F) := by
  have : IsLocalRing (FominKirillovAlgebras F) := Catalogue.FominKirillovAlgebras.isLocal F
  have h := algebraRank_alderStrassen_local F (FominKirillovAlgebras F)
  rw [finrank_eq_of_basis (Catalogue.FominKirillovAlgebras.basis F)] at h
  exact h

end FominKirillovAlgebras.R008024
