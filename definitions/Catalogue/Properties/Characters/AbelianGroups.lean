import Catalogue.CyclicGroups
import Catalogue.CyclicGroupsOfPrimeOrder
import Catalogue.ElementaryAbelianGroups
import Catalogue.FiniteAbelianGroups
import OpenTanuki.RepresentationTheory.CharacterDegrees

/-! The complex characters of the finite abelian groups of the catalogue: the cyclic groups `C_n` of
record O000700, the cyclic groups `C_p` of prime order of record O000500, the elementary abelian
groups `C_p^n` of record O000704, and the finite abelian groups `C_{d_1} × ⋯ × C_{d_k}` of record
O000702. A finite abelian group `A` has `|A|` conjugacy classes, and since the squares of the
`|A|` degrees add up to `|A|`, every degree is `1` (`CharacterData.of_commGroup`). -/

namespace Catalogue

open OpenTanuki.RepresentationTheory

/-- Let `n ≥ 1`. Then the cyclic group `C_n` has `n` conjugacy classes, and its `n` irreducible
complex characters have degree `1`. -/
theorem CyclicGroups.characterData (n : ℕ) [NeZero n] :
    CharacterData (CyclicGroups n) n (Multiset.replicate n 1) := by
  have h := CharacterData.of_commGroup (A := CyclicGroups n)
  rwa [show Fintype.card (CyclicGroups n) = n by
    rw [Fintype.card_multiplicative, Fintype.card_fin]] at h

/-- Let `p` be a prime. Then the cyclic group `C_p` has `p` conjugacy classes, and its `p`
irreducible complex characters have degree `1`. The statement holds for every `p ≥ 1`. -/
theorem CyclicGroupsOfPrimeOrder.characterData (p : ℕ) [NeZero p] :
    CharacterData (CyclicGroupsOfPrimeOrder p) p (Multiset.replicate p 1) := by
  have h := CharacterData.of_commGroup (A := CyclicGroupsOfPrimeOrder p)
  rwa [show Fintype.card (CyclicGroupsOfPrimeOrder p) = p by
    rw [Fintype.card_multiplicative, ZMod.card]] at h

/-- Let `p` be a prime and `n ≥ 0`. Then the elementary abelian group `C_p^n` has `p^n` conjugacy
classes, and its `p^n` irreducible complex characters have degree `1`. The statement holds for
every `p ≥ 1`. -/
theorem ElementaryAbelianGroups.characterData (p n : ℕ) [NeZero p] :
    CharacterData (ElementaryAbelianGroups p n) (p ^ n) (Multiset.replicate (p ^ n) 1) := by
  have h := CharacterData.of_commGroup (A := ElementaryAbelianGroups p n)
  have hc : Fintype.card (ElementaryAbelianGroups p n) = p ^ n := by
    rw [Fintype.card_multiplicative, Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rwa [hc] at h

/-- Let `d_1, …, d_k ≥ 1`. Then the finite abelian group `C_{d_1} × ⋯ × C_{d_k}` has
`d_1 d_2 ⋯ d_k` conjugacy classes, and its irreducible complex characters all have degree `1`. -/
theorem FiniteAbelianGroups.characterData (k : ℕ) (d : Fin k → ℕ) [∀ i, NeZero (d i)] :
    CharacterData (FiniteAbelianGroups k d) (∏ i, d i) (Multiset.replicate (∏ i, d i) 1) := by
  have h := CharacterData.of_commGroup (A := FiniteAbelianGroups k d)
  have hc : Fintype.card (FiniteAbelianGroups k d) = ∏ i, d i := by
    rw [Fintype.card_multiplicative, Fintype.card_pi]
    simp
  rwa [hc] at h

end Catalogue
