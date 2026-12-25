import Catalogue.RankHelpers.ExplicitMaps
import Catalogue.Maps.CoordinateProducts

/-! Over every field, the product of the bicyclic monoid algebra on the box of normal forms
`q^a p^b` with `a, b < n` has tensor rank at least `n^2`. The identity `q^0 p^0` lies in the box and
`[q^a p^b][1] = [q^a p^b]`, so the first flattening has a private witness for every normal form. -/

namespace BicyclicMonoidAlgebra.R010137

open OpenTanuki OpenTanuki.Phase1 Catalogue Module

/-- Over every field `F`, for positive `n`, the box product of the bicyclic monoid algebra has
tensor rank at least `n ^ 2`. -/
theorem main (n : ℕ) (hn : 0 < n) (F : Type*) [Field F] :
    n ^ 2 ≤ bilinearRank (bicyclicMonoidAlgebraBoxProduct n F) := by
  have hpos : 0 < n ^ 2 := pow_pos hn 2
  refine le_bilinearRank_tensorBilin_first _ (fun u =>
    (⟨0, hpos⟩, ⟨(u : ℕ) / n * (2 * n - 1) + (u : ℕ) % n, by
      have hu := u.isLt
      have h1 : (u : ℕ) / n < n := by rw [Nat.div_lt_iff_lt_mul hn]; nlinarith
      have h2 : (u : ℕ) % n < n := Nat.mod_lt _ hn
      have : (u : ℕ) / n * (2 * n - 1) + (u : ℕ) % n < (2 * n - 1) * (2 * n - 1) := by
        have : (u : ℕ) / n * (2 * n - 1) + (u : ℕ) % n ≤ (n - 1) * (2 * n - 1) + (n - 1) := by
          gcongr <;> omega
        have : (n - 1) * (2 * n - 1) + (n - 1) < (2 * n - 1) * (2 * n - 1) := by
          have e : 2 * n - 1 = (n - 1) + n := by omega
          rw [e]
          nlinarith
        omega
      simpa [sq] using this⟩)) (fun _ => 0) (fun u => ?_) (fun u u' hne hz => ?_)
  · simp
  · exfalso
    simp only [Nat.zero_div, Nat.zero_mod, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hz
    apply hne
    have hb : (u : ℕ) % n < n := Nat.mod_lt _ hn
    have hb' : (u' : ℕ) % n < n := Nat.mod_lt _ hn
    have hz2 : (u' : ℕ) / n * (2 * n - 1) + (u' : ℕ) % n =
        (u : ℕ) / n * (2 * n - 1) + (u : ℕ) % n := by
      simp only [Nat.max_zero, Nat.add_sub_cancel, Nat.zero_add, Nat.sub_zero] at hz
      exact hz.symm
    have hq : (u' : ℕ) / n = (u : ℕ) / n ∧ (u' : ℕ) % n = (u : ℕ) % n := by
      have h2n : (u' : ℕ) % n < 2 * n - 1 := by omega
      have h2n' : (u : ℕ) % n < 2 * n - 1 := by omega
      have hpos2 : 0 < 2 * n - 1 := by omega
      have e1 := congrArg (· / (2 * n - 1)) hz2
      have e2 := congrArg (· % (2 * n - 1)) hz2
      simp only [Nat.add_comm (_ * (2 * n - 1)), Nat.add_mul_div_right _ _ hpos2,
        Nat.div_eq_of_lt h2n, Nat.div_eq_of_lt h2n', Nat.zero_add, Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt h2n, Nat.mod_eq_of_lt h2n'] at e1 e2
      exact ⟨e1, e2⟩
    exact Fin.ext (by rw [← Nat.div_add_mod (u' : ℕ) n, ← Nat.div_add_mod (u : ℕ) n, hq.1, hq.2])

end BicyclicMonoidAlgebra.R010137
