import OpenTanuki.Algebra.NaiveBounds
import Catalogue.FreeLeftRegularBandAlgebras

/-! Over every field `F`, the commutator `x y - y x` of the free left regular band algebra `F[𝓕_n]`
has tensor rank at most `((n + 1) * n ^ n)²`. The basis is indexed by the elements of the monoid,
and the elements are the words without repeated letters in `n` letters, of the `n + 1` lengths
`0, …, n`, and there are at most `n^j ≤ n^n` words of length `j ≤ n`; one product for each pair of
basis elements suffices. -/

namespace FreeLeftRegularBandAlgebras.R008129

open OpenTanuki Catalogue Module

/-- `FreeLeftRegularBandAlgebras n S` is a free `S`-module, with the declared basis. -/
local instance instFree (n : ℕ) (S : Type*) [Field S] : Module.Free S (FreeLeftRegularBandAlgebras n S) :=
  Module.Free.of_basis (Catalogue.FreeLeftRegularBandAlgebras.basis n S)

/-- `FreeLeftRegularBandAlgebras n S` is a finitely generated `S`-module, with the declared basis. -/
local instance instFinite (n : ℕ) (S : Type*) [Field S] : Module.Finite S (FreeLeftRegularBandAlgebras n S) :=
  Module.Finite.of_basis (Catalogue.FreeLeftRegularBandAlgebras.basis n S)

/-- Over every field `F`, the commutator `x y - y x` of the free left regular band algebra `F[𝓕_n]`
has tensor rank at most `((n + 1) * n ^ n)²`. -/
theorem main (n : ℕ) (F : Type*) [Field F] :
    bilinearRank (freeLeftRegularBandCommutator n F) ≤ ((n + 1) * n ^ n) * ((n + 1) * n ^ n) := by
  have h := bilinearRank_le_finrank_mul_finrank (freeLeftRegularBandCommutator n F)
  rw [finrank_eq_of_basis (Catalogue.FreeLeftRegularBandAlgebras.basis n F)] at h
  have hl : (FreeLeftRegularBandAlgebras.monoid n).elems.length ≤ (n + 1) * n ^ n := by
    show ((List.range (n + 1)).flatMap fun j =>
      (words (pid n) j).filter fun w => decide w.Nodup).length ≤ _
    rw [List.length_flatMap]
    have hle : ∀ x ∈ (List.range (n + 1)).map (fun j =>
        ((words (pid n) j).filter fun w => decide w.Nodup).length), x ≤ n ^ n := by
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
      have hj' : j ≤ n := Nat.lt_succ_iff.mp (List.mem_range.mp hj)
      refine (List.length_filter_le _ _).trans ?_
      rw [length_words, pid, List.length_map, List.length_range]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp_all
      · exact Nat.pow_le_pow_right hn hj'
    have := List.sum_le_length_nsmul _ _ hle
    simpa [List.length_map, List.length_range] using this
  exact h.trans (Nat.mul_le_mul hl hl)

end FreeLeftRegularBandAlgebras.R008129
