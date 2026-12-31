import Catalogue.GroupAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Rat.Floor
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Algebra.QuadraticGroupAlgebra
import Mathlib.GroupTheory.SpecificGroups.Dihedral

namespace GroupAlgebras.R022334
open OpenTanuki Catalogue

/-! Over every field the group algebra of the dihedral group `D_N` of order `2N` needs at least
`4N - k(D_N)` products (Alder-Strassen over the algebraic closure). For odd `N`,
`k(D_N) = (N + 3)/2`; for every `N`, the classes of the rotations `r i ~ r (-i)` and of the
reflections `s r^i ~ s r^(i + 2j)` give `k(D_N) ≤ ⌊N/2⌋ + 3`. -/

/-- The dihedral group `D_N` has at most `⌊N/2⌋ + 3` conjugacy classes. -/
theorem card_conjClasses_dihedral_le (N : ℕ) [NeZero N] :
    Nat.card (ConjClasses (DihedralGroup N)) ≤ N / 2 + 1 + 2 := by
  classical
  let f : Fin (N / 2 + 1) ⊕ Fin 2 → ConjClasses (DihedralGroup N) := fun x =>
    match x with
    | Sum.inl k => ConjClasses.mk (DihedralGroup.r ((k : ℕ) : ZMod N))
    | Sum.inr b => ConjClasses.mk (DihedralGroup.sr ((b : ℕ) : ZMod N))
  have hf : Function.Surjective f := by
    intro c
    obtain ⟨g, rfl⟩ := ConjClasses.mk_surjective c
    rcases g with i | i
    · have hi := ZMod.val_lt i
      by_cases h : i.val ≤ N / 2
      · refine ⟨Sum.inl ⟨i.val, by omega⟩, ?_⟩
        simp [f]
      · refine ⟨Sum.inl ⟨N - i.val, by omega⟩, ?_⟩
        simp only [f]
        rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
        refine ⟨DihedralGroup.sr 0, ?_⟩
        rw [DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]
        congr 1
        have : ((N - i.val : ℕ) : ZMod N) = -i := by
          rw [Nat.cast_sub hi.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
        rw [this]
        ring
    · refine ⟨Sum.inr ⟨i.val % 2, Nat.mod_lt _ (by norm_num)⟩, ?_⟩
      simp only [f]
      rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
      refine ⟨DihedralGroup.r (-((i.val / 2 : ℕ) : ZMod N)), ?_⟩
      rw [DihedralGroup.inv_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r]
      congr 1
      conv_rhs => rw [← ZMod.natCast_zmod_val i, ← Nat.div_add_mod i.val 2]
      push_cast
      ring
  have h := Nat.card_le_card_of_surjective f hf
  rw [Nat.card_sum, Nat.card_eq_fintype_card (α := Fin _), Nat.card_eq_fintype_card (α := Fin _),
    Fintype.card_fin, Fintype.card_fin] at h
  exact h

/-- The value `(7N - 3 gcd(N, 2))/2` is at most `2 |D_N| - k(D_N)`. -/
theorem value_le (N : ℕ) [NeZero N] (r : ℕ)
    (hb : 2 * Nat.card (DihedralGroup N) - Nat.card (ConjClasses (DihedralGroup N)) ≤ r) :
    ((((7 : ℚ) * (N : ℚ)) - ((3 : ℚ) * ((Nat.gcd N 2 : ℕ) : ℚ))) / (2 : ℚ)) ≤ (r : ℚ) := by
  have hk1 : Nat.card (ConjClasses (DihedralGroup N)) ≤ Nat.card (DihedralGroup N) :=
    Nat.card_le_card_of_surjective _ ConjClasses.mk_surjective
  rw [DihedralGroup.nat_card] at hb hk1
  have hb' : ((2 * (2 * N) - Nat.card (ConjClasses (DihedralGroup N)) : ℕ) : ℚ) ≤ (r : ℚ) := by
    exact_mod_cast hb
  rw [Nat.cast_sub (by omega)] at hb'
  push_cast at hb'
  rcases Nat.even_or_odd N with ⟨m, hm⟩ | hodd
  · have hg : Nat.gcd N 2 = 2 := Nat.gcd_eq_right ⟨m, by omega⟩
    have hk := card_conjClasses_dihedral_le N
    have h2 : N / 2 = m := by omega
    rw [h2] at hk
    have hk' : (Nat.card (ConjClasses (DihedralGroup N)) : ℚ) ≤ (m : ℚ) + 3 := by
      exact_mod_cast (show Nat.card (ConjClasses (DihedralGroup N)) ≤ m + 3 by omega)
    have hN : (N : ℚ) = 2 * (m : ℚ) := by rw [hm]; push_cast; ring
    rw [hg, hN]
    rw [hN] at hb'
    push_cast
    linarith
  · obtain ⟨m, hm⟩ := hodd
    have hg : Nat.gcd N 2 = 1 := by
      rw [Nat.gcd_comm, Nat.gcd_rec, hm]
      norm_num [Nat.add_mod]
    have hk := DihedralGroup.card_conjClasses_odd (n := N) ⟨m, hm⟩
    have h2 : (N + 3) / 2 = m + 2 := by omega
    rw [h2] at hk
    have hk' : (Nat.card (ConjClasses (DihedralGroup N)) : ℚ) = (m : ℚ) + 2 := by
      rw [hk]; push_cast; ring
    have hN : (N : ℚ) = 2 * (m : ℚ) + 1 := by rw [hm]; push_cast; ring
    rw [hg, hN]
    rw [hN] at hb'
    push_cast
    linarith

theorem main (N : ℕ) [NeZero N] (R : Type) [Field R] :
    ((((7 : ℚ) * (N : ℚ)) - ((3 : ℚ) * ((Nat.gcd N 2 : ℕ) : ℚ))) / (2 : ℚ)) ≤ ((OpenTanuki.bilinearRank (Catalogue.dihedralGroupAlgebraMultiplication N R) : ℕ) : ℚ) := by
  refine value_le N _ ?_
  exact (two_mul_card_sub_le_quadraticComplexity_monoidAlgebra R (DihedralGroup N)).trans
    (quadraticComplexity_bilinearPolynomials_le_bilinearRank _)

end GroupAlgebras.R022334