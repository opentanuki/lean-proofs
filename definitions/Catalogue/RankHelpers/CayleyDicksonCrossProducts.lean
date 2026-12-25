import OpenTanuki.Bilinear.NaiveBounds
import Catalogue.CayleyDicksonAlgebras

/-! Tensor rank bounds for the cross product `u × v := Im(uv)` of pure elements of the
Cayley-Dickson algebra `A_n`, a bilinear map on the `N := 2^n - 1` coordinates of the imaginary
part.

The cross product is the product of `A_n` restricted to pure elements and followed by the
projection to the imaginary part, so its rank is at most the rank of the product. When `2` is
invertible, the cross product is also half the imaginary part of the commutator on pure elements,
so its rank is at most the rank of the commutator. These two restrictions carry every upper bound
on the product and on the commutator over to the cross product.

The other two bounds are elementary. The product `e_a e_a = -e_0` of an imaginary basis element
with itself is real, so only the `N (N - 1)` pairs of distinct imaginary basis elements need a
product. For `n ≥ 2`, every imaginary basis element `e_a` is, up to sign, the product
`e_b e_{a ⊕ b}` of two others, so the values of the cross product span its whole output, and its
rank over a field is at least `N`. -/

namespace Catalogue.CayleyDicksonAlgebras

open OpenTanuki Module

/-- The rank of the cross product of pure elements of `A_n` is at most the rank of the product
of `A_n`, of which it is a restriction. -/
theorem bilinearRank_crossProduct_le_multiplication (n : ℕ) (R : Type*) [CommRing R]
    [StrongRankCondition R] :
    bilinearRank (cayleyDicksonCrossProduct n R) ≤ bilinearRank (cayleyDicksonMultiplication n R) :=
  bilinearRank_comp_le _ _ (ofPure n R) (ofPure n R) (imPart n R) fun _ _ => rfl

/-- When `2` is invertible, the rank of the cross product of pure elements of `A_n` is at most the
rank of the commutator of `A_n`, since `u × v = Im(uv - vu) / 2` for pure `u` and `v`. -/
theorem bilinearRank_crossProduct_le_commutator (n : ℕ) (R : Type*) [CommRing R]
    [StrongRankCondition R] (h2 : IsUnit (2 : R)) :
    bilinearRank (cayleyDicksonCrossProduct n R) ≤ bilinearRank (cayleyDicksonCommutator n R) := by
  refine bilinearRank_comp_le _ _ (ofPure n R) (ofPure n R) ((↑h2.unit⁻¹ : R) • imPart n R)
    fun u v => ?_
  have h := LinearMap.congr_fun₂ (imPart_commutator_ofPure n (R := R)) u v
  simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.smul_apply] at h
  rw [LinearMap.smul_apply, h, smul_smul, IsUnit.val_inv_mul, one_smul]

/-- The rank of the cross product of pure elements of `A_n` is at most `N (N - 1) = N N - N` with
`N := 2^n - 1`: one product for each pair of distinct imaginary basis elements. -/
theorem bilinearRank_crossProduct_le (n : ℕ) (R : Type*) [CommRing R] [StrongRankCondition R] :
    bilinearRank (cayleyDicksonCrossProduct n R) ≤ (2 ^ n - 1) * (2 ^ n - 1) - (2 ^ n - 1) := by
  classical
  have h := bilinearRank_le_card_support (Pi.basisFun R (Fin (2 ^ n - 1)))
    (Pi.basisFun R (Fin (2 ^ n - 1))) (f := cayleyDicksonCrossProduct n R) Finset.univ.offDiag
    fun i j hij => by
      have hij : i = j := by simpa [Finset.mem_offDiag] using hij
      subst hij
      rw [Pi.basisFun_apply]
      exact crossProduct_single_self n i
  rwa [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin] at h

/-- The imaginary part of the basis element `e_{k + 1}` is the standard basis vector at `k`. -/
theorem imPart_basis_eq_single (n : ℕ) {R : Type*} [CommRing R] (a : Fin (2 ^ n))
    (k : Fin (2 ^ n - 1)) (h : (a : ℕ) = k + 1) : imPart n R (basis n R a) = Pi.single k 1 := by
  funext m
  rw [imPart_basis, Pi.single_apply, h]
  simp only [Nat.add_right_cancel_iff, Fin.ext_iff, eq_comm]

/-- For `n ≥ 2`, the cross product of pure elements of `A_n` has rank at least `N := 2^n - 1` over
every field: each standard basis vector of the output is a value. -/
theorem le_bilinearRank_crossProduct (n : ℕ) (hn : 2 ≤ n) (F : Type*) [Field F] :
    2 ^ n - 1 ≤ bilinearRank (cayleyDicksonCrossProduct n F) := by
  have h4 : 2 ^ 2 ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have h := card_le_bilinearRank_of_basis_values (Pi.basisFun F (Fin (2 ^ n - 1)))
    (cayleyDicksonCrossProduct n F) Finset.univ fun k _ => by
      -- `e_a = s e_b e_c` with `a := k + 1`, `b ∈ {1, 2}` other than `a`, and `c := a ⊕ b`
      set a : ℕ := (k : ℕ) + 1 with ha_def
      have ha : a < 2 ^ n := by have := k.isLt; omega
      set b : ℕ := if a = 1 then 2 else 1 with hb_def
      have hb1 : 1 ≤ b := by rw [hb_def]; split_ifs <;> omega
      have hb : b < 2 ^ n := by rw [hb_def]; split_ifs <;> omega
      have hab : a ≠ b := by rw [hb_def]; split_ifs <;> omega
      set c : ℕ := a ^^^ b with hc_def
      have hc : c < 2 ^ n := Nat.xor_lt_two_pow ha hb
      have hbc : b ^^^ c = a := by
        rw [hc_def, Nat.xor_comm a b, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
      have hc1 : 1 ≤ c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · rw [h0, Nat.xor_zero] at hbc
          exact absurd hbc.symm hab
        · exact h0
      refine ⟨Pi.single ⟨b - 1, by omega⟩ 1,
        (cdSign n b c : F) • Pi.single ⟨c - 1, by omega⟩ 1, ?_⟩
      rw [map_smul, crossProduct_single, smul_smul, Pi.basisFun_apply]
      have hb' : b - 1 + 1 = b := Nat.sub_add_cancel hb1
      have hc' : c - 1 + 1 = c := Nat.sub_add_cancel hc1
      simp only [hb', hc']
      rw [← Int.cast_mul, cdSign_mul_self, Int.cast_one, one_smul]
      exact imPart_basis_eq_single n _ k hbc
  simpa using h

end Catalogue.CayleyDicksonAlgebras
