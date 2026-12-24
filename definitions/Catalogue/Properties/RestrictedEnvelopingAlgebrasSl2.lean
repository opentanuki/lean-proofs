import Catalogue.RestrictedEnvelopingAlgebrasSl2
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the restricted enveloping algebras `u(sl_2)` that the record O000280 asserts
and that are proved here, and their commutativity.

* The monomial `1 = f^0 h^0 e^0` is an identity, so `u(sl_2)` is unital (`isUnital`): with the
  monomial `1` on one side, the shift `k` vanishes, the polynomial `Q_0(h)` is `h^b` with all roots
  `0`, and its reduced coefficient at `h^B` is `1` for `B = b < p` and `0` otherwise
  (`reducedCoeff_replicate_zero`, `coeff_zero_left`, `coeff_zero_right`).
* For `p ≥ 2` it is not commutative (`not_isCommutative`): `ef = fe + h`, so the coordinate of
  `ef` at `h` is `1`, while that of `fe` is `0`.

The claim that `u(sl_2)` is associative rests on the normal-ordering identity behind the structure
constants, which is not proved here. -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal

namespace RestrictedEnvelopingAlgebrasSl2

/-- The elementary symmetric functions of a list of zeros: `e_0 = 1` and `e_j = 0` for `j ≥ 1`. -/
theorem esymm_replicate_zero (n j : ℕ) :
    esymm (List.replicate n 0) j = if j = 0 then 1 else 0 := by
  rcases j with _ | j
  · simp [esymm, List.sublistsLen_zero]
  · rw [esymm, ite_eq_right (Nat.succ_ne_zero j)]
    refine List.sum_eq_zero fun x hx => ?_
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hx
    obtain ⟨hsub, hlen⟩ := List.mem_sublistsLen.1 hs
    have hall : ∀ b ∈ s, b = 0 := fun b hb => List.eq_of_mem_replicate (hsub.subset hb)
    rw [List.eq_replicate_iff.2 ⟨rfl, hall⟩, List.prod_replicate, hlen, zero_pow (Nat.succ_ne_zero j)]

/-- The reduced coefficients of `h^b`, for `b < p`: `1` at `h^b` and `0` elsewhere. -/
theorem reducedCoeff_replicate_zero {p b : ℕ} (hb : b < p) (B : ℕ) :
    reducedCoeff p (List.replicate b 0) B = if b = B then 1 else 0 := by
  rw [reducedCoeff, List.length_replicate, sum_eq_single b (fun n hn hnb => ?_)
    (fun h => absurd (mem_range.2 (Nat.lt_succ_self b)) h)]
  · rw [Nat.sub_self, esymm_replicate_zero, reduceExp, ite_eq_left hb]
    simp
  · have hn' := mem_range.1 hn
    simp [esymm_replicate_zero, show b - n ≠ 0 by omega]

/-- The structure constants with the monomial `1` on the left: `coeff 1 y z` is `1` when `y = z`
and `0` otherwise. -/
theorem coeff_zero_left {p : ℕ} (hp : 0 < p) (y z : Fin p × Fin p × Fin p) :
    coeff p (⟨0, hp⟩, ⟨0, hp⟩, ⟨0, hp⟩) y z = if y = z then 1 else 0 := by
  by_cases hyz : y = z
  · subst hyz
    rw [ite_eq_left rfl]
    simp only [coeff]
    rw [ite_eq_left ⟨by omega, by omega, by omega, by omega⟩]
    simp [reducedCoeff_replicate_zero, y.2.1.isLt]
  · rw [ite_eq_right hyz]
    simp only [coeff]
    split_ifs with h
    · obtain ⟨h1, h2, -, h4⟩ := h
      have hk : (y.1 : ℕ) - z.1 = 0 := by omega
      have hb : (y.2.1 : ℕ) ≠ z.2.1 := fun hb =>
        hyz (Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext hb) (Fin.ext (by omega))))
      simp [hk, reducedCoeff_replicate_zero, y.2.1.isLt, hb]
    · rfl

/-- The structure constants with the monomial `1` on the right: `coeff x 1 z` is `1` when `x = z`
and `0` otherwise. -/
theorem coeff_zero_right {p : ℕ} (hp : 0 < p) (x z : Fin p × Fin p × Fin p) :
    coeff p x (⟨0, hp⟩, ⟨0, hp⟩, ⟨0, hp⟩) z = if x = z then 1 else 0 := by
  by_cases hxz : x = z
  · subst hxz
    rw [ite_eq_left rfl]
    simp only [coeff]
    rw [ite_eq_left ⟨by omega, by omega, by omega, by omega⟩]
    simp [reducedCoeff_replicate_zero, x.2.1.isLt]
  · rw [ite_eq_right hxz]
    simp only [coeff]
    split_ifs with h
    · obtain ⟨h1, -, h3, h4⟩ := h
      have hk : (x.1 : ℕ) - z.1 = 0 := by omega
      have hb : (x.2.1 : ℕ) ≠ z.2.1 := fun hb =>
        hxz (Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext hb) (Fin.ext (by omega))))
      simp [hk, reducedCoeff_replicate_zero, x.2.1.isLt, hb]
    · rfl

/-- For `p ≥ 1`, `u(sl_2)` is unital, with identity the monomial `1`, over every field `F` of
characteristic `p`. -/
theorem isUnital {p : ℕ} (hp : 0 < p) (F : Type*) [Field F] [CharP F p] :
    Properties.IsUnital (RestrictedEnvelopingAlgebrasSl2 p F) := by
  refine StructAlg.isUnital_of_tensor ((indexEquiv p).symm (⟨0, hp⟩, ⟨0, hp⟩, ⟨0, hp⟩))
    (fun j k => ?_) (fun i k => ?_)
  · simp only [tensor, numbered, Equiv.apply_symm_apply, coeff_zero_left hp,
      (indexEquiv p).injective.eq_iff]
    split_ifs <;> simp
  · simp only [tensor, numbered, Equiv.apply_symm_apply, coeff_zero_right hp,
      (indexEquiv p).injective.eq_iff]
    split_ifs <;> simp

/-- For `p ≥ 2`, `u(sl_2)` is not commutative over any field `F` of characteristic `p`: the
coordinate of `ef` at `h` is `1`, while that of `fe` is `0`. -/
theorem not_isCommutative {p : ℕ} (hp : 2 ≤ p) (F : Type*) [Field F] [CharP F p] :
    ¬IsCommutative (RestrictedEnvelopingAlgebrasSl2 p F) := by
  have h0 : 0 < p := by omega
  have h1 : 1 < p := by omega
  have hred : reducedCoeff p [0] 1 = 1 := by
    simp [reducedCoeff, reduceExp, esymm, Finset.sum_range_succ, h0, h1]
  have hef : coeff p (⟨0, h0⟩, ⟨0, h0⟩, ⟨1, h1⟩) (⟨1, h1⟩, ⟨0, h0⟩, ⟨0, h0⟩)
      (⟨0, h0⟩, ⟨1, h1⟩, ⟨0, h0⟩) = 1 := by
    simp only [coeff]
    split_ifs with hc
    · simp [hred]
    · exact absurd (by decide) hc
  have hfe : coeff p (⟨1, h1⟩, ⟨0, h0⟩, ⟨0, h0⟩) (⟨0, h0⟩, ⟨0, h0⟩, ⟨1, h1⟩)
      (⟨0, h0⟩, ⟨1, h1⟩, ⟨0, h0⟩) = 0 := by
    simp only [coeff]
    split_ifs with hc
    · exact absurd hc (by decide)
    · rfl
  refine not_isCommutative_of_tensor (i := (indexEquiv p).symm (⟨0, h0⟩, ⟨0, h0⟩, ⟨1, h1⟩))
    (j := (indexEquiv p).symm (⟨1, h1⟩, ⟨0, h0⟩, ⟨0, h0⟩))
    (k := (indexEquiv p).symm (⟨0, h0⟩, ⟨1, h1⟩, ⟨0, h0⟩)) ?_
  simp only [tensor, numbered, Equiv.apply_symm_apply, hef, hfe, Int.cast_one, Int.cast_zero]
  exact one_ne_zero

end RestrictedEnvelopingAlgebrasSl2

end Catalogue
