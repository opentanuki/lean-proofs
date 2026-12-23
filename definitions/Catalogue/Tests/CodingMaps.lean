import Catalogue.Maps.ReedSolomonEvaluationEncoding
import Catalogue.Maps.ReedSolomonGeneratorEncoding
import Catalogue.Maps.ReedSolomonSystematicEncoding
import Catalogue.Maps.ReedSolomonSyndromes
import Catalogue.Maps.BchEncoding
import Catalogue.Maps.BchSyndromes
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Field.ZMod

/-! Checks of the coding maps against the records M001391, M001392, M001393, M001394, M001395,
and M001396, with values computed outside Lean from the records' formulas. Reed-Solomon codes over
`ZMod 7` with `α = 3`, of multiplicative order `6`, `n = 6`, `k = 4`, and `b = 1`, so that
`𝔤 = (x - 3)(x - 9) = x^2 + 2x + 6`: the message `(1, 2, 3, 4)` is encoded as `(6, 0, 2, 4, 4, 4)`
by the generator polynomial and as `(1, 3, 1, 2, 3, 4)` systematically (since
`x^2u mod 𝔤 = 6 + 4x`), both have zero syndromes, and the word `x` has syndromes `(3, 2)`. Encoding
by evaluation at `1, …, 6` takes `(1, 2, 3)` to `(6, 3, 6, 1, 2, 2)`. The binary BCH code of length
`7` with `L = K[y]/(y^3 + y + 1)`, `α = y`, `b = 1`, and `δ = 3` has the generator polynomial
`h = x^3 + x + 1`, the least common multiple of the minimal polynomials of `α` and `α^2`; it encodes
`(1, 0, 1, 1)` as `(1, 1, 1, 1, 1, 1, 1)`, and the syndromes of the word `x^3` are
`α^3 = 1 + y` and `α^6 = 1 + y^2`. With `δ = 5` the minimal polynomials of `α`, `α^2`, `α^4` are
`h` and that of `α^3` is `x^3 + x^2 + 1`, so the generator polynomial is their product
`x^6 + x^5 + x^4 + x^3 + x^2 + x + 1`, `k = 1`, and `(1)` is encoded as `(1, 1, 1, 1, 1, 1, 1)`. -/

namespace Catalogue.Tests.CodingMaps

open Catalogue Polynomial

/-! Reed-Solomon codes over `ZMod 7`. -/

instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem order_three : orderOf (3 : ZMod 7) = 6 :=
  orderOf_eq_iff (by norm_num) |>.mpr ⟨by decide, by decide⟩

example : reedSolomonEvaluationEncoding 6 3 (ZMod 7) ![1, 2, 3, 4, 5, 6] (by decide) ![1, 2, 3] =
    ![6, 3, 6, 1, 2, 2] := by
  decide

theorem seven : (7 : Polynomial (ZMod 7)) = 0 := by
  rw [← map_ofNat C 7, show (OfNat.ofNat 7 : ZMod 7) = 0 from rfl, map_zero]

theorem gen_eq : reedSolomonGenerator 6 4 1 (3 : ZMod 7) = X ^ 2 + C 2 * X + C 6 := by
  rw [reedSolomonGenerator, show Finset.Ico 1 (1 + 6 - 4) = {1, 2} by decide,
    Finset.prod_pair (by decide), pow_one,
    show C ((3 : ZMod 7) ^ 2) = 9 by
      rw [map_pow, show C (3 : ZMod 7) = 3 from map_ofNat C 3]; norm_num,
    show C (3 : ZMod 7) = 3 from map_ofNat C 3,
    show C (2 : ZMod 7) = 2 from map_ofNat C 2, show C (6 : ZMod 7) = 6 from map_ofNat C 6]
  linear_combination (3 - 2 * X) * seven

theorem gen_coeff (m : ℕ) : (reedSolomonGenerator 6 4 1 (3 : ZMod 7)).coeff m =
    if m = 0 then 6 else if m = 1 then 2 else if m = 2 then 1 else 0 := by
  rw [gen_eq]
  rcases m with _ | _ | _ | m <;> simp [coeff_X, coeff_C, coeff_X_pow]

example : reedSolomonGeneratorEncoding 6 4 1 (ZMod 7) 3 order_three ![1, 2, 3, 4] =
    ![6, 0, 2, 4, 4, 4] := by
  simp only [reedSolomonGeneratorEncoding, polyMulEncoding, Matrix.mulVecLin_apply, gen_coeff]
  decide

example : reedSolomonSyndromes 6 4 1 (ZMod 7) 3 order_three ![6, 0, 2, 4, 4, 4] = ![0, 0] ∧
    reedSolomonSyndromes 6 4 1 (ZMod 7) 3 order_three ![0, 1, 0, 0, 0, 0] = ![3, 2] ∧
    reedSolomonSyndromes 6 4 1 (ZMod 7) 3 order_three ![1, 3, 1, 2, 3, 4] = ![0, 0] := by
  decide

theorem gen_monic : (reedSolomonGenerator 6 4 1 (3 : ZMod 7)).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => monic_X_sub_C _

example : reedSolomonSystematicEncoding 6 4 1 (ZMod 7) 3 order_three ![1, 2, 3, 4] =
    ![1, 3, 1, 2, 3, 4] := by
  have hU : (∑ i : Fin 4, monomial (i : ℕ) ((![1, 2, 3, 4] : Fin 4 → ZMod 7) i)) =
      C 1 + C 2 * X + C 3 * X ^ 2 + C 4 * X ^ 3 := by
    simp [Fin.sum_univ_four, ← C_mul_X_pow_eq_monomial]
  have hmod : (X ^ (6 - 4) * (C 1 + C 2 * X + C 3 * X ^ 2 + C 4 * X ^ 3)) %ₘ
      reedSolomonGenerator 6 4 1 (3 : ZMod 7) = C 6 + C 4 * X := by
    refine (div_modByMonic_unique (C 6 + C 2 * X + C 2 * X ^ 2 + C 4 * X ^ 3) _ gen_monic
      ⟨?_, ?_⟩).2
    · rw [gen_eq]
      simp only [show C (1 : ZMod 7) = 1 from map_one C, show C (2 : ZMod 7) = 2 from map_ofNat C 2,
        show C (3 : ZMod 7) = 3 from map_ofNat C 3, show C (4 : ZMod 7) = 4 from map_ofNat C 4,
        show C (6 : ZMod 7) = 6 from map_ofNat C 6]
      rw [show 6 - 4 = 2 from rfl]
      linear_combination (X ^ 4 + 4 * X ^ 3 + 3 * X ^ 2 + 4 * X + 6) * seven
    · rw [gen_eq]
      have hg2 : (X ^ 2 + C (2 : ZMod 7) * X + C 6).natDegree = 2 := by compute_degree!
      refine degree_lt_degree (lt_of_le_of_lt (b := 1) ?_ (by rw [hg2]; norm_num))
      compute_degree
  funext j
  simp only [reedSolomonSystematicEncoding, LinearMap.pi_apply, LinearMap.comp_apply,
    LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.mulLeft_apply, hU,
    modByMonicHom_apply, hmod, lcoeff_apply]
  fin_cases j <;> simp [coeff_X, coeff_C, coeff_X_pow, coeff_C_mul, coeff_X_pow_mul',
    mul_add] <;> decide

/-! The binary BCH code of length `7`. -/

/-- The polynomial `h := y^3 + y + 1` over `ZMod 2`. -/
noncomputable abbrev h : Polynomial (ZMod 2) := X ^ 3 + X + 1

theorem h_monic : h.Monic := by
  unfold h
  monicity!

theorem h_natDegree : h.natDegree = 3 := by
  unfold h
  compute_degree!

theorem h_irreducible : Irreducible h := by
  rw [h_monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [h_natDegree]; norm_num) h_natDegree.le]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  rw [mem_roots h_monic.ne_zero, IsRoot, h] at hx
  simp only [eval_add, eval_pow, eval_X, eval_one] at hx
  revert x
  decide

/-- The root `α := y` of `h`. -/
noncomputable abbrev α : AdjoinRoot h := AdjoinRoot.root h

theorem two_eq_zero : (2 : AdjoinRoot h) = 0 := by
  rw [← map_ofNat (algebraMap (ZMod 2) (AdjoinRoot h)) 2,
    show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]

theorem α_cubed : α ^ 3 = α + 1 := by
  have e := AdjoinRoot.eval₂_root h
  simp only [h, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_one] at e
  linear_combination e - (α + 1) * two_eq_zero

theorem minpoly_α : minpoly (ZMod 2) α = h := by
  rw [AdjoinRoot.minpoly_root h_monic.ne_zero, h_monic.leadingCoeff, inv_one, map_one, mul_one]

theorem minpoly_α_sq : minpoly (ZMod 2) (α ^ 2) = h := by
  have : Fact (Irreducible h) := ⟨h_irreducible⟩
  refine (minpoly.eq_of_irreducible_of_monic h_irreducible ?_ h_monic).symm
  simp only [h, map_add, map_pow, aeval_X, map_one]
  linear_combination (α ^ 3 + α + 1) * α_cubed + (α ^ 2 + α + 1) * two_eq_zero

theorem bch_gen : bchGenerator 1 3 h α = h := by
  rw [bchGenerator, show Finset.range (3 - 1) = insert 0 {1} by decide, Finset.lcm_insert,
    Finset.lcm_singleton]
  simp only [add_zero, pow_one, show 1 + 1 = 2 from rfl, minpoly_α, minpoly_α_sq]
  rw [h_monic.normalize_eq_self, lcm_same, h_monic.normalize_eq_self]

theorem h_coeff (m : ℕ) : h.coeff m = if m = 0 ∨ m = 1 ∨ m = 3 then 1 else 0 := by
  rcases m with _ | _ | _ | _ | m <;> simp [h, coeff_X, coeff_one, coeff_X_pow]

theorem hdeg : h.degree ≤ 3 := by
  unfold h
  compute_degree!

theorem hcoeff : h.coeff 3 = 1 := by
  rw [h_coeff]
  rfl

/-- The basis `1, y, y^2` of `L`. -/
noncomputable abbrev bL : Module.Basis (Fin 3) (ZMod 2) (AdjoinRoot h) :=
  monicQuotientBasis h 3 hdeg hcoeff

theorem bL_apply (i : Fin 3) : bL i = α ^ (i : ℕ) := monicQuotientBasis_apply _ _ _ _ i

theorem order_α : orderOf α = 7 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  refine orderOf_eq_prime ?_ ?_
  · linear_combination (α ^ 4 + α ^ 2 + α + 1) * α_cubed + (α ^ 2 + α) * two_eq_zero
  · intro h1
    have := bL.injective.ne (show (1 : Fin 3) ≠ 0 by decide)
    rw [bL_apply, bL_apply] at this
    exact this (by simpa using h1)

example : bchEncoding 7 3 (ZMod 2) h ⟨h_monic, h_irreducible, h_natDegree⟩ α order_α 1 3 4
    (by rw [bch_gen, h_natDegree]) ![1, 0, 1, 1] = ![1, 1, 1, 1, 1, 1, 1] := by
  simp only [bchEncoding, polyMulEncoding, Matrix.mulVecLin_apply, bch_gen, h_coeff]
  decide

example : bchSyndromes 7 3 (ZMod 2) h hdeg hcoeff α 1 3 (Pi.single 3 1) =
    ![1, 1, 0, 1, 0, 1] := by
  have h3 : α ^ 3 = bL 0 + bL 1 := by
    rw [bL_apply, bL_apply]
    simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one]
    linear_combination α_cubed
  have h6 : α ^ 6 = bL 0 + bL 2 := by
    rw [bL_apply, bL_apply]
    simp only [Fin.val_zero, Fin.val_two, pow_zero]
    linear_combination (α ^ 3 + α + 1) * α_cubed + α * two_eq_zero
  funext o
  obtain ⟨⟨j, t⟩, rfl⟩ := (finProdFinEquiv : Fin 2 × Fin 3 ≃ Fin (2 * 3)).surjective o
  simp only [bchSyndromes, LinearMap.pi_apply, LinearMap.comp_apply,
    Fintype.linearCombination_apply, Pi.single_apply, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Equiv.symm_apply_apply]
  fin_cases j
  · simp only [Fin.zero_eta, add_zero, pow_one,
      show ((3 : Fin 7) : ℕ) = 3 from rfl, h3, map_add, Module.Basis.coord_apply,
      Module.Basis.repr_self, Finsupp.single_apply]
    fin_cases t <;> decide
  · simp only [Fin.mk_one, show 1 + 1 = 2 from rfl, ← pow_mul,
      show ((3 : Fin 7) : ℕ) = 3 from rfl, show 2 * 3 = 6 from rfl, h6, map_add,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    fin_cases t <;> decide

/-! The binary BCH code of length `7` with `δ = 5`. -/

section DesignedDistanceFive

/-- The polynomial `h₃ := x^3 + x^2 + 1` over `ZMod 2`. -/
noncomputable abbrev h₃ : Polynomial (ZMod 2) := X ^ 3 + X ^ 2 + 1

theorem h₃_monic : h₃.Monic := by
  unfold h₃
  monicity!

theorem h₃_natDegree : h₃.natDegree = 3 := by
  unfold h₃
  compute_degree!

theorem h₃_irreducible : Irreducible h₃ := by
  rw [h₃_monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by rw [h₃_natDegree]; norm_num) h₃_natDegree.le]
  refine Multiset.eq_zero_of_forall_notMem fun x hx => ?_
  rw [mem_roots h₃_monic.ne_zero, IsRoot, h₃] at hx
  simp only [eval_add, eval_pow, eval_X, eval_one] at hx
  revert x
  decide

theorem two_poly : (2 : Polynomial (ZMod 2)) = 0 := by
  rw [← map_ofNat C 2, show (OfNat.ofNat 2 : ZMod 2) = 0 from rfl, map_zero]

theorem minpoly_α_cubed : minpoly (ZMod 2) (α ^ 3) = h₃ := by
  have : Fact (Irreducible h) := ⟨h_irreducible⟩
  refine (minpoly.eq_of_irreducible_of_monic h₃_irreducible ?_ h₃_monic).symm
  simp only [h₃, map_add, map_pow, aeval_X, map_one]
  linear_combination (α ^ 6 + α ^ 4 + 2 * α ^ 3 + α ^ 2 + 3 * α + 3) * α_cubed +
    (2 * α ^ 2 + 3 * α + 2) * two_eq_zero

theorem minpoly_α_four : minpoly (ZMod 2) (α ^ 4) = h := by
  have : Fact (Irreducible h) := ⟨h_irreducible⟩
  refine (minpoly.eq_of_irreducible_of_monic h_irreducible ?_ h_monic).symm
  simp only [h, map_add, map_pow, aeval_X, map_one]
  linear_combination (α ^ 9 + α ^ 7 + α ^ 6 + α ^ 5 + 2 * α ^ 4 + 2 * α ^ 3 + 3 * α ^ 2 + 5 * α +
    5) * α_cubed + (4 * α ^ 2 + 5 * α + 3) * two_eq_zero

/-- The product `x^6 + x^5 + x^4 + x^3 + x^2 + x + 1` of `h₃` and `h`. -/
noncomputable abbrev g₇ : Polynomial (ZMod 2) :=
  X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1

theorem bch_gen₅ : bchGenerator 1 5 h α = g₇ := by
  have hcop : IsCoprime h₃ h := ⟨X + 1, X, by
    linear_combination (X ^ 4 + X ^ 3 + X ^ 2 + X) * two_poly⟩
  have hmon : (h₃ * h).Monic := h₃_monic.mul h_monic
  have hl : lcm h₃ h = h₃ * h := by
    rw [lcm_eq_normalize (lcm_dvd (dvd_mul_right _ _) (dvd_mul_left _ _))
      (hcop.mul_dvd (dvd_lcm_left _ _) (dvd_lcm_right _ _)), hmon.normalize_eq_self]
  rw [bchGenerator, show Finset.range (5 - 1) = insert 0 (insert 1 (insert 2 {3})) by decide,
    Finset.lcm_insert, Finset.lcm_insert, Finset.lcm_insert, Finset.lcm_singleton]
  simp only [add_zero, pow_one, show 1 + 1 = 2 from rfl, show 1 + 2 = 3 from rfl,
    show 1 + 3 = 4 from rfl, minpoly_α, minpoly_α_sq, minpoly_α_cubed, minpoly_α_four]
  rw [h_monic.normalize_eq_self, hl, (lcm_eq_right_iff _ _ hmon.normalize_eq_self).mpr
    (dvd_mul_left _ _), (lcm_eq_right_iff _ _ hmon.normalize_eq_self).mpr (dvd_mul_left _ _)]
  linear_combination X ^ 3 * two_poly

theorem g₇_coeff (m : ℕ) : g₇.coeff m = if m ≤ 6 then 1 else 0 := by
  rcases m with _ | _ | _ | _ | _ | _ | _ | m <;>
    simp [g₇, coeff_X, coeff_one, coeff_X_pow]

theorem g₇_natDegree : g₇.natDegree = 6 := by
  unfold g₇
  compute_degree!

example : bchEncoding 7 3 (ZMod 2) h ⟨h_monic, h_irreducible, h_natDegree⟩ α order_α 1 5 1
    (by rw [bch_gen₅, g₇_natDegree]) ![1] = ![1, 1, 1, 1, 1, 1, 1] := by
  simp only [bchEncoding, polyMulEncoding, Matrix.mulVecLin_apply, bch_gen₅, g₇_coeff]
  decide

end DesignedDistanceFive

end Catalogue.Tests.CodingMaps
