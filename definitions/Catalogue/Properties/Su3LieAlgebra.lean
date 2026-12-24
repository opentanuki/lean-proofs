import Catalogue.Su3LieAlgebra
import Catalogue.Properties.Support.Lie

/-! The properties of the real Lie algebra `su(3)` that the record O000323 asserts, in the basis
`T_1, …, T_8`, here `e_0, …, e_7`, with the Gell-Mann structure constants `f_abc`.

* The bracket is a Lie bracket (`isLie`), and it is alternating (`isAnticommutative`).
* `su(3)` is not nilpotent (`not_isNilpotentLie`), since `[T_1, [T_1, T_2]] = -T_2`.
* `su(3)` is simple (`isSimpleLie`) and hence semisimple (`isSemisimpleLie`). The constants `f_abc`
  are totally antisymmetric, so the bilinear form `⟨x, y⟩ := ∑ c, x_c y_c` satisfies
  `⟨[T_d, x], y⟩ = -⟨x, [T_d, y]⟩` (`inner_lie`). If every element `y` of an ideal `I` had
  `y_1 = 0`, the vectors orthogonal to `I` would contain `T_1` and be closed under brackets with
  basis elements, so they would contain every basis element, whose brackets with `T_1` give all of
  them, and `I` would be zero. So a nonzero ideal has an element `y` with `y_1 ≠ 0`. Since
  `ad T_3` has `ad T_3^2 = -1` on the span of `T_1, T_2`, `-1/4` on the span of `T_4, …, T_7`, and
  `0` on the span of `T_3, T_8`, the element `(4/3) ad T_3^4 (y) + (1/3) ad T_3^2 (y)` of `I` is
  `u := y_1 T_1 + y_2 T_2` (`proj`), and `y_1 u - y_2 [T_3, u] = (y_1^2 + y_2^2) T_1` with
  `y_1^2 + y_2^2 > 0`, so `T_1 ∈ I` and hence every basis element is in `I`. -/

namespace Catalogue

open OpenTanuki Properties

namespace Su3LieAlgebra

/-- The bracket of `su(3)` is a Lie bracket: `[x, x] = 0` and the Jacobi identity holds. -/
theorem isLie : IsLie Su3LieAlgebra :=
  isLie_of_leibniz (StructAlg.mul_self_of_tensor (fun i j k => tensor_lie.2.1 j i k) tensor_lie.1)
    (StructAlg.leibniz_of_tensor tensor_lie.2.2)

/-- The bracket of `su(3)` is alternating: `[x, x] = 0`. -/
theorem isAnticommutative : IsAnticommutative Su3LieAlgebra :=
  isLie.1

/-- The ring homomorphism `ℤ[√3] → ℝ` sends `u + v √3` to `u + v √3`. -/
private theorem toReal_mk (u v : ℤ) : toReal ⟨u, v⟩ = u + v * Real.sqrt 3 := by
  simp [toReal, Zsqrtd.lift_apply_apply]

/-- The structure constants are half the images of the entries of the table. -/
private theorem tensor_table (a b c : Fin 8) : tensor a b c = (1 / 2) * toReal (table a b c) := by
  rw [tensor_eq, tensorZ_eq_table]

/-- The table is antisymmetric in its last two indices. -/
private theorem table_anti2 : ∀ a b c : Fin 8, table a c b = -table a b c := by
  decide +kernel

/-- The structure constants are antisymmetric in their last two indices. -/
private theorem tensor_anti2 (a b c : Fin 8) : tensor a c b = -tensor a b c := by
  rw [tensor_table, tensor_table, table_anti2, map_neg]
  ring

/-- The coordinates of `[e_d, x]`. -/
private theorem lie_apply (d : Fin 8) (x : Su3LieAlgebra) (c : Fin 8) :
    (⁅basis d, x⁆ : Su3LieAlgebra) c = ∑ m, tensor d m c * x m :=
  StructAlg.basis_mul_apply_eq_sum d x c

/-- The coordinates of a basis element. -/
private theorem basis_apply' (i k : Fin 8) : basis i k = if i = k then 1 else 0 :=
  StructAlg.basis_apply i k

/-- The brackets of basis elements, as the structure constants. -/
private theorem lie_basis_apply (i j k : Fin 8) :
    (⁅basis i, basis j⁆ : Su3LieAlgebra) k = tensor i j k :=
  StructAlg.basis_mul_basis_apply i j k

/-- An element is the combination of the basis elements with its coordinates. -/
private theorem eq_sum (x : Su3LieAlgebra) : x = ∑ n, x n • basis n :=
  (StructAlg.basis.sum_repr x).symm

/-- The tactic for identities between brackets of basis elements. -/
local macro "su3_basis" : tactic =>
  `(tactic| (
    refine StructAlg.ext fun k => ?_
    rw [lie_basis_apply, tensor_table]
    fin_cases k <;> simp [table, toReal_mk, basis_apply'] <;> ring))

/-- `[T_1, T_2] = T_3`. -/
private theorem lie_01 : (⁅basis 0, basis 1⁆ : Su3LieAlgebra) = basis 2 := by su3_basis
/-- `[T_1, T_3] = -T_2`. -/
private theorem lie_02 : (⁅basis 0, basis 2⁆ : Su3LieAlgebra) = -basis 1 := by su3_basis
/-- `[T_2, T_1] = -T_3`. -/
private theorem lie_10 : (⁅basis 1, basis 0⁆ : Su3LieAlgebra) = -basis 2 := by su3_basis
/-- `[T_3, T_1] = T_2`. -/
private theorem lie_20 : (⁅basis 2, basis 0⁆ : Su3LieAlgebra) = basis 1 := by su3_basis
/-- `[T_3, T_2] = -T_1`. -/
private theorem lie_21 : (⁅basis 2, basis 1⁆ : Su3LieAlgebra) = -basis 0 := by su3_basis
/-- `[T_3, T_4] = T_5 / 2`. -/
private theorem lie_23 : (⁅basis 2, basis 3⁆ : Su3LieAlgebra) = (1 / 2 : ℝ) • basis 4 := by
  su3_basis
/-- `[T_3, T_5] = -T_4 / 2`. -/
private theorem lie_24 : (⁅basis 2, basis 4⁆ : Su3LieAlgebra) = -((1 / 2 : ℝ) • basis 3) := by
  su3_basis
/-- `[T_3, T_6] = -T_7 / 2`. -/
private theorem lie_25 : (⁅basis 2, basis 5⁆ : Su3LieAlgebra) = -((1 / 2 : ℝ) • basis 6) := by
  su3_basis
/-- `[T_3, T_7] = T_6 / 2`. -/
private theorem lie_26 : (⁅basis 2, basis 6⁆ : Su3LieAlgebra) = (1 / 2 : ℝ) • basis 5 := by
  su3_basis
/-- `[T_3, T_8] = 0`. -/
private theorem lie_27 : (⁅basis 2, basis 7⁆ : Su3LieAlgebra) = 0 := by su3_basis
/-- `[T_4, T_1] = -T_7 / 2`. -/
private theorem lie_30 : (⁅basis 3, basis 0⁆ : Su3LieAlgebra) = -((1 / 2 : ℝ) • basis 6) := by
  su3_basis
/-- `[T_4, T_5] = T_3 / 2 + (√3 / 2) T_8`. -/
private theorem lie_34 : (⁅basis 3, basis 4⁆ : Su3LieAlgebra) =
    (1 / 2 : ℝ) • basis 2 + (Real.sqrt 3 / 2) • basis 7 := by su3_basis
/-- `[T_5, T_1] = T_6 / 2`. -/
private theorem lie_40 : (⁅basis 4, basis 0⁆ : Su3LieAlgebra) = (1 / 2 : ℝ) • basis 5 := by
  su3_basis
/-- `[T_6, T_1] = -T_5 / 2`. -/
private theorem lie_50 : (⁅basis 5, basis 0⁆ : Su3LieAlgebra) = -((1 / 2 : ℝ) • basis 4) := by
  su3_basis
/-- `[T_7, T_1] = T_4 / 2`. -/
private theorem lie_60 : (⁅basis 6, basis 0⁆ : Su3LieAlgebra) = (1 / 2 : ℝ) • basis 3 := by
  su3_basis

/-- `su(3)` is not nilpotent: `[T_1, [T_1, T_2]] = -T_2`. -/
theorem not_isNilpotentLie : ¬ IsNilpotentLie Su3LieAlgebra := by
  refine not_isNilpotentLie_of_lie_lie (basis 0) (basis 1) (basis.ne_zero 1) ?_
  rw [lie_01, lie_02]

/-- The form `⟨x, y⟩ := ∑ c, x_c y_c` is invariant: `⟨[e_d, x], y⟩ = -⟨x, [e_d, y]⟩`. -/
theorem inner_lie (d : Fin 8) (x y : Su3LieAlgebra) :
    ∑ c, (⁅basis d, x⁆ : Su3LieAlgebra) c * y c = -∑ c, x c * (⁅basis d, y⁆ : Su3LieAlgebra) c := by
  simp only [lie_apply, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun c _ => ?_
  rw [tensor_anti2]
  ring

/-- The part of `y` along `T_1` and `T_2`:
`(4/3) ad T_3^4 (y) + (1/3) ad T_3^2 (y) = y_1 T_1 + y_2 T_2`. -/
theorem proj (y : Su3LieAlgebra) :
    (4 / 3 : ℝ) • ⁅basis 2, ⁅basis 2, ⁅basis 2, ⁅basis 2, y⁆⁆⁆⁆ +
        (1 / 3 : ℝ) • ⁅basis 2, ⁅basis 2, y⁆⁆ = y 0 • basis 0 + y 1 • basis 1 := by
  conv_lhs => rw [eq_sum y]
  simp only [Fin.sum_univ_eight, lie_add, lie_smul, lie_neg, lie_self, lie_20, lie_21,
    lie_23, lie_24, lie_25, lie_26, lie_27, smul_zero, smul_neg, add_zero]
  module

/-- The form `⟨y, e_k⟩` is the coordinate `y_k`. -/
private theorem inner_basis (y : Su3LieAlgebra) (k : Fin 8) : ∑ c, y c * basis k c = y k := by
  rw [Finset.sum_eq_single k (fun c _ hc => by rw [basis_apply', ite_eq_right (Ne.symm hc),
    mul_zero]) (by simp), basis_apply', ite_eq_left rfl, mul_one]

/-- The orthogonal of an ideal: the vectors `v` with `⟨y, v⟩ = 0` for every `y ∈ I`. -/
private def Perp (I : LieIdeal ℝ Su3LieAlgebra) (v : Su3LieAlgebra) : Prop :=
  ∀ y ∈ I, ∑ c, y c * v c = 0

/-- The orthogonal of an ideal is closed under brackets with basis elements. -/
private theorem Perp.lie {I : LieIdeal ℝ Su3LieAlgebra} {v : Su3LieAlgebra} (hv : Perp I v)
    (d : Fin 8) : Perp I ⁅basis d, v⁆ := fun y hy => by
  rw [← neg_eq_zero, ← inner_lie, hv _ (I.lie_mem hy)]

/-- The orthogonal of an ideal is closed under nonzero scalar factors. -/
private theorem Perp.of_smul {I : LieIdeal ℝ Su3LieAlgebra} {v : Su3LieAlgebra} {c : ℝ}
    (hc : c ≠ 0) (hv : Perp I (c • v)) : Perp I v := fun y hy => by
  have := hv y hy
  simp only [StructAlg.smul_apply, mul_left_comm (y _) c, ← Finset.mul_sum] at this
  exact (mul_eq_zero.mp this).resolve_left hc

/-- The orthogonal of an ideal is closed under negation. -/
private theorem Perp.of_neg {I : LieIdeal ℝ Su3LieAlgebra} {v : Su3LieAlgebra}
    (hv : Perp I (-v)) : Perp I v := fun y hy => by
  have := hv y hy
  simp only [StructAlg.neg_apply, mul_neg, Finset.sum_neg_distrib, neg_eq_zero] at this
  exact this

/-- If `v + w` and `w` are orthogonal to an ideal, so is `v`. -/
private theorem Perp.of_add {I : LieIdeal ℝ Su3LieAlgebra} {v w : Su3LieAlgebra}
    (hvw : Perp I (v + w)) (hw : Perp I w) : Perp I v := fun y hy => by
  have h1 := hvw y hy
  have h2 := hw y hy
  simp only [StructAlg.add_apply, mul_add, Finset.sum_add_distrib, h2, add_zero] at h1
  exact h1

/-- An ideal whose elements all have zero coordinate along `T_1` is zero. -/
private theorem eq_zero_of_coord_zero (I : LieIdeal ℝ Su3LieAlgebra)
    (h : ∀ y ∈ I, y 0 = 0) {x : Su3LieAlgebra} (hx : x ∈ I) : x = 0 := by
  have h0 : Perp I (basis 0) := fun y hy => by
    rw [inner_basis, h y hy]
  have h1 : Perp I (basis 1) := by have := h0.lie 2; rwa [lie_20] at this
  have h2 : Perp I (basis 2) := by have := h0.lie 1; rw [lie_10] at this; exact this.of_neg
  have h3 : Perp I (basis 3) := by
    have := h0.lie 6; rw [lie_60] at this; exact this.of_smul (by norm_num)
  have h4 : Perp I (basis 4) := by
    have := h0.lie 5; rw [lie_50] at this; exact this.of_neg.of_smul (by norm_num)
  have h5 : Perp I (basis 5) := by
    have := h0.lie 4; rw [lie_40] at this; exact this.of_smul (by norm_num)
  have h6 : Perp I (basis 6) := by
    have := h0.lie 3; rw [lie_30] at this; exact this.of_neg.of_smul (by norm_num)
  have h7 : Perp I (basis 7) := by
    have := h4.lie 3
    rw [lie_34, add_comm] at this
    have h2' : Perp I ((1 / 2 : ℝ) • basis 2) := fun y hy => by
      have := h2 y hy
      simp only [StructAlg.smul_apply, mul_left_comm (y _), ← Finset.mul_sum, this, mul_zero]
    exact (this.of_add h2').of_smul (by positivity)
  have hall : ∀ k, Perp I (basis k) := by
    intro k; fin_cases k <;> assumption
  refine StructAlg.ext fun k => ?_
  have := hall k x hx
  rwa [inner_basis] at this

/-- `su(3)` is simple: its bracket is not zero, and its only ideals are `0` and `su(3)`. -/
theorem isSimpleLie : IsSimpleLie ℝ Su3LieAlgebra := by
  refine isSimpleLie_of_mem ⟨basis 0, basis 1, by rw [lie_01]; exact basis.ne_zero 2⟩
    fun I x hx hx0 => ?_
  -- an element `y` of `I` with `y_1 ≠ 0`
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ I, y 0 ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hx0 (eq_zero_of_coord_zero I hc hx)
  have hu : y 0 • basis 0 + y 1 • basis 1 ∈ I := by
    rw [← proj]
    exact I.add_mem (I.smul_mem _ (I.lie_mem (I.lie_mem (I.lie_mem (I.lie_mem hy)))))
      (I.smul_mem _ (I.lie_mem (I.lie_mem hy)))
  have hw := I.lie_mem (x := basis 2) hu
  simp only [lie_add, lie_smul, lie_20, lie_21, smul_neg] at hw
  have h0 : (y 0 * y 0 + y 1 * y 1) • basis 0 ∈ I := by
    have key : (y 0 * y 0 + y 1 * y 1) • basis 0 =
        y 0 • (y 0 • basis 0 + y 1 • basis 1) - y 1 • (y 0 • basis 1 + -(y 1 • basis 0)) := by
      module
    rw [key]
    exact I.sub_mem (I.smul_mem _ hu) (I.smul_mem _ hw)
  have hb0 := lieIdeal_mem_of_smul_mem I
    (ne_of_gt (by nlinarith [mul_self_pos.mpr hy0, mul_self_nonneg (y 1)])) h0
  -- every basis element is in `I`
  have hneg : ∀ v : Su3LieAlgebra, -v ∈ I → v ∈ I := fun v hv => by simpa using I.neg_mem hv
  have b1 : basis 1 ∈ I := by have := I.lie_mem (x := basis 2) hb0; rwa [lie_20] at this
  have b2 : basis 2 ∈ I := by
    have := I.lie_mem (x := basis 1) hb0; rw [lie_10] at this; exact hneg _ this
  have b3 : basis 3 ∈ I := by
    have := I.lie_mem (x := basis 6) hb0; rw [lie_60] at this
    exact lieIdeal_mem_of_smul_mem I (by norm_num) this
  have b4 : basis 4 ∈ I := by
    have := I.lie_mem (x := basis 5) hb0; rw [lie_50] at this
    exact lieIdeal_mem_of_smul_mem I (by norm_num) (hneg _ this)
  have b5 : basis 5 ∈ I := by
    have := I.lie_mem (x := basis 4) hb0; rw [lie_40] at this
    exact lieIdeal_mem_of_smul_mem I (by norm_num) this
  have b6 : basis 6 ∈ I := by
    have := I.lie_mem (x := basis 3) hb0; rw [lie_30] at this
    exact lieIdeal_mem_of_smul_mem I (by norm_num) (hneg _ this)
  have b7 : basis 7 ∈ I := by
    have := I.lie_mem (x := basis 3) b4
    rw [lie_34] at this
    have := I.sub_mem this (I.smul_mem (1 / 2 : ℝ) b2)
    rw [add_sub_cancel_left] at this
    exact lieIdeal_mem_of_smul_mem I (by positivity) this
  refine lieIdeal_eq_top_of_basis basis I fun k => ?_
  fin_cases k <;> assumption

/-- `su(3)` is semisimple, since it is simple. -/
theorem isSemisimpleLie : IsSemisimpleLie ℝ Su3LieAlgebra :=
  isSimpleLie.isSemisimpleLie

end Su3LieAlgebra

end Catalogue
