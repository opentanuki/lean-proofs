import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Real.Basic
import Catalogue.JordanSpinFactors
import OpenTanuki.Bilinear.UniformSubstitution
import OpenTanuki.Bilinear.Substitution
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Over the real numbers, the product `(a, u) ∘ (b, v) = (ab + u · v, av + bu)` of the Jordan spin
factor `J(ℝ^m)`, `m ≥ 2`, has tensor rank `2m`. The product is concise in the first argument, and
when `a ≠ 0` the products `x ∘ e_j = x_j e_0 + a e_j`, `1 ≤ j ≤ m`, are linearly independent; so a
slice of rank `m` survives the substitution of `m` first factors, and the rank is at least `2m`.
With `r := √m`, the `2m` products `(a ± r u_j)(b ± r v_j)` give `ab + u · v` as their sum divided by
`2m` and `av_j + bu_j` as the difference for `j` divided by `2r`. -/

namespace JordanSpinFactors.R004540
open OpenTanuki Catalogue Module

/-- A family of coordinate vectors that vanish above increasing positions, where they are nonzero,
is linearly independent. -/
theorem linearIndependent_of_highest {F : Type*} [Field F] {s n : ℕ} (w : Fin s → Fin n → F)
    (hi : Fin s → Fin n) (hhi : StrictMono hi) (hz : ∀ t c, hi t < c → w t c = 0)
    (hnz : ∀ t, w t (hi t) ≠ 0) : LinearIndependent F w := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro l hl
  by_contra hne
  obtain ⟨t1, ht1⟩ := not_forall.mp hne
  let S := Finset.univ.filter fun t => l t ≠ 0
  have hS : S.Nonempty := ⟨t1, by simp [S, ht1]⟩
  have ht0 : l (S.max' hS) ≠ 0 := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hmax : ∀ t, l t ≠ 0 → t ≤ S.max' hS := fun t ht => S.le_max' t (by simp [S, ht])
  have hc := congrFun hl (hi (S.max' hS))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
  rw [Finset.sum_eq_single (S.max' hS)] at hc
  · exact (mul_ne_zero ht0 (hnz _)) hc
  · intro t _ htt
    by_cases hlt : l t = 0
    · simp [hlt]
    · have : t < S.max' hS := lt_of_le_of_ne (hmax t hlt) htt
      rw [hz t _ (hhi this), mul_zero]
  · simp

section Spin

variable (m : ℕ) (F : Type*) [Field F]

theorem spin_mul_basis (v : JordanSpinFactors m F) (b c : Fin (m + 1)) :
    (v * JordanSpinFactors.basis m F b) c = ∑ a, Tensor.spinFactor F m a b c * v a := by
  rw [StructAlg.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · simp [JordanSpinFactors.basis, StructAlg.basis_apply]
  · intro b' _ hb'
    simp [JordanSpinFactors.basis, StructAlg.basis_apply, Ne.symm hb']
  · simp

theorem sf_unit (a c : Fin (m + 1)) : Tensor.spinFactor F m a 0 c = if a = c then 1 else 0 := by
  unfold Tensor.spinFactor
  simp only [Fin.ext_iff, Fin.val_zero]
  split_ifs <;> first | rfl | (exfalso; omega) | (exfalso; simp_all)

theorem sf_pos (a b c : Fin (m + 1)) (hb : (b : ℕ) ≠ 0) (hc : (c : ℕ) ≠ 0) :
    Tensor.spinFactor F m a b c = if (a : ℕ) = 0 ∧ c = b then 1 else 0 := by
  unfold Tensor.spinFactor
  simp only [Fin.ext_iff]
  split_ifs <;> first | rfl | (exfalso; omega)

/-- `x ∘ e_0 = x`. -/
theorem spin_mul_unit (v : JordanSpinFactors m F) (c : Fin (m + 1)) :
    (v * JordanSpinFactors.basis m F 0) c = v c := by
  rw [spin_mul_basis]
  rw [Finset.sum_eq_single c]
  · simp [sf_unit]
  · intro a _ hac
    simp [sf_unit, hac]
  · simp

/-- `x ∘ e_j = x_j e_0 + x_0 e_j` for `j ≥ 1`, read at a coordinate `c ≥ 1`. -/
theorem spin_mul_basis_pos (v : JordanSpinFactors m F) (b c : Fin (m + 1)) (hb : (b : ℕ) ≠ 0)
    (hc : (c : ℕ) ≠ 0) : (v * JordanSpinFactors.basis m F b) c = if c = b then v 0 else 0 := by
  rw [spin_mul_basis]
  simp only [sf_pos m F _ b c hb hc]
  by_cases hcb : c = b
  · simp only [hcb, and_true, ite_true]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro a _ ha
      have : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
      simp [this]
    · simp
  · simp [hcb]

theorem spin_lower : 2 * m ≤ bilinearRank (jordanSpinFactorProduct m F) := by
  let f := jordanSpinFactorProduct m F
  have hf : ∀ x, f x = 0 → x = 0 := by
    intro x hx
    funext c
    have := congrFun (LinearMap.congr_fun hx (JordanSpinFactors.basis m F 0)) c
    change (x * JordanSpinFactors.basis m F 0) c = 0 at this
    rw [spin_mul_unit] at this
    exact this
  let φ : JordanSpinFactors m F →ₗ[F] F :=
    (LinearMap.proj (0 : Fin (m + 1))).comp (StructAlg.equivFun (R := F)).toLinearMap
  have hφ : φ ≠ 0 := by
    intro h
    have := LinearMap.congr_fun h (JordanSpinFactors.basis m F 0)
    simp [φ, JordanSpinFactors.basis, StructAlg.basis_apply] at this
  have hslice : ∀ x, φ x ≠ 0 → m ≤ finrank F (LinearMap.range (f x)) := by
    intro x hx
    have hx0 : x 0 ≠ 0 := hx
    let w : Fin m → JordanSpinFactors m F := fun t => f x (JordanSpinFactors.basis m F t.succ)
    have hli : LinearIndependent F w := by
      refine LinearIndependent.of_comp (StructAlg.equivFun (R := F)).toLinearMap ?_
      refine linearIndependent_of_highest _ (fun t => t.succ) (Fin.strictMono_succ) ?_ ?_
      · intro t c htc
        simp only [Function.comp_apply, LinearEquiv.coe_coe, StructAlg.equivFun_apply, w]
        change (x * JordanSpinFactors.basis m F t.succ) c = 0
        have hc : (c : ℕ) ≠ 0 := by
          have : (t.succ : ℕ) < c := htc
          omega
        rw [spin_mul_basis_pos m F x _ _ (fun h => Fin.succ_ne_zero t (Fin.ext h)) hc]
        simp [ne_of_gt htc]
      · intro t
        simp only [Function.comp_apply, LinearEquiv.coe_coe, StructAlg.equivFun_apply, w]
        change (x * JordanSpinFactors.basis m F t.succ) t.succ ≠ 0
        rw [spin_mul_basis_pos m F x _ _ (fun h => Fin.succ_ne_zero t (Fin.ext h)) (fun h => Fin.succ_ne_zero t (Fin.ext h))]
        simpa using hx0
    have hspan : Submodule.span F (Set.range w) ≤ LinearMap.range (f x) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact LinearMap.mem_range_self _ _
    have := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli, Fintype.card_fin] at this
    exact this
  have hdim : finrank F (JordanSpinFactors m F) = m + 1 := finrank_eq_of_basis (JordanSpinFactors.basis m F)
  have h := le_bilinearRank_of_slice f hf φ hφ (q := m) (s := m) (by omega) hslice
  have e : bilinearRank f = bilinearRank (jordanSpinFactorProduct m F) := rfl
  omega

theorem spin_mul (x y : JordanSpinFactors m F) (o : Fin (m + 1)) :
    (x * y) o = if (o : ℕ) = 0 then ∑ a, x a * y a else x 0 * y o + x o * y 0 := by
  rw [StructAlg.mul_apply]
  by_cases ho : (o : ℕ) = 0
  · simp only [ho, ite_true]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single a]
    · simp [Tensor.spinFactor, ho]
    · intro b _ hb
      simp [Tensor.spinFactor, ho, Ne.symm hb]
    · simp
  · simp only [ho, ite_false]
    have hsplit : ∀ a b : Fin (m + 1), Tensor.spinFactor F m a b o * x a * y b =
        (if a = 0 ∧ b = o then x a * y b else 0) + (if b = 0 ∧ a = o then x a * y b else 0) := by
      intro a b
      unfold Tensor.spinFactor
      simp only [Fin.ext_iff, Fin.val_zero]
      split_ifs <;> first | ring1 | (exfalso; omega)
    simp only [hsplit, Finset.sum_add_distrib]
    have L1 : (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), if a = 0 ∧ b = o then x a * y b else 0) =
        x 0 * y o := by
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single o]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => by simp [ha]
      · simp
    have L2 : (∑ a : Fin (m + 1), ∑ b : Fin (m + 1), if b = 0 ∧ a = o then x a * y b else 0) =
        x o * y 0 := by
      rw [Finset.sum_eq_single o]
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro b _ hb; simp [hb]
        · simp
      · intro a _ ha
        exact Finset.sum_eq_zero fun b _ => by simp [ha]
      · simp
    rw [L1, L2]

end Spin

theorem spin_upper (m : ℕ) (hm : 1 ≤ m) :
    bilinearRank (jordanSpinFactorProduct m ℝ) ≤ 2 * m := by
  set r := Real.sqrt m with hr
  have hr2 : r * r = m := Real.mul_self_sqrt (Nat.cast_nonneg m)
  have hr0 : r ≠ 0 := by
    intro h; rw [h, zero_mul] at hr2
    have : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
    exact this hr2.symm
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  let σ : Fin 2 → ℝ := fun s => if s = 0 then 1 else -1
  let A : Fin m × Fin 2 → JordanSpinFactors m ℝ →ₗ[ℝ] ℝ := fun t =>
    { toFun := fun x => x 0 + σ t.2 * r * x t.1.succ
      map_add' := fun x y => by simp only [StructAlg.add_apply]; ring
      map_smul' := fun c x => by simp only [StructAlg.smul_apply, RingHom.id_apply, smul_eq_mul]; ring }
  let C : Fin m × Fin 2 → JordanSpinFactors m ℝ := fun t o =>
    if (o : ℕ) = 0 then 1 / (2 * m) else if o = t.1.succ then σ t.2 / (2 * r) else 0
  have h := bilinearRank_le_of_sum (Finset.univ : Finset (Fin m × Fin 2))
    (f := jordanSpinFactorProduct m ℝ) A A C (by
      intro x y
      funext o
      change (x * y) o = _
      rw [spin_mul]
      have hev : ∀ (z : Fin m × Fin 2 → ℝ),
          (∑ t, z t • C t : JordanSpinFactors m ℝ) o = ∑ t, z t * C t o := by
        intro z
        change (StructAlg.equivFun (∑ t, z t • C t : JordanSpinFactors m ℝ)) o = _
        rw [map_sum]
        simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rfl
      rw [hev, Fintype.sum_prod_type]
      simp only [Fin.sum_univ_two, A, C, σ, LinearMap.coe_mk, AddHom.coe_mk]
      by_cases ho : (o : ℕ) = 0
      · simp only [ho, ite_true]
        have hsum : (∑ a : Fin (m + 1), x a * y a) = x 0 * y 0 + ∑ i : Fin m, x i.succ * y i.succ :=
          Fin.sum_univ_succ (fun a => x a * y a)
        rw [hsum]
        have key : ∀ i : Fin m, (x 0 + (1 : ℝ) * r * x i.succ) * (y 0 + (1 : ℝ) * r * y i.succ) *
            (1 / (2 * m)) + (x 0 + (if (1 : Fin 2) = 0 then (1 : ℝ) else -1) * r * x i.succ) *
            (y 0 + (if (1 : Fin 2) = 0 then (1 : ℝ) else -1) * r * y i.succ) * (1 / (2 * m)) =
            x 0 * y 0 / m + x i.succ * y i.succ := by
          intro i
          simp only [show (1 : Fin 2) ≠ 0 from by decide, ite_false]
          field_simp
          linear_combination (2 * x i.succ * y i.succ) * hr2
        rw [Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib, Finset.sum_const,
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp
      · simp only [ho, ite_false]
        have ho' : o ≠ 0 := fun h => ho (by rw [h]; rfl)
        obtain ⟨j, hj⟩ := (Fin.exists_succ_eq (x := o)).mpr ho'
        subst hj
        rw [Finset.sum_eq_single j]
        · simp only [ite_true, show (1 : Fin 2) ≠ 0 from by decide, ite_false]
          field_simp
          ring
        · intro i _ hij
          have : j.succ ≠ i.succ := fun h => hij (Fin.succ_injective _ h).symm
          simp [this]
        · simp)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
  omega

theorem main (m : ℕ) (h_m : 2 ≤ m) :
    OpenTanuki.bilinearRank (Catalogue.jordanSpinFactorProduct m ℝ) = (2 * m) := by
  exact le_antisymm (spin_upper m (by omega)) (spin_lower m ℝ)

end JordanSpinFactors.R004540