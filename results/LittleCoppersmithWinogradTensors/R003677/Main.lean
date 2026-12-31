import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Complex.Basic
import Catalogue.Maps.LittleCoppersmithWinogradTensors
import Catalogue.RankHelpers.ExplicitMaps
import OpenTanuki.Bilinear.UniformSubstitution
import OpenTanuki.Bilinear.Substitution
import OpenTanuki.Tensor.Power
import OpenTanuki.Tensor.Transform
import OpenTanuki.Tensor.KroneckerTransform
import Mathlib.RingTheory.RootsOfUnity.Complex

/-! Over the complex numbers, the little Coppersmith–Winograd product
`(a, u)(b, v) = (u · v, av + bu)` on `ℂ ⊕ ℂ^q`, `q ≥ 2`, has tensor rank `2q`. It is concise in the
first argument, and when `a ≠ 0` the products `(a, u)(0, e_j) = (u_j, a e_j)` are linearly
independent; so a slice of rank `q` survives the substitution of `q` first factors, and the rank
is at least `2q`. For the upper bound choose nonzero `β_1, …, β_q` with `∑ β_j² = 0`, namely
`β_1 = i √(q - 1)` and `β_j = 1` otherwise. The `2q` products `(β_j a ± u_j)(β_j b ± v_j)` give
`u · v` as half their sum and `av_j + bu_j` as the difference for `j` divided by `2β_j`. -/

namespace LittleCoppersmithWinogradTensors.R003677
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

section CW

variable (q : ℕ)

/-- The little Coppersmith-Winograd product: `Σ_{i ≥ 1} x_i y_i` at `0` and `x_0 y_o + x_o y_0` at
`o ≥ 1`. -/
theorem cw_eval (x y : Fin (q + 1) → ℂ) (o : Fin (q + 1)) :
    (Tensor.coppersmithWinograd (R := ℂ) q).eval x y o =
      if (o : ℕ) = 0 then ∑ i : Fin q, x i.succ * y i.succ else x 0 * y o + x o * y 0 := by
  simp only [Tensor.eval]
  by_cases ho : (o : ℕ) = 0
  · simp only [ho, ite_true]
    have ho' : o = 0 := Fin.ext ho
    have hterm : ∀ i j : Fin (q + 1), Tensor.coppersmithWinograd (R := ℂ) q i j o * x i * y j =
        if i = j ∧ i ≠ 0 then x i * y j else 0 := by
      intro i j
      rw [Tensor.coppersmithWinograd_apply]
      subst ho'
      split_ifs <;> first | ring1 | (exfalso; tauto)
    simp only [hterm]
    rw [Fin.sum_univ_succ]
    have h0 : (∑ j : Fin (q + 1), if (0 : Fin (q + 1)) = j ∧ (0 : Fin (q + 1)) ≠ 0 then
        x 0 * y j else 0) = 0 := Finset.sum_eq_zero fun j _ => by simp
    rw [h0, zero_add]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i.succ]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  · simp only [ho, ite_false]
    have hterm : ∀ i j : Fin (q + 1), Tensor.coppersmithWinograd (R := ℂ) q i j o * x i * y j =
        (if i = 0 ∧ j = o then x i * y j else 0) + (if j = 0 ∧ i = o then x i * y j else 0) := by
      intro i j
      rw [Tensor.coppersmithWinograd_apply]
      simp only [Fin.ext_iff, Fin.val_zero, ne_eq]
      split_ifs <;> first | ring1 | (exfalso; omega)
    simp only [hterm, Finset.sum_add_distrib]
    have L1 : (∑ i : Fin (q + 1), ∑ j : Fin (q + 1), if i = 0 ∧ j = o then x i * y j else 0) =
        x 0 * y o := by
      rw [Finset.sum_eq_single 0]
      · rw [Finset.sum_eq_single o]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      · intro i _ hi
        exact Finset.sum_eq_zero fun j _ => by simp [hi]
      · simp
    have L2 : (∑ i : Fin (q + 1), ∑ j : Fin (q + 1), if j = 0 ∧ i = o then x i * y j else 0) =
        x o * y 0 := by
      rw [Finset.sum_eq_single o]
      · rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; simp [hj]
        · simp
      · intro i _ hi
        exact Finset.sum_eq_zero fun j _ => by simp [hi]
      · simp
    rw [L1, L2]

theorem cw_lower (hq : 1 ≤ q) :
    2 * q ≤ bilinearRank (tensorBilin (Tensor.coppersmithWinograd (R := ℂ) q)) := by
  let f := tensorBilin (Tensor.coppersmithWinograd (R := ℂ) q)
  have hfe : ∀ x y o, f x y o = (Tensor.coppersmithWinograd (R := ℂ) q).eval x y o :=
    fun _ _ _ => rfl
  have hf : ∀ x, f x = 0 → x = 0 := by
    intro x hx
    funext o
    by_cases ho : (o : ℕ) = 0
    · have h := congrFun (LinearMap.congr_fun hx (Pi.single ⟨1, by omega⟩ 1)) ⟨1, by omega⟩
      rw [hfe, cw_eval] at h
      have ho' : o = 0 := Fin.ext ho
      rw [ho']
      simpa using h
    · have h := congrFun (LinearMap.congr_fun hx (Pi.single 0 1)) o
      rw [hfe, cw_eval] at h
      have ho' : o ≠ 0 := fun h' => ho (by rw [h']; rfl)
      simpa [ho, ho'] using h
  let φ : (Fin (q + 1) → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 0
  have hφ : φ ≠ 0 := by
    intro h
    have := LinearMap.congr_fun h (Pi.single 0 1)
    simp [φ] at this
  have hslice : ∀ x, φ x ≠ 0 → q ≤ finrank ℂ (LinearMap.range (f x)) := by
    intro x hx
    have hx0 : x 0 ≠ 0 := hx
    let w : Fin q → Fin (q + 1) → ℂ := fun t => f x (Pi.single t.succ 1)
    have hli : LinearIndependent ℂ w := by
      refine linearIndependent_of_highest _ (fun t => t.succ) (Fin.strictMono_succ) ?_ ?_
      · intro t c htc
        simp only [w, hfe, cw_eval]
        have hc : (c : ℕ) ≠ 0 := by
          have : (t.succ : ℕ) < c := htc
          omega
        have hct : c ≠ t.succ := ne_of_gt htc
        simp [hc, hct, Fin.succ_ne_zero]
      · intro t
        simp only [w, hfe, cw_eval]
        simp [Fin.succ_ne_zero, hx0]
    have hspan : Submodule.span ℂ (Set.range w) ≤ LinearMap.range (f x) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact LinearMap.mem_range_self _ _
    have := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli, Fintype.card_fin] at this
    exact this
  have h := le_bilinearRank_of_slice f hf φ hφ (q := q) (s := q)
    (by rw [Module.finrank_fin_fun]; omega) hslice
  have e : bilinearRank f = bilinearRank (tensorBilin (Tensor.coppersmithWinograd (R := ℂ) q)) := rfl
  omega

end CW

theorem cw_upper' (p : ℕ) (hp : 1 ≤ p) :
    bilinearRank (tensorBilin (Tensor.coppersmithWinograd (R := ℂ) (p + 1))) ≤ 2 * (p + 1) := by
  set r : ℂ := ((Real.sqrt p : ℝ) : ℂ) with hr
  have hr2 : r * r = p := by
    rw [hr, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg p)]; simp
  have hr0 : r ≠ 0 := by
    intro h; rw [h, zero_mul] at hr2
    have : (p : ℂ) ≠ 0 := by exact_mod_cast (by omega : p ≠ 0)
    exact this hr2.symm
  let β : Fin (p + 1) → ℂ := fun j => if j = 0 then Complex.I * r else 1
  have hb0 : β 0 = Complex.I * r := by simp [β]
  have hbs : ∀ i : Fin p, β i.succ = 1 := fun i => by simp [β]
  have hβ0 : ∀ j, β j ≠ 0 := by
    intro j
    by_cases hj : j = 0
    · rw [hj, hb0]; exact mul_ne_zero Complex.I_ne_zero hr0
    · simp [β, hj]
  have hβsum : ∑ j, β j * β j = 0 := by
    rw [Fin.sum_univ_succ, hb0]
    simp only [hbs, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    calc Complex.I * r * (Complex.I * r) + (p : ℂ) = Complex.I * Complex.I * (r * r) + p := by ring
      _ = 0 := by rw [Complex.I_mul_I, hr2]; ring
  let σ : Fin 2 → ℂ := fun s => if s = 0 then 1 else -1
  let A : Fin (p + 1) × Fin 2 → (Fin (p + 2) → ℂ) →ₗ[ℂ] ℂ := fun t =>
    { toFun := fun x => β t.1 * x 0 + σ t.2 * x t.1.succ
      map_add' := fun x y => by simp only [Pi.add_apply]; ring
      map_smul' := fun c x => by simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul]; ring }
  let C : Fin (p + 1) × Fin 2 → Fin (p + 2) → ℂ := fun t o =>
    if (o : ℕ) = 0 then 1 / 2 else if o = t.1.succ then σ t.2 / (2 * β t.1) else 0
  have h := bilinearRank_le_of_sum (Finset.univ : Finset (Fin (p + 1) × Fin 2))
    (f := tensorBilin (Tensor.coppersmithWinograd (R := ℂ) (p + 1))) A A C (by
      intro x y
      funext o
      rw [tensorBilin_apply, cw_eval, Finset.sum_apply, Fintype.sum_prod_type]
      simp only [Pi.smul_apply, smul_eq_mul, Fin.sum_univ_two, A, C, σ, LinearMap.coe_mk,
        AddHom.coe_mk]
      by_cases ho : (o : ℕ) = 0
      · simp only [ho, ite_true]
        have key : ∀ j : Fin (p + 1), (β j * x 0 + 1 * x j.succ) * (β j * y 0 + 1 * y j.succ) *
            (1 / 2) + (β j * x 0 + (if (1 : Fin 2) = 0 then (1 : ℂ) else -1) * x j.succ) *
            (β j * y 0 + (if (1 : Fin 2) = 0 then (1 : ℂ) else -1) * y j.succ) * (1 / 2) =
            β j * β j * (x 0 * y 0) + x j.succ * y j.succ := by
          intro j
          simp only [show (1 : Fin 2) ≠ 0 from by decide, ite_false]
          ring
        rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, ← Finset.sum_mul, hβsum,
          zero_mul, zero_add]
      · simp only [ho, ite_false]
        have ho' : o ≠ 0 := fun h => ho (by rw [h]; rfl)
        obtain ⟨j, hj⟩ := (Fin.exists_succ_eq (x := o)).mpr ho'
        subst hj
        rw [Finset.sum_eq_single j]
        · simp only [ite_true, show (1 : Fin 2) ≠ 0 from by decide, ite_false]
          field_simp [hβ0 j]
          ring
        · intro i _ hij
          have : j.succ ≠ i.succ := fun h => hij (Fin.succ_injective _ h).symm
          simp [this]
        · simp)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h
  omega

/-- The first Kronecker power of a tensor is the tensor itself, up to relabeling coordinates. -/
theorem cw_kronPow_one (q : ℕ) :
    bilinearRank (littleCoppersmithWinogradTensors q 1 ℂ) =
      bilinearRank (tensorBilin (Tensor.coppersmithWinograd (R := ℂ) q)) := by
  let e : Fin ((q + 1) ^ 1) ≃ Fin (q + 1) :=
    (Tensor.powerIndex (q + 1) 1).trans (Equiv.funUnique (Fin 1) (Fin (q + 1)))
  have he : ((Tensor.coppersmithWinograd (R := ℂ) q).kronPow 1).reindex e.symm e.symm e.symm =
      Tensor.coppersmithWinograd q := by
    funext i j o
    simp only [Tensor.reindex, e, Equiv.symm_trans_apply]
    rw [Tensor.kronPow_apply_powerIndex_symm]
    simp
  rw [littleCoppersmithWinogradTensors, Phase1.bilinearRank_tensorBilin, Phase1.bilinearRank_tensorBilin,
    ← tensorRank_reindex_eq _ e.symm e.symm e.symm, he]

theorem main (q : ℕ) (h_q : 2 ≤ q) :
    OpenTanuki.bilinearRank (Catalogue.littleCoppersmithWinogradTensors q 1 ℂ) = (2 * q) := by
  rw [cw_kronPow_one]
  obtain ⟨p, rfl⟩ : ∃ p, q = p + 1 := ⟨q - 1, by omega⟩
  exact le_antisymm (cw_upper' p (by omega)) (cw_lower (p + 1) (by omega))

end LittleCoppersmithWinogradTensors.R003677