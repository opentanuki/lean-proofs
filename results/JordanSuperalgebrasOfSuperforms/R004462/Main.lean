import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Complex.Basic
import Catalogue.JordanSuperalgebrasOfSuperforms
import OpenTanuki.Bilinear.UniformSubstitution
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the Jordan superalgebra `J(V, f) = ℂ e ⊕ V` of a
superform on `V = ℂ^m ⊕ ℂ^(2n)` has tensor rank at least `2m + 4n`. The identity `e` makes the
product concise, and for `x = αe + v` with `α ≠ 0` the products `x w = α w + f(v, w) e`, `w ∈ V`,
have components `α w` in `V`; so the slice `y ↦ xy` has rank at least `m + 2n`, it survives the
substitution of `m + 2n` first factors that keep the coefficient of `e`, and the rank is at least
`2(m + 2n)`. -/

namespace JordanSuperalgebrasOfSuperforms.R004462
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

/-- The slice bound for an algebra with a right identity `e_0` whose products `x e_b`, `b ≠ 0`,
have component `x_0 e_b` outside `e_0`: when `x_0 ≠ 0` the slice `y ↦ xy` has rank at least
`D = dim - 1`, and substituting `D` first factors gives rank at least `2D`. -/
theorem unit_slice_lower {F : Type*} [Field F] {d D : ℕ} (hd : d = D + 1) (T : Tensor d d d F)
    (h0 : ∀ a c : Fin d, T a ⟨0, by omega⟩ c = if c = a then 1 else 0)
    (h1 : ∀ a b c : Fin d, (b : ℕ) ≠ 0 → (c : ℕ) ≠ 0 →
      T a b c = if (a : ℕ) = 0 ∧ c = b then 1 else 0) :
    2 * D ≤ bilinearRank (LinearMap.mul F (StructAlg F T)) := by
  subst hd
  let B : Basis (Fin (D + 1)) F (StructAlg F T) := StructAlg.basis
  have hB : ∀ i k, B i k = if k = i then 1 else 0 := fun i k => by
    simp only [B, StructAlg.basis_apply]
    by_cases h : k = i
    · simp [h]
    · simp [h, Ne.symm h]
  have hmb : ∀ (v : StructAlg F T) (b c : Fin (D + 1)),
      (v * B b) c = ∑ a, T a b c * v a := by
    intro v b c
    rw [StructAlg.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single b]
    · simp [hB]
    · intro b' _ hb'
      simp [hB, hb']
    · simp
  have hunit : ∀ (v : StructAlg F T) (c : Fin (D + 1)), (v * B 0) c = v c := by
    intro v c
    rw [hmb, Finset.sum_eq_single c]
    · have := h0 c c
      simp only [Fin.zero_eta, ite_true] at this
      change T c ⟨0, _⟩ c * v c = v c
      rw [h0 c c]
      simp
    · intro a _ hac
      change T a ⟨0, _⟩ c * v a = 0
      rw [h0 a c]
      simp [Ne.symm hac]
    · simp
  have hpos : ∀ (v : StructAlg F T) (b c : Fin (D + 1)), (b : ℕ) ≠ 0 → (c : ℕ) ≠ 0 →
      (v * B b) c = if c = b then v 0 else 0 := by
    intro v b c hb hc
    rw [hmb, Finset.sum_eq_single 0]
    · rw [h1 0 b c hb hc]
      by_cases hcb : c = b <;> simp [hcb]
    · intro a _ ha
      have : (a : ℕ) ≠ 0 := fun h => ha (Fin.ext h)
      rw [h1 a b c hb hc]
      simp [this]
    · simp
  let f := LinearMap.mul F (StructAlg F T)
  have hf : ∀ x, f x = 0 → x = 0 := by
    intro x hx
    funext c
    have := congrFun (LinearMap.congr_fun hx (B 0)) c
    change (x * B 0) c = 0 at this
    rw [hunit] at this
    exact this
  let φ : StructAlg F T →ₗ[F] F :=
    (LinearMap.proj (0 : Fin (D + 1))).comp (StructAlg.equivFun (R := F)).toLinearMap
  have hφ : φ ≠ 0 := by
    intro h
    have := LinearMap.congr_fun h (B 0)
    simp [φ, hB] at this
  have hslice : ∀ x, φ x ≠ 0 → D ≤ finrank F (LinearMap.range (f x)) := by
    intro x hx
    have hx0 : x 0 ≠ 0 := hx
    let w : Fin D → StructAlg F T := fun t => f x (B t.succ)
    have hli : LinearIndependent F w := by
      refine LinearIndependent.of_comp (StructAlg.equivFun (R := F)).toLinearMap ?_
      refine linearIndependent_of_highest _ (fun t => t.succ) (Fin.strictMono_succ) ?_ ?_
      · intro t c htc
        simp only [Function.comp_apply, LinearEquiv.coe_coe, StructAlg.equivFun_apply, w]
        change (x * B t.succ) c = 0
        have hc : (c : ℕ) ≠ 0 := by
          have : (t.succ : ℕ) < c := htc
          omega
        rw [hpos x _ _ (fun h => Fin.succ_ne_zero t (Fin.ext h)) hc]
        simp [ne_of_gt htc]
      · intro t
        simp only [Function.comp_apply, LinearEquiv.coe_coe, StructAlg.equivFun_apply, w]
        change (x * B t.succ) t.succ ≠ 0
        rw [hpos x _ _ (fun h => Fin.succ_ne_zero t (Fin.ext h))
          (fun h => Fin.succ_ne_zero t (Fin.ext h))]
        simpa using hx0
    have hspan : Submodule.span F (Set.range w) ≤ LinearMap.range (f x) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact LinearMap.mem_range_self _ _
    have := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli, Fintype.card_fin] at this
    exact this
  have hdim : finrank F (StructAlg F T) = D + 1 := finrank_eq_of_basis B
  have h := le_bilinearRank_of_slice f hf φ hφ (q := D) (s := D) (by omega) hslice
  have e : bilinearRank f = bilinearRank (LinearMap.mul F (StructAlg F T)) := rfl
  omega

theorem main (m n : ℕ) (h_n : 1 ≤ n) (h_m : 1 ≤ m) :
    (2 * m + 4 * n) ≤ OpenTanuki.bilinearRank (Catalogue.superformJordanSuperalgebraMultiplication m n ℂ) := by
  have _ := h_n
  have _ := h_m
  have h := unit_slice_lower (D := m + 2 * n) (by omega) (JordanSuperalgebrasOfSuperforms.tensor m n ℂ)
    (fun a c => by
      unfold JordanSuperalgebrasOfSuperforms.tensor
      by_cases ha : (a : ℕ) = 0
      · have : (⟨0, by omega⟩ : Fin (1 + m + 2 * n)) = a := Fin.ext ha.symm
        rw [this]
        simp [ha]
      · simp [ha])
    (fun a b c hb hc => by
      unfold JordanSuperalgebrasOfSuperforms.tensor
      by_cases ha : (a : ℕ) = 0 <;> simp [ha, hb, hc])
  have e : bilinearRank (superformJordanSuperalgebraMultiplication m n ℂ) =
      bilinearRank (LinearMap.mul ℂ (StructAlg ℂ (JordanSuperalgebrasOfSuperforms.tensor m n ℂ))) := rfl
  omega

end JordanSuperalgebrasOfSuperforms.R004462