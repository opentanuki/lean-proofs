import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Data.Complex.Basic
import Catalogue.ZinbielAlgebraZ42
import OpenTanuki.Bilinear.UniformSubstitution
import OpenTanuki.Bilinear.NaiveBounds
import Catalogue.RankHelpers.NonassociativeBounds
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the Zinbiel algebra `Z⁴₂` has tensor rank `4`. The
product is `x_1 y_1 e_3 + (x_1 y_3 + x_2 y_2 + 2 x_3 y_1) e_4`, a sum of four products. Restrict the
first argument to `e_1, e_2, e_3`, where it is concise; when the coefficient of `e_1` in `x` is
nonzero, `x e_1` and `x e_3` have lowest terms `x_1 e_3` and `x_1 e_4`, so this slice has rank `2`, and
substituting two first factors of a decomposition while keeping the coefficient of `e_1` leaves it. -/

namespace ZinbielAlgebraZ42.R004692
open OpenTanuki Catalogue Module

/-- A family of coordinate vectors that vanish below increasing positions, where they are nonzero,
is linearly independent. -/
theorem linearIndependent_of_lowest {F : Type*} [Field F] {s n : ℕ} (w : Fin s → Fin n → F)
    (lo : Fin s → Fin n) (hlo : StrictMono lo) (hz : ∀ t c, c < lo t → w t c = 0)
    (hnz : ∀ t, w t (lo t) ≠ 0) : LinearIndependent F w := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro l hl
  by_contra hne
  obtain ⟨t1, ht1⟩ := not_forall.mp hne
  let S := Finset.univ.filter fun t => l t ≠ 0
  have hS : S.Nonempty := ⟨t1, by simp [S, ht1]⟩
  have ht0 : l (S.min' hS) ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hmin : ∀ t, l t ≠ 0 → S.min' hS ≤ t := fun t ht => S.min'_le t (by simp [S, ht])
  have hc := congrFun hl (lo (S.min' hS))
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hc
  rw [Finset.sum_eq_single (S.min' hS)] at hc
  · exact (mul_ne_zero ht0 (hnz _)) hc
  · intro t _ htt
    by_cases hlt : l t = 0
    · simp [hlt]
    · have : S.min' hS < t := lt_of_le_of_ne (hmin t hlt) (Ne.symm htt)
      rw [hz t _ (hlo this), mul_zero]
  · simp

theorem tensor_cast (a b c : Fin 4) :
    ZinbielAlgebraZ42.tensor ℂ a b c = ((ZinbielAlgebraZ42.tensor ℤ a b c : ℤ) : ℂ) := by
  unfold ZinbielAlgebraZ42.tensor
  split_ifs <;> simp

theorem z_mul_basis (v : ZinbielAlgebraZ42 ℂ) (b c : Fin 4) :
    (v * ZinbielAlgebraZ42.basis ℂ b) c = ∑ a, ZinbielAlgebraZ42.tensor ℂ a b c * v a := by
  rw [StructAlg.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · simp [ZinbielAlgebraZ42.basis, StructAlg.basis_apply]
  · intro b' _ hb'
    simp [ZinbielAlgebraZ42.basis, StructAlg.basis_apply, Ne.symm hb']
  · simp

theorem z_at (v : ZinbielAlgebraZ42 ℂ) (hv : v 3 = 0) (b c a₀ : Fin 4) (u : ℤ)
    (h : ∀ a : Fin 4, a ≠ 3 → ZinbielAlgebraZ42.tensor ℤ a b c = if a = a₀ then u else 0)
    (ha₀ : a₀ ≠ 3) :
    (v * ZinbielAlgebraZ42.basis ℂ b) c = (u : ℂ) * v a₀ := by
  rw [z_mul_basis, Finset.sum_eq_single a₀]
  · rw [tensor_cast, h a₀ ha₀]
    simp
  · intro a _ ha
    by_cases h3 : a = 3
    · rw [h3, hv, mul_zero]
    · rw [tensor_cast, h a h3]; simp [ha]
  · simp

theorem z_zero (v : ZinbielAlgebraZ42 ℂ) (hv : v 3 = 0) (b c : Fin 4)
    (h : ∀ a : Fin 4, a ≠ 3 → ZinbielAlgebraZ42.tensor ℤ a b c = 0) :
    (v * ZinbielAlgebraZ42.basis ℂ b) c = 0 := by
  rw [z_mul_basis]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases h3 : a = 3
  · rw [h3, hv, mul_zero]
  · rw [tensor_cast, h a h3]; simp

def cb : Fin 3 → Fin 4 := ![0, 1, 0]
def cc : Fin 3 → Fin 4 := ![2, 3, 3]
def cu : Fin 3 → ℤ := ![1, 1, 2]

theorem concise_facts : ∀ a : Fin 3, ∀ a' : Fin 4, a' ≠ 3 →
    ZinbielAlgebraZ42.tensor ℤ a' (cb a) (cc a) = if a' = Fin.castSucc a then cu a else 0 := by
  decide

def sb : Fin 2 → Fin 4 := ![0, 2]
def lo : Fin 2 → Fin 4 := ![2, 3]

theorem slice_zero : ∀ t : Fin 2, ∀ c : Fin 4, c < lo t → ∀ a : Fin 4, a ≠ 3 →
    ZinbielAlgebraZ42.tensor ℤ a (sb t) c = 0 := by
  decide

theorem slice_at : ∀ t : Fin 2, ∀ a : Fin 4, a ≠ 3 →
    ZinbielAlgebraZ42.tensor ℤ a (sb t) (lo t) = if a = 0 then 1 else 0 := by
  decide

theorem z_lower : 4 ≤ bilinearRank (zinbielZ42Multiplication ℂ) := by
  let ι : (Fin 3 → ℂ) →ₗ[ℂ] ZinbielAlgebraZ42 ℂ :=
    { toFun := fun x c => if h : (c : ℕ) < 3 then x ⟨c, h⟩ else 0
      map_add' := fun x y => by
        funext c
        change (if h : (c : ℕ) < 3 then (x + y) ⟨c, h⟩ else 0) =
          (if h : (c : ℕ) < 3 then x ⟨c, h⟩ else 0) + (if h : (c : ℕ) < 3 then y ⟨c, h⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun r x => by
        funext c
        change (if h : (c : ℕ) < 3 then (r • x) ⟨c, h⟩ else 0) =
          r * (if h : (c : ℕ) < 3 then x ⟨c, h⟩ else 0)
        split_ifs <;> simp }
  have hι : ∀ x (a : Fin 3), ι x (Fin.castSucc a) = x a := fun x a => by
    change (if h : ((Fin.castSucc a : Fin 4) : ℕ) < 3 then x ⟨_, h⟩ else 0) = _
    simp
  have hv : ∀ x, ι x 3 = 0 := fun x => by
    change (if h : ((3 : Fin 4) : ℕ) < 3 then x ⟨_, h⟩ else 0) = 0
    simp
  let g := (zinbielZ42Multiplication ℂ).comp ι
  have hgx : ∀ x b, g x (ZinbielAlgebraZ42.basis ℂ b) = ι x * ZinbielAlgebraZ42.basis ℂ b :=
    fun _ _ => rfl
  have hle : bilinearRank g ≤ bilinearRank (zinbielZ42Multiplication ℂ) :=
    bilinearRank_comp_le _ g ι LinearMap.id LinearMap.id fun _ _ => rfl
  have hf : ∀ x, g x = 0 → x = 0 := by
    intro x hx
    funext a
    have h := congrFun (LinearMap.congr_fun hx (ZinbielAlgebraZ42.basis ℂ (cb a))) (cc a)
    rw [hgx, z_at _ (hv x) _ _ (Fin.castSucc a) (cu a) (concise_facts a)
      (by fin_cases a <;> decide)] at h
    rw [hι x a] at h
    have hu : (cu a : ℂ) ≠ 0 := by fin_cases a <;> simp [cu]
    exact (mul_eq_zero.mp h).resolve_left hu
  let φ : (Fin 3 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 0
  have hφ : φ ≠ 0 := by
    intro h
    have := LinearMap.congr_fun h (Pi.single 0 1)
    simp [φ] at this
  have hslice : ∀ x, φ x ≠ 0 → 2 ≤ finrank ℂ (LinearMap.range (g x)) := by
    intro x hx
    let w : Fin 2 → ZinbielAlgebraZ42 ℂ := fun t => g x (ZinbielAlgebraZ42.basis ℂ (sb t))
    have hli : LinearIndependent ℂ w := by
      refine LinearIndependent.of_comp (StructAlg.equivFun (R := ℂ)).toLinearMap ?_
      refine linearIndependent_of_lowest _ lo ?_ ?_ ?_
      · intro t t' htt
        fin_cases t <;> fin_cases t' <;> simp_all [lo, Fin.lt_def]
      · intro t c hc
        simp only [Function.comp_apply, LinearEquiv.coe_coe, StructAlg.equivFun_apply, w, hgx]
        exact z_zero _ (hv x) _ _ (slice_zero t c hc)
      · intro t
        simp only [Function.comp_apply, LinearEquiv.coe_coe, StructAlg.equivFun_apply, w, hgx]
        rw [z_at _ (hv x) _ _ 0 1 (fun a ha => by rw [slice_at t a ha]) (by decide)]
        rw [show (0 : Fin 4) = Fin.castSucc (0 : Fin 3) from rfl, hι x 0]
        simpa [φ] using hx
    have hspan : Submodule.span ℂ (Set.range w) ≤ LinearMap.range (g x) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact LinearMap.mem_range_self _ _
    have := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli, Fintype.card_fin] at this
    exact this
  have h := le_bilinearRank_of_slice g hf φ hφ (q := 2) (s := 2)
    (by rw [Module.finrank_fin_fun]; omega) hslice
  omega

theorem z_upper : bilinearRank (zinbielZ42Multiplication ℂ) ≤ 4 := by
  have h := tensorRank_le_card_support_pairs (ZinbielAlgebraZ42.tensor ℂ)
    ({(0, 0), (0, 2), (1, 1), (2, 0)} : Finset (Fin 4 × Fin 4)) (fun i j hij o => by
      unfold ZinbielAlgebraZ42.tensor
      split_ifs with h1 h2 h3 h4 <;> first | rfl | (exfalso; apply hij; simp_all))
  exact le_of_eq_of_le (Phase1.algebraRank_structAlg _) (h.trans (by decide))

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.zinbielZ42Multiplication ℂ) = 4 := by
  exact le_antisymm z_upper z_lower

end ZinbielAlgebraZ42.R004692