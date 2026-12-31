import Catalogue.RankHelpers.FiniteInstances
import Catalogue.FiliformLieAlgebrasM2
import OpenTanuki.Bilinear.UniformSubstitution
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the bracket of the filiform Lie algebra `𝔪_2(n)` has tensor rank at
least `2n - 4`. Restrict the first argument to the span of `e_1, …, e_{n-1}`, where the bracket is
concise. When the coefficient of `e_1` in `x` is nonzero, the brackets `[x, e_j]`, `2 ≤ j ≤ n - 1`,
have lowest term `x_1 e_{j+1}` and are linearly independent, so this slice has rank at least `n - 2`;
substituting `n - 2` first factors of a decomposition while keeping the coefficient of `e_1` leaves
such a slice. -/

namespace FiliformLieAlgebrasM2.R004395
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


section M2

variable (n : ℕ)

theorem m2_mul_basis (v : FiliformLieAlgebrasM2 n ℂ) (b c : Fin n) :
    (v * FiliformLieAlgebrasM2.basis n ℂ b) c = ∑ a, FiliformLieAlgebrasM2.tensor n ℂ a b c * v a := by
  rw [StructAlg.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · simp [FiliformLieAlgebrasM2.basis, StructAlg.basis_apply]
  · intro b' _ hb'
    simp [FiliformLieAlgebrasM2.basis, StructAlg.basis_apply, Ne.symm hb']
  · simp

/-- Below the position `b + 1` the bracket with `e_{b+1}` vanishes, for `b ≥ 1`. -/
theorem m2_low (v : FiliformLieAlgebrasM2 n ℂ) (b c : Fin n) (hb : 1 ≤ (b : ℕ)) (h : (c : ℕ) ≤ b) :
    (v * FiliformLieAlgebrasM2.basis n ℂ b) c = 0 := by
  rw [m2_mul_basis]
  refine Finset.sum_eq_zero fun a _ => ?_
  simp only [FiliformLieAlgebrasM2.tensor, FiliformLieAlgebrasM2.listed]
  split_ifs <;> first | omega | simp

/-- At the position `b + 1` the bracket of `v` with `e_{b+1}` is the coefficient of `e_1`. -/
theorem m2_at (v : FiliformLieAlgebrasM2 n ℂ) (z b c : Fin n) (hz : (z : ℕ) = 0) (hb : 1 ≤ (b : ℕ))
    (hbn : (b : ℕ) + 2 ≤ n) (h : (c : ℕ) = b + 1) :
    (v * FiliformLieAlgebrasM2.basis n ℂ b) c = v z := by
  rw [m2_mul_basis, Finset.sum_eq_single z]
  · simp only [FiliformLieAlgebrasM2.tensor, FiliformLieAlgebrasM2.listed]
    split_ifs <;> first | omega | simp
  · intro a _ ha
    have ha' : (a : ℕ) ≠ 0 := fun h' => ha (Fin.ext (by omega))
    simp only [FiliformLieAlgebrasM2.tensor, FiliformLieAlgebrasM2.listed]
    split_ifs <;> first | omega | simp
  · simp

/-- The bracket with `e_1` at the position `a + 1` is minus the coefficient of `e_{a+1}`. -/
theorem m2_at_zero (v : FiliformLieAlgebrasM2 n ℂ) (z a c : Fin n) (hz : (z : ℕ) = 0)
    (ha : 1 ≤ (a : ℕ)) (han : (a : ℕ) + 2 ≤ n) (h : (c : ℕ) = a + 1) :
    (v * FiliformLieAlgebrasM2.basis n ℂ z) c = - v a := by
  rw [m2_mul_basis, Finset.sum_eq_single a]
  · simp only [FiliformLieAlgebrasM2.tensor, FiliformLieAlgebrasM2.listed]
    split_ifs <;> first | omega | simp
  · intro a' _ ha'
    have ha'' : (a' : ℕ) ≠ a := fun h' => ha' (Fin.ext h')
    simp only [FiliformLieAlgebrasM2.tensor, FiliformLieAlgebrasM2.listed]
    split_ifs <;> first | omega | simp
  · simp

theorem m2_bound (n : ℕ) (hn : 4 ≤ n) :
    2 * n - 4 ≤ bilinearRank (filiformLieBracketM2 n ℂ) := by
  let ι : (Fin (n - 1) → ℂ) →ₗ[ℂ] FiliformLieAlgebrasM2 n ℂ :=
    { toFun := fun x c => if h : (c : ℕ) < n - 1 then x ⟨c, h⟩ else 0
      map_add' := fun x y => by
        funext c
        change (if h : (c : ℕ) < n - 1 then (x + y) ⟨c, h⟩ else 0) =
          (if h : (c : ℕ) < n - 1 then x ⟨c, h⟩ else 0) + (if h : (c : ℕ) < n - 1 then y ⟨c, h⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun r x => by
        funext c
        change (if h : (c : ℕ) < n - 1 then (r • x) ⟨c, h⟩ else 0) =
          r * (if h : (c : ℕ) < n - 1 then x ⟨c, h⟩ else 0)
        split_ifs <;> simp }
  have hι : ∀ x (a : Fin n) (ha : (a : ℕ) < n - 1), ι x a = x ⟨a, ha⟩ := fun x a ha => by
    change (if h : (a : ℕ) < n - 1 then x ⟨a, h⟩ else 0) = _
    simp [ha]
  let g := (filiformLieBracketM2 n ℂ).comp ι
  have hgx : ∀ x b, g x (FiliformLieAlgebrasM2.basis n ℂ b) =
      ι x * FiliformLieAlgebrasM2.basis n ℂ b := fun _ _ => rfl
  have hle : bilinearRank g ≤ bilinearRank (filiformLieBracketM2 n ℂ) :=
    bilinearRank_comp_le _ g ι LinearMap.id LinearMap.id fun _ _ => rfl
  have hf : ∀ x, g x = 0 → x = 0 := by
    intro x hx
    funext a
    have ha := a.isLt
    by_cases ha0 : (a : ℕ) = 0
    · have h := congrFun (LinearMap.congr_fun hx (FiliformLieAlgebrasM2.basis n ℂ ⟨1, by omega⟩))
        ⟨2, by omega⟩
      rw [hgx, m2_at n _ ⟨0, by omega⟩ _ _ rfl (by simp) (by simp; omega) (by simp)] at h
      rw [hι x ⟨0, by omega⟩ (by simp; omega)] at h
      have e : a = ⟨0, by omega⟩ := Fin.ext ha0
      rw [e]
      exact h
    · have h := congrFun (LinearMap.congr_fun hx (FiliformLieAlgebrasM2.basis n ℂ ⟨0, by omega⟩))
        ⟨a + 1, by omega⟩
      rw [hgx, m2_at_zero n _ ⟨0, by omega⟩ ⟨a, by omega⟩ _ rfl (by simp; omega) (by simp; omega)
        (by simp)] at h
      rw [hι x ⟨a, by omega⟩ (by simp)] at h
      exact neg_eq_zero.mp h
  let φ : (Fin (n - 1) → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj ⟨0, by omega⟩
  have hφ : φ ≠ 0 := by
    intro h
    have := LinearMap.congr_fun h (Pi.single ⟨0, by omega⟩ 1)
    simp [φ] at this
  have hslice : ∀ x, φ x ≠ 0 → n - 2 ≤ finrank ℂ (LinearMap.range (g x)) := by
    intro x hx
    let w : Fin (n - 2) → FiliformLieAlgebrasM2 n ℂ :=
      fun t => g x (FiliformLieAlgebrasM2.basis n ℂ ⟨t + 1, by omega⟩)
    have hli : LinearIndependent ℂ w := by
      refine LinearIndependent.of_comp (StructAlg.equivFun (R := ℂ)).toLinearMap ?_
      refine linearIndependent_of_lowest _ (fun t => ⟨t + 2, by omega⟩) ?_ ?_ ?_
      · intro t t' htt
        simp only [Fin.mk_lt_mk]
        have : (t : ℕ) < t' := htt
        omega
      · intro t c hc
        simp only [Function.comp_apply, LinearEquiv.coe_coe, StructAlg.equivFun_apply, w, hgx]
        refine m2_low n _ _ _ (by simp) ?_
        have hc' : (c : ℕ) < (t : ℕ) + 2 := hc
        show (c : ℕ) ≤ (t : ℕ) + 1
        omega
      · intro t
        simp only [Function.comp_apply, LinearEquiv.coe_coe, StructAlg.equivFun_apply, w, hgx]
        rw [m2_at n _ ⟨0, by omega⟩ _ _ rfl (by simp) (by simp; omega) (by simp)]
        rw [hι x ⟨0, by omega⟩ (by simp; omega)]
        exact hx
    have hspan : Submodule.span ℂ (Set.range w) ≤ LinearMap.range (g x) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact LinearMap.mem_range_self _ _
    have := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli, Fintype.card_fin] at this
    exact this
  have h := le_bilinearRank_of_slice g hf φ hφ (q := n - 2) (s := n - 2)
    (by rw [Module.finrank_fin_fun]; omega) hslice
  omega

end M2

theorem main (n : ℕ) (h_n : 6 ≤ n) :
    (2 * n - 4) ≤ OpenTanuki.bilinearRank (Catalogue.filiformLieBracketM2 n ℂ) := by
  exact m2_bound n (by omega)

end FiliformLieAlgebrasM2.R004395