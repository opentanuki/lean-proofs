import Catalogue.JordanSuperalgebrasOfSuperforms
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.UniformSubstitution
import Mathlib.Data.Complex.Basic

/-! For `m = 0` and `n ≥ 1`, multiplication in the Jordan superalgebra `J(V, f) = ℂ e ⊕ V` of the
symplectic form `f` on `V = ℂ^(2n)` has tensor rank at least `4n + 1`. For `y = β e + w` with
`β ≠ 0`, the map `x ↦ x y` is injective: `x y = 0` forces `v = -(α/β) w` for `x = α e + v`, and then
`αβ + f(v, w) = αβ = 0` since `f(w, w) = 0`. Substitution along the coordinate `β`, which keeps
such a slice, gives `dim J + (dim J - 1)`. -/

namespace JordanSuperalgebrasOfSuperforms.R004461
open OpenTanuki Catalogue Module

/-- The superform for `m = 0` is alternating. -/
theorem form_swap (n : ℕ) (hn : 1 ≤ n) (a b : ℕ) :
    JordanSuperalgebrasOfSuperforms.form 0 n ℂ b a =
      -JordanSuperalgebrasOfSuperforms.form 0 n ℂ a b := by
  unfold JordanSuperalgebrasOfSuperforms.form
  split_ifs <;> first | (exfalso; omega) | simp

theorem form_alt (n : ℕ) (hn : 1 ≤ n) (y : Fin (1 + 0 + 2 * n) → ℂ) :
    ∑ i : Fin (1 + 0 + 2 * n), ∑ j : Fin (1 + 0 + 2 * n),
      JordanSuperalgebrasOfSuperforms.form 0 n ℂ i j * y i * y j = 0 := by
  have h : ∑ i : Fin (1 + 0 + 2 * n), ∑ j : Fin (1 + 0 + 2 * n),
      JordanSuperalgebrasOfSuperforms.form 0 n ℂ i j * y i * y j =
      -∑ i : Fin (1 + 0 + 2 * n), ∑ j : Fin (1 + 0 + 2 * n),
      JordanSuperalgebrasOfSuperforms.form 0 n ℂ i j * y i * y j := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [form_swap n hn]
    ring
  linear_combination h / 2

theorem main (n : ℕ) (h_n : 1 ≤ n) :
    (4 * n + 1) ≤ OpenTanuki.bilinearRank (Catalogue.superformJordanSuperalgebraMultiplication 0 n ℂ) := by
  let z : Fin (1 + 0 + 2 * n) := ⟨0, by omega⟩
  let f := Catalogue.superformJordanSuperalgebraMultiplication 0 n ℂ
  let φ : JordanSuperalgebrasOfSuperforms 0 n ℂ →ₗ[ℂ] ℂ := (StructAlg.basis).coord z
  have hT : ∀ i j k : Fin (1 + 0 + 2 * n), JordanSuperalgebrasOfSuperforms.tensor 0 n ℂ i j k =
      if i = z then (if k = j then 1 else 0) else if j = z then (if k = i then 1 else 0)
      else if k = z then JordanSuperalgebrasOfSuperforms.form 0 n ℂ i j else 0 := by
    intro i j k
    simp only [JordanSuperalgebrasOfSuperforms.tensor, z, Fin.ext_iff]
  -- coordinates of `x * y` away from `e`
  have hk : ∀ (x y : JordanSuperalgebrasOfSuperforms 0 n ℂ) (k : Fin (1 + 0 + 2 * n)), k ≠ z →
      (x * y) k = x z * y k + x k * y z := by
    intro x y k hkz
    rw [StructAlg.mul_apply]
    simp only [hT]
    rw [Fintype.sum_eq_add_sum_compl z]
    rw [Finset.sum_eq_single (s := Finset.univ) k (fun j _ hj => by simp [Ne.symm hj])
      (by simp)]
    rw [Finset.sum_eq_single (s := ({z}ᶜ : Finset (Fin (1 + 0 + 2 * n)))) k]
    · simp [hkz]
    · intro i hi hik
      have hiz : i ≠ z := by simpa using hi
      rw [Fintype.sum_eq_add_sum_compl z]
      simp [hiz, Ne.symm hik, hkz]
    · intro h
      exact absurd (by simpa using hkz) h
  have hform0 : ∀ i j : Fin (1 + 0 + 2 * n), (i = z ∨ j = z) → JordanSuperalgebrasOfSuperforms.form 0 n ℂ i j = 0 := by
    rintro i j (h | h) <;> subst h <;> simp [JordanSuperalgebrasOfSuperforms.form, z]
  -- the coordinate at `e`
  have h0 : ∀ (x y : JordanSuperalgebrasOfSuperforms 0 n ℂ), (x * y) z =
      x z * y z + ∑ i : Fin (1 + 0 + 2 * n), ∑ j : Fin (1 + 0 + 2 * n), JordanSuperalgebrasOfSuperforms.form 0 n ℂ i j * x i * y j := by
    intro x y
    rw [StructAlg.mul_apply]
    have e1 : ∀ i j : Fin (1 + 0 + 2 * n), JordanSuperalgebrasOfSuperforms.tensor 0 n ℂ i j z =
        (if i = z then (if j = z then 1 else 0) else 0) + JordanSuperalgebrasOfSuperforms.form 0 n ℂ i j := by
      intro i j
      rw [hT]
      by_cases hi : i = z
      · rw [hform0 i j (Or.inl hi)]
        by_cases hj : j = z
        · simp [hi, hj]
        · have hj' : z ≠ j := Ne.symm hj
          simp [hi, hj, hj']
      · by_cases hj : j = z
        · rw [hform0 i j (Or.inr hj)]
          have hi' : z ≠ i := Ne.symm hi
          simp [hi, hj, hi']
        · simp [hi, hj]
    simp only [e1, add_mul, Finset.sum_add_distrib]
    congr 1
    rw [Fintype.sum_eq_single z (fun i hi => by simp [hi])]
    rw [Fintype.sum_eq_single z (fun j hj => by simp [hj])]
    simp
  have hunit : ∀ (y : JordanSuperalgebrasOfSuperforms 0 n ℂ), StructAlg.basis z * y = y := by
    intro y
    funext k
    rw [StructAlg.mul_apply, Fintype.sum_eq_single z]
    · rw [Fintype.sum_eq_single k]
      · simp [StructAlg.basis_apply, hT]
      · intro j hj
        simp [StructAlg.basis_apply, hT, Ne.symm hj]
    · intro i hi
      simp [StructAlg.basis_apply, Ne.symm hi]
  have hf : ∀ y, f.flip y = 0 → y = 0 := by
    intro y hy
    have := LinearMap.congr_fun hy (StructAlg.basis z)
    simp only [LinearMap.flip_apply, LinearMap.zero_apply, f,
      Catalogue.superformJordanSuperalgebraMultiplication, LinearMap.mul_apply'] at this
    rwa [hunit] at this
  have hφ : φ ≠ 0 := by
    intro h
    have := LinearMap.congr_fun h (StructAlg.basis z)
    simp [φ] at this
  have hfin : finrank ℂ (JordanSuperalgebrasOfSuperforms 0 n ℂ) = 1 + 0 + 2 * n := by
    rw [Module.finrank_eq_card_basis StructAlg.basis, Fintype.card_fin]
  have hinj : ∀ y, φ y ≠ 0 → Function.Injective (f.flip y) := by
    intro y hy
    have hyz : y z ≠ 0 := by simpa [φ] using hy
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hx' : x * y = 0 := by
      simpa [f, Catalogue.superformJordanSuperalgebraMultiplication] using hx
    have hxk : ∀ k, k ≠ z → x k = (-(x z) / y z) * y k := by
      intro k hkz
      have := congrFun hx' k
      rw [hk x y k hkz, StructAlg.zero_apply] at this
      field_simp
      linear_combination this
    have hs : ∑ i : Fin (1 + 0 + 2 * n), ∑ j : Fin (1 + 0 + 2 * n), JordanSuperalgebrasOfSuperforms.form 0 n ℂ i j * x i * y j =
        (-(x z) / y z) * ∑ i : Fin (1 + 0 + 2 * n), ∑ j : Fin (1 + 0 + 2 * n),
          JordanSuperalgebrasOfSuperforms.form 0 n ℂ i j * y i * y j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : i = z
      · rw [hform0 i j (Or.inl hi)]
        ring
      · rw [hxk i hi]
        ring
    have hz := congrFun hx' z
    rw [h0, hs, form_alt n h_n y, StructAlg.zero_apply] at hz
    have hxz : x z = 0 := by
      have : x z * y z = 0 := by simpa using hz
      exact (mul_eq_zero.mp this).resolve_right hyz
    funext k
    by_cases hkz : k = z
    · rw [hkz]
      exact hxz
    · rw [hxk k hkz, hxz]
      simp
  have hmain := le_bilinearRank_of_injective_slice_right f hf φ hφ (q := 2 * n) (by omega) hinj
  rw [hfin] at hmain
  calc 4 * n + 1 ≤ 1 + 0 + 2 * n + 2 * n := by omega
    _ ≤ bilinearRank f := hmain

end JordanSuperalgebrasOfSuperforms.R004461