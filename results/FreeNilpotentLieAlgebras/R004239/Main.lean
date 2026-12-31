import Catalogue.RankHelpers.FiniteInstances
import Catalogue.FreeNilpotentLieAlgebras
import OpenTanuki.Bilinear.UniformSubstitution
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, the bracket of the free nilpotent Lie algebra `𝔣_{2,4}` has tensor rank
at least `8`. In the Hall basis `x, y, [x, y], [x, [x, y]], [y, [x, y]]` followed by three elements of
degree four, restrict the first argument to the first five basis vectors, where the bracket is
concise. When the coefficient of `x` is nonzero, the brackets with `y, [x, y], [x, [x, y]],
[y, [x, y]]` have lowest terms at increasing positions with that coefficient, so this slice has
rank at least `4`; substituting `4` first factors of a decomposition while keeping the coefficient
of `x` leaves such a slice. -/

namespace FreeNilpotentLieAlgebras.R004239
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

/-- The number of Hall elements of `𝔣_{2,4}`. -/
abbrev L : ℕ := (FreeNilpotentLieAlgebras.hallList 2 4).length

theorem hL : L = 8 := by decide

theorem hLn : (FreeNilpotentLieAlgebras.hallList 2 4).length = 8 := by decide

/-- The basis index `k` of `𝔣_{2,4}`. -/
def ix (k : ℕ) (hk : k < 8 := by decide) : Fin L := ⟨k, by have := hL; omega⟩

theorem tensor_cast (a b c : Fin L) :
    FreeNilpotentLieAlgebras.tensor 2 4 ℂ a b c = ((FreeNilpotentLieAlgebras.tensor 2 4 ℤ a b c : ℤ) : ℂ) := by
  simp [FreeNilpotentLieAlgebras.tensor]
  rfl

theorem fn_mul_basis (v : FreeNilpotentLieAlgebras 2 4 ℂ) (b c : Fin L) :
    (v * FreeNilpotentLieAlgebras.basis 2 4 ℂ b) c =
      ∑ a, FreeNilpotentLieAlgebras.tensor 2 4 ℂ a b c * v a := by
  rw [StructAlg.mul_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single b]
  · simp [FreeNilpotentLieAlgebras.basis, StructAlg.basis_apply]
  · intro b' _ hb'
    simp [FreeNilpotentLieAlgebras.basis, StructAlg.basis_apply, Ne.symm hb']
  · simp

/-- If the structure constants into `c` from the first five basis vectors are `u` at `a₀` and zero
otherwise, then for `v` supported on them the coordinate `c` of `v e_b` is `u v_{a₀}`. -/
theorem fn_at (v : FreeNilpotentLieAlgebras 2 4 ℂ) (hv : ∀ a : Fin L, 5 ≤ (a : ℕ) → v a = 0)
    (b c a₀ : Fin L) (u : ℤ)
    (h : ∀ a : Fin L, (a : ℕ) < 5 → FreeNilpotentLieAlgebras.tensor 2 4 ℤ a b c = if a = a₀ then u else 0)
    (ha₀ : (a₀ : ℕ) < 5) :
    (v * FreeNilpotentLieAlgebras.basis 2 4 ℂ b) c = (u : ℂ) * v a₀ := by
  rw [fn_mul_basis, Finset.sum_eq_single a₀]
  · rw [tensor_cast, h a₀ ha₀]
    simp
  · intro a _ ha
    by_cases h5 : (a : ℕ) < 5
    · rw [tensor_cast, h a h5]; simp [ha]
    · rw [hv a (by omega), mul_zero]
  · simp

theorem fn_zero (v : FreeNilpotentLieAlgebras 2 4 ℂ) (hv : ∀ a : Fin L, 5 ≤ (a : ℕ) → v a = 0)
    (b c : Fin L) (h : ∀ a : Fin L, (a : ℕ) < 5 → FreeNilpotentLieAlgebras.tensor 2 4 ℤ a b c = 0) :
    (v * FreeNilpotentLieAlgebras.basis 2 4 ℂ b) c = 0 := by
  rw [fn_mul_basis]
  refine Finset.sum_eq_zero fun a _ => ?_
  by_cases h5 : (a : ℕ) < 5
  · rw [tensor_cast, h a h5]; simp
  · rw [hv a (by omega), mul_zero]

/-- For each of the first five basis vectors `e_a`, a basis vector `e_b` and a coordinate `c` at
which `[x, e_b]` reads the coefficient of `e_a` alone, up to the sign `u`. -/
def cb : Fin 5 → ℕ := ![1, 0, 0, 0, 0]
def cc : Fin 5 → ℕ := ![2, 2, 3, 5, 6]
def cu : Fin 5 → ℤ := ![1, -1, -1, -1, -1]

theorem concise_facts : ∀ a : Fin 5, ∀ a' : Fin L, (a' : ℕ) < 5 →
    FreeNilpotentLieAlgebras.tensor 2 4 ℤ a' ⟨cb a, by fin_cases a <;> decide⟩
      ⟨cc a, by fin_cases a <;> decide⟩ =
      if (a' : ℕ) = a then cu a else 0 := by
  decide +kernel

/-- The slice vectors `[x, e_b]` for `b = 1, 2, 3, 4` and their lowest positions. -/
def lo : Fin 4 → ℕ := ![2, 3, 5, 6]

theorem slice_zero : ∀ t : Fin 4, ∀ c : Fin L, (c : ℕ) < lo t → ∀ a : Fin L, (a : ℕ) < 5 →
    FreeNilpotentLieAlgebras.tensor 2 4 ℤ a ⟨t + 1, by have := hLn; have := hL; omega⟩ c = 0 := by
  decide +kernel

theorem slice_at : ∀ t : Fin 4, ∀ a : Fin L, (a : ℕ) < 5 →
    FreeNilpotentLieAlgebras.tensor 2 4 ℤ a ⟨t + 1, by have := hLn; have := hL; omega⟩
      ⟨lo t, by fin_cases t <;> decide⟩ = if (a : ℕ) = 0 then 1 else 0 := by
  decide +kernel

theorem fn_bound : 8 ≤ bilinearRank (freeNilpotentLieBracket 2 4 ℂ) := by
  let ι : (Fin 5 → ℂ) →ₗ[ℂ] FreeNilpotentLieAlgebras 2 4 ℂ :=
    { toFun := fun x c => if h : (c : ℕ) < 5 then x ⟨c, h⟩ else 0
      map_add' := fun x y => by
        funext c
        change (if h : (c : ℕ) < 5 then (x + y) ⟨c, h⟩ else 0) =
          (if h : (c : ℕ) < 5 then x ⟨c, h⟩ else 0) + (if h : (c : ℕ) < 5 then y ⟨c, h⟩ else 0)
        split_ifs <;> simp
      map_smul' := fun r x => by
        funext c
        change (if h : (c : ℕ) < 5 then (r • x) ⟨c, h⟩ else 0) =
          r * (if h : (c : ℕ) < 5 then x ⟨c, h⟩ else 0)
        split_ifs <;> simp }
  have hι : ∀ x (a : Fin L) (ha : (a : ℕ) < 5), ι x a = x ⟨a, ha⟩ := fun x a ha => by
    change (if h : (a : ℕ) < 5 then x ⟨a, h⟩ else 0) = _
    simp [ha]
  have hv : ∀ x (a : Fin L), 5 ≤ (a : ℕ) → ι x a = 0 := fun x a ha => by
    change (if h : (a : ℕ) < 5 then x ⟨a, h⟩ else 0) = 0
    simp [show ¬ (a : ℕ) < 5 by omega]
  let g := (freeNilpotentLieBracket 2 4 ℂ).comp ι
  have hgx : ∀ x b, g x (FreeNilpotentLieAlgebras.basis 2 4 ℂ b) =
      ι x * FreeNilpotentLieAlgebras.basis 2 4 ℂ b := fun _ _ => rfl
  have hle : bilinearRank g ≤ bilinearRank (freeNilpotentLieBracket 2 4 ℂ) :=
    bilinearRank_comp_le _ g ι LinearMap.id LinearMap.id fun _ _ => rfl
  have hf : ∀ x, g x = 0 → x = 0 := by
    intro x hx
    funext a
    have h := congrFun (LinearMap.congr_fun hx
      (FreeNilpotentLieAlgebras.basis 2 4 ℂ ⟨cb a, by fin_cases a <;> decide⟩))
      ⟨cc a, by fin_cases a <;> decide⟩
    rw [hgx, fn_at _ (hv x) _ _ ⟨a, by have := hLn; have := hL; omega⟩ (cu a) (fun a' ha' => by
      rw [concise_facts a a' ha']; simp [Fin.ext_iff]) (by simp)] at h
    rw [hι x _ (by simp)] at h
    have hu : (cu a : ℂ) ≠ 0 := by fin_cases a <;> simp [cu]
    exact (mul_eq_zero.mp h).resolve_left hu
  let φ : (Fin 5 → ℂ) →ₗ[ℂ] ℂ := LinearMap.proj 0
  have hφ : φ ≠ 0 := by
    intro h
    have := LinearMap.congr_fun h (Pi.single 0 1)
    simp [φ] at this
  have hslice : ∀ x, φ x ≠ 0 → 4 ≤ finrank ℂ (LinearMap.range (g x)) := by
    intro x hx
    let w : Fin 4 → FreeNilpotentLieAlgebras 2 4 ℂ :=
      fun t => g x (FreeNilpotentLieAlgebras.basis 2 4 ℂ ⟨t + 1, by have := hLn; have := hL; omega⟩)
    have hli : LinearIndependent ℂ w := by
      refine LinearIndependent.of_comp (StructAlg.equivFun (R := ℂ)).toLinearMap ?_
      refine linearIndependent_of_lowest _
        (fun t => ⟨lo t, by fin_cases t <;> decide⟩) ?_ ?_ ?_
      · intro t t' htt
        fin_cases t <;> fin_cases t' <;> simp_all [lo, Fin.lt_def]
      · intro t c hc
        simp only [Function.comp_apply, LinearEquiv.coe_coe, StructAlg.equivFun_apply, w, hgx]
        exact fn_zero _ (hv x) _ _ (slice_zero t c hc)
      · intro t
        simp only [Function.comp_apply, LinearEquiv.coe_coe, StructAlg.equivFun_apply, w, hgx]
        rw [fn_at _ (hv x) _ _ ⟨0, by have := hLn; have := hL; omega⟩ 1 (fun a ha => by
          rw [slice_at t a ha]; simp [Fin.ext_iff]) (by simp)]
        rw [hι x _ (by simp)]
        simpa [φ] using hx
    have hspan : Submodule.span ℂ (Set.range w) ≤ LinearMap.range (g x) := by
      rw [Submodule.span_le]
      rintro _ ⟨t, rfl⟩
      exact LinearMap.mem_range_self _ _
    have := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli, Fintype.card_fin] at this
    exact this
  have h := le_bilinearRank_of_slice g hf φ hφ (q := 4) (s := 4)
    (by rw [Module.finrank_fin_fun]; omega) hslice
  omega

theorem main  :
    8 ≤ OpenTanuki.bilinearRank (Catalogue.freeNilpotentLieBracket 2 4 ℂ) := by
  exact fn_bound

end FreeNilpotentLieAlgebras.R004239