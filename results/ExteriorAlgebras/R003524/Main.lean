import Catalogue.ExteriorAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.MoreInstances
import OpenTanuki.Bilinear.UniformSubstitution
import Mathlib.Basic.Complex.Basic

/-! Multiplication in the exterior algebra `Λ(ℂ^4)` has tensor rank at least `33`. Let `W` be the span
of the basis elements `e_U` with `|U| ≥ 2`, of dimension `11`. Substitute eleven first factors that
are independent on `W`: the first argument becomes a complement of `W`, which contains `1 - w₀` and
`e_i - w_i` with `w_i ∈ W`. Then substitute eleven second factors that are independent on `W`, which
leaves `1 - w'₀` and `e_i - w'_i`. The products `(e_S - w_S)(e_T - w'_T)` equal `±e_{S ∪ T}` plus terms of
higher degree, so the eleven products with `|S|, |T| ≤ 1` and `S ∪ T` running over the sets of size at
most two are linearly independent. Hence the rank is at least `11 + 11 + 11`. -/

namespace ExteriorAlgebras.R003524
open OpenTanuki Catalogue Module Finset

section Complement

variable {F : Type*} [Field F]
variable {M N P : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup P] [Module F P] [Module.Finite F M] [Module.Finite F N] [Module.Finite F P]

/-- Killing the first factors of the terms in `S` restricts the first argument to a subspace of
codimension at most `|S|` on which `f` has rank at most the number of other terms. -/
theorem restrict_kill' {r : ℕ} (f : M →ₗ[F] N →ₗ[F] P) (a : Fin r → M →ₗ[F] F)
    (b : Fin r → N →ₗ[F] F) (c : Fin r → P) (h : ∀ x y, f x y = ∑ i, (a i x * b i y) • c i)
    (S : Finset (Fin r)) :
    finrank F M ≤ finrank F (LinearMap.ker (LinearMap.pi fun i : S => a i)) + S.card ∧
      bilinearRank (f.comp (LinearMap.ker (LinearMap.pi fun i : S => a i)).subtype) + S.card ≤ r := by
  classical
  constructor
  · have hrn := (LinearMap.pi fun i : S => a i).finrank_range_add_finrank_ker
    have hr : finrank F (LinearMap.range (LinearMap.pi fun i : S => a i)) ≤ S.card := by
      refine (Submodule.finrank_le _).trans ?_
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe, le_refl]
    omega
  · set K := LinearMap.ker (LinearMap.pi fun i : S => a i)
    have hk (x : K) (i : Fin r) (hi : i ∈ S) : a i x = 0 := by
      have hx := x.2
      rw [LinearMap.mem_ker] at hx
      exact congrFun hx ⟨i, hi⟩
    have hb := bilinearRank_le_of_sum (f := f.comp K.subtype) Sᶜ (fun i => (a i).comp K.subtype)
      b c fun x y => by
        change f x y = _
        rw [h]
        symm
        apply sum_subset (subset_univ Sᶜ)
        intro i _ hi
        have hiS : i ∈ S := by simpa only [mem_compl, not_not] using hi
        change (a i x * b i y) • c i = 0
        rw [hk x i hiS, zero_mul, zero_smul]
    rw [card_compl, Fintype.card_fin] at hb
    have hS : S.card ≤ r := by simpa only [card_univ, Fintype.card_fin] using card_le_univ S
    omega

/-- The substitution method with a complement: if `f` vanishes on no nonzero element of a
subspace `W` of its first argument, and `R(f|K) ≥ s` for every subspace `K` with `K ∩ W = 0` and
`dim K + dim W ≥ dim M`, then `R(f) ≥ s + dim W`. -/
theorem le_bilinearRank_of_complement (f : M →ₗ[F] N →ₗ[F] P) (W : Submodule F M)
    (hW : ∀ w ∈ W, f w = 0 → w = 0) {s : ℕ}
    (h : ∀ K : Submodule F M, K ⊓ W = ⊥ → finrank F M ≤ finrank F K + finrank F W →
      s ≤ bilinearRank (f.comp K.subtype)) :
    s + finrank F W ≤ bilinearRank f := by
  classical
  obtain ⟨a, b, c, hsum⟩ := exists_bilinearRank_sum f
  obtain ⟨S, -, hS, e, he⟩ := exists_eval_basis_in (M := W) univ
    (fun i => (a i).comp W.subtype) (fun x hx => by
      have h0 : f x = 0 := LinearMap.ext fun y => by
        rw [hsum, LinearMap.zero_apply]
        exact sum_eq_zero fun i _ => by
          have := hx i (mem_univ i)
          simp only [LinearMap.comp_apply, Submodule.coe_subtype] at this
          rw [this, zero_mul, zero_smul]
      exact Subtype.ext (hW x x.2 h0))
  obtain ⟨hdim, hrank⟩ := restrict_kill' f a b c hsum S
  have hKW : LinearMap.ker (LinearMap.pi fun i : S => a i) ⊓ W = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    obtain ⟨hxK, hxW⟩ := Submodule.mem_inf.mp hx
    have h0 : e ⟨x, hxW⟩ = 0 := funext fun i => by
      rw [he]
      exact congrFun (LinearMap.mem_ker.mp hxK) i
    have := e.injective (h0.trans e.map_zero.symm)
    exact congrArg Subtype.val this
  have hs := h _ hKW (by rw [← hS]; exact hdim)
  omega

end Complement


theorem tensor_cast (i j k : Fin (2 ^ 4)) :
    ExteriorAlgebras.tensor 4 ℂ i j k = ((ExteriorAlgebras.tensor 4 ℤ i j k : ℤ) : ℂ) := by
  simp only [ExteriorAlgebras.tensor]
  split_ifs <;> simp

abbrev A := ExteriorAlgebras 4 ℂ


/-- Structure constants of `Λ(ℂ^4)` for the output coordinate `0`. -/
def row0 : Fin 16 → Fin 16 → ℤ := ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem row0_eq : ∀ i j : Fin 16, ExteriorAlgebras.tensor 4 ℤ i j 0 = row0 i j := by
  decide +kernel

set_option linter.unusedTactic false in
theorem mul0 (x y : A) : (x * y) 0 = x 0 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 16, ∑ j : Fin 16, ExteriorAlgebras.tensor 4 ℂ i j 0 * x i * y j = _
  simp only [tensor_cast, row0_eq, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [row0]
  try ring


/-- Structure constants of `Λ(ℂ^4)` for the output coordinate `1`. -/
def row1 : Fin 16 → Fin 16 → ℤ := ![![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem row1_eq : ∀ i j : Fin 16, ExteriorAlgebras.tensor 4 ℤ i j 1 = row1 i j := by
  decide +kernel

set_option linter.unusedTactic false in
theorem mul1 (x y : A) : (x * y) 1 = x 0 * y 1 + x 1 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 16, ∑ j : Fin 16, ExteriorAlgebras.tensor 4 ℂ i j 1 * x i * y j = _
  simp only [tensor_cast, row1_eq, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [row1]
  try ring


/-- Structure constants of `Λ(ℂ^4)` for the output coordinate `2`. -/
def row2 : Fin 16 → Fin 16 → ℤ := ![![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem row2_eq : ∀ i j : Fin 16, ExteriorAlgebras.tensor 4 ℤ i j 2 = row2 i j := by
  decide +kernel

set_option linter.unusedTactic false in
theorem mul2 (x y : A) : (x * y) 2 = x 0 * y 2 + x 2 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 16, ∑ j : Fin 16, ExteriorAlgebras.tensor 4 ℂ i j 2 * x i * y j = _
  simp only [tensor_cast, row2_eq, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [row2]
  try ring


/-- Structure constants of `Λ(ℂ^4)` for the output coordinate `3`. -/
def row3 : Fin 16 → Fin 16 → ℤ := ![![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem row3_eq : ∀ i j : Fin 16, ExteriorAlgebras.tensor 4 ℤ i j 3 = row3 i j := by
  decide +kernel

set_option linter.unusedTactic false in
theorem mul3 (x y : A) : (x * y) 3 = x 0 * y 3 + x 1 * y 2 - x 2 * y 1 + x 3 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 16, ∑ j : Fin 16, ExteriorAlgebras.tensor 4 ℂ i j 3 * x i * y j = _
  simp only [tensor_cast, row3_eq, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [row3]
  try ring


/-- Structure constants of `Λ(ℂ^4)` for the output coordinate `4`. -/
def row4 : Fin 16 → Fin 16 → ℤ := ![![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem row4_eq : ∀ i j : Fin 16, ExteriorAlgebras.tensor 4 ℤ i j 4 = row4 i j := by
  decide +kernel

set_option linter.unusedTactic false in
theorem mul4 (x y : A) : (x * y) 4 = x 0 * y 4 + x 4 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 16, ∑ j : Fin 16, ExteriorAlgebras.tensor 4 ℂ i j 4 * x i * y j = _
  simp only [tensor_cast, row4_eq, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [row4]
  try ring


/-- Structure constants of `Λ(ℂ^4)` for the output coordinate `5`. -/
def row5 : Fin 16 → Fin 16 → ℤ := ![![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem row5_eq : ∀ i j : Fin 16, ExteriorAlgebras.tensor 4 ℤ i j 5 = row5 i j := by
  decide +kernel

set_option linter.unusedTactic false in
theorem mul5 (x y : A) : (x * y) 5 = x 0 * y 5 + x 1 * y 4 - x 4 * y 1 + x 5 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 16, ∑ j : Fin 16, ExteriorAlgebras.tensor 4 ℂ i j 5 * x i * y j = _
  simp only [tensor_cast, row5_eq, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [row5]
  try ring


/-- Structure constants of `Λ(ℂ^4)` for the output coordinate `6`. -/
def row6 : Fin 16 → Fin 16 → ℤ := ![![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem row6_eq : ∀ i j : Fin 16, ExteriorAlgebras.tensor 4 ℤ i j 6 = row6 i j := by
  decide +kernel

set_option linter.unusedTactic false in
theorem mul6 (x y : A) : (x * y) 6 = x 0 * y 6 + x 2 * y 4 - x 4 * y 2 + x 6 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 16, ∑ j : Fin 16, ExteriorAlgebras.tensor 4 ℂ i j 6 * x i * y j = _
  simp only [tensor_cast, row6_eq, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [row6]
  try ring


/-- Structure constants of `Λ(ℂ^4)` for the output coordinate `7`. -/
def row7 : Fin 16 → Fin 16 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem row7_eq : ∀ i j : Fin 16, ExteriorAlgebras.tensor 4 ℤ i j 7 = row7 i j := by
  decide +kernel

set_option linter.unusedTactic false in
theorem mul7 (x y : A) : (x * y) 7 = x 0 * y 7 + x 1 * y 6 - x 2 * y 5 + x 3 * y 4 + x 4 * y 3 - x 5 * y 2 + x 6 * y 1 + x 7 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 16, ∑ j : Fin 16, ExteriorAlgebras.tensor 4 ℂ i j 7 * x i * y j = _
  simp only [tensor_cast, row7_eq, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [row7]
  try ring


/-- Structure constants of `Λ(ℂ^4)` for the output coordinate `8`. -/
def row8 : Fin 16 → Fin 16 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem row8_eq : ∀ i j : Fin 16, ExteriorAlgebras.tensor 4 ℤ i j 8 = row8 i j := by
  decide +kernel

set_option linter.unusedTactic false in
theorem mul8 (x y : A) : (x * y) 8 = x 0 * y 8 + x 8 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 16, ∑ j : Fin 16, ExteriorAlgebras.tensor 4 ℂ i j 8 * x i * y j = _
  simp only [tensor_cast, row8_eq, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [row8]
  try ring


/-- Structure constants of `Λ(ℂ^4)` for the output coordinate `9`. -/
def row9 : Fin 16 → Fin 16 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem row9_eq : ∀ i j : Fin 16, ExteriorAlgebras.tensor 4 ℤ i j 9 = row9 i j := by
  decide +kernel

set_option linter.unusedTactic false in
theorem mul9 (x y : A) : (x * y) 9 = x 0 * y 9 + x 1 * y 8 - x 8 * y 1 + x 9 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 16, ∑ j : Fin 16, ExteriorAlgebras.tensor 4 ℂ i j 9 * x i * y j = _
  simp only [tensor_cast, row9_eq, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [row9]
  try ring


/-- Structure constants of `Λ(ℂ^4)` for the output coordinate `10`. -/
def row10 : Fin 16 → Fin 16 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem row10_eq : ∀ i j : Fin 16, ExteriorAlgebras.tensor 4 ℤ i j 10 = row10 i j := by
  decide +kernel

set_option linter.unusedTactic false in
theorem mul10 (x y : A) : (x * y) 10 = x 0 * y 10 + x 2 * y 8 - x 8 * y 2 + x 10 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 16, ∑ j : Fin 16, ExteriorAlgebras.tensor 4 ℂ i j 10 * x i * y j = _
  simp only [tensor_cast, row10_eq, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [row10]
  try ring


/-- Structure constants of `Λ(ℂ^4)` for the output coordinate `11`. -/
def row11 : Fin 16 → Fin 16 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem row11_eq : ∀ i j : Fin 16, ExteriorAlgebras.tensor 4 ℤ i j 11 = row11 i j := by
  decide +kernel

set_option linter.unusedTactic false in
theorem mul11 (x y : A) : (x * y) 11 = x 0 * y 11 + x 1 * y 10 - x 2 * y 9 + x 3 * y 8 + x 8 * y 3 - x 9 * y 2 + x 10 * y 1 + x 11 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 16, ∑ j : Fin 16, ExteriorAlgebras.tensor 4 ℂ i j 11 * x i * y j = _
  simp only [tensor_cast, row11_eq, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [row11]
  try ring


/-- Structure constants of `Λ(ℂ^4)` for the output coordinate `12`. -/
def row12 : Fin 16 → Fin 16 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem row12_eq : ∀ i j : Fin 16, ExteriorAlgebras.tensor 4 ℤ i j 12 = row12 i j := by
  decide +kernel

set_option linter.unusedTactic false in
theorem mul12 (x y : A) : (x * y) 12 = x 0 * y 12 + x 4 * y 8 - x 8 * y 4 + x 12 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 16, ∑ j : Fin 16, ExteriorAlgebras.tensor 4 ℂ i j 12 * x i * y j = _
  simp only [tensor_cast, row12_eq, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [row12]
  try ring


/-- Structure constants of `Λ(ℂ^4)` for the output coordinate `13`. -/
def row13 : Fin 16 → Fin 16 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem row13_eq : ∀ i j : Fin 16, ExteriorAlgebras.tensor 4 ℤ i j 13 = row13 i j := by
  decide +kernel

set_option linter.unusedTactic false in
theorem mul13 (x y : A) : (x * y) 13 = x 0 * y 13 + x 1 * y 12 - x 4 * y 9 + x 5 * y 8 + x 8 * y 5 - x 9 * y 4 + x 12 * y 1 + x 13 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 16, ∑ j : Fin 16, ExteriorAlgebras.tensor 4 ℂ i j 13 * x i * y j = _
  simp only [tensor_cast, row13_eq, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [row13]
  try ring


/-- Structure constants of `Λ(ℂ^4)` for the output coordinate `14`. -/
def row14 : Fin 16 → Fin 16 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem row14_eq : ∀ i j : Fin 16, ExteriorAlgebras.tensor 4 ℤ i j 14 = row14 i j := by
  decide +kernel

set_option linter.unusedTactic false in
theorem mul14 (x y : A) : (x * y) 14 = x 0 * y 14 + x 2 * y 12 - x 4 * y 10 + x 6 * y 8 + x 8 * y 6 - x 10 * y 4 + x 12 * y 2 + x 14 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 16, ∑ j : Fin 16, ExteriorAlgebras.tensor 4 ℂ i j 14 * x i * y j = _
  simp only [tensor_cast, row14_eq, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [row14]
  try ring


/-- Structure constants of `Λ(ℂ^4)` for the output coordinate `15`. -/
def row15 : Fin 16 → Fin 16 → ℤ := ![![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

theorem row15_eq : ∀ i j : Fin 16, ExteriorAlgebras.tensor 4 ℤ i j 15 = row15 i j := by
  decide +kernel

set_option linter.unusedTactic false in
theorem mul15 (x y : A) : (x * y) 15 = x 0 * y 15 + x 1 * y 14 - x 2 * y 13 + x 3 * y 12 + x 4 * y 11 - x 5 * y 10 + x 6 * y 9 + x 7 * y 8 - x 8 * y 7 + x 9 * y 6 - x 10 * y 5 - x 11 * y 4 + x 12 * y 3 + x 13 * y 2 - x 14 * y 1 + x 15 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 16, ∑ j : Fin 16, ExteriorAlgebras.tensor 4 ℂ i j 15 * x i * y j = _
  simp only [tensor_cast, row15_eq, Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp [row15]
  try ring


/-- `∑ c_t • u_t` for 5 vectors as a linear map of `c`. -/
noncomputable def lin5 {V : Type*} [AddCommGroup V] [Module ℂ V] (u0 u1 u2 u3 u4 : V) :
    (Fin 5 → ℂ) →ₗ[ℂ] V :=
  (LinearMap.proj (0 : Fin 5) : (Fin 5 → ℂ) →ₗ[ℂ] ℂ).smulRight u0 +
    (LinearMap.proj (1 : Fin 5) : (Fin 5 → ℂ) →ₗ[ℂ] ℂ).smulRight u1 +
    (LinearMap.proj (2 : Fin 5) : (Fin 5 → ℂ) →ₗ[ℂ] ℂ).smulRight u2 +
    (LinearMap.proj (3 : Fin 5) : (Fin 5 → ℂ) →ₗ[ℂ] ℂ).smulRight u3 +
    (LinearMap.proj (4 : Fin 5) : (Fin 5 → ℂ) →ₗ[ℂ] ℂ).smulRight u4

theorem lin5_apply {V : Type*} [AddCommGroup V] [Module ℂ V] (u0 u1 u2 u3 u4 : V) (c : Fin 5 → ℂ) :
    lin5 u0 u1 u2 u3 u4 c = c 0 • u0 + c 1 • u1 + c 2 • u2 + c 3 • u3 + c 4 • u4 := rfl


/-- `∑ c_t • u_t` for 11 vectors as a linear map of `c`. -/
noncomputable def lin11 {V : Type*} [AddCommGroup V] [Module ℂ V] (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 : V) :
    (Fin 11 → ℂ) →ₗ[ℂ] V :=
  (LinearMap.proj (0 : Fin 11) : (Fin 11 → ℂ) →ₗ[ℂ] ℂ).smulRight u0 +
    (LinearMap.proj (1 : Fin 11) : (Fin 11 → ℂ) →ₗ[ℂ] ℂ).smulRight u1 +
    (LinearMap.proj (2 : Fin 11) : (Fin 11 → ℂ) →ₗ[ℂ] ℂ).smulRight u2 +
    (LinearMap.proj (3 : Fin 11) : (Fin 11 → ℂ) →ₗ[ℂ] ℂ).smulRight u3 +
    (LinearMap.proj (4 : Fin 11) : (Fin 11 → ℂ) →ₗ[ℂ] ℂ).smulRight u4 +
    (LinearMap.proj (5 : Fin 11) : (Fin 11 → ℂ) →ₗ[ℂ] ℂ).smulRight u5 +
    (LinearMap.proj (6 : Fin 11) : (Fin 11 → ℂ) →ₗ[ℂ] ℂ).smulRight u6 +
    (LinearMap.proj (7 : Fin 11) : (Fin 11 → ℂ) →ₗ[ℂ] ℂ).smulRight u7 +
    (LinearMap.proj (8 : Fin 11) : (Fin 11 → ℂ) →ₗ[ℂ] ℂ).smulRight u8 +
    (LinearMap.proj (9 : Fin 11) : (Fin 11 → ℂ) →ₗ[ℂ] ℂ).smulRight u9 +
    (LinearMap.proj (10 : Fin 11) : (Fin 11 → ℂ) →ₗ[ℂ] ℂ).smulRight u10

theorem lin11_apply {V : Type*} [AddCommGroup V] [Module ℂ V] (u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 : V) (c : Fin 11 → ℂ) :
    lin11 u0 u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 c = c 0 • u0 + c 1 • u1 + c 2 • u2 + c 3 • u3 + c 4 • u4 + c 5 • u5 + c 6 • u6 + c 7 • u7 + c 8 • u8 + c 9 • u9 + c 10 • u10 := rfl


/-- The basis vector of index `P`. -/
def bv (P : Fin 16) : A := fun O => if P = O then 1 else 0

theorem bv_apply (P O : Fin 16) : bv P O = if P = O then 1 else 0 := rfl

/-- Elements `e - w` with `w ∈ W` exist in every complement of `W`. -/
theorem exists_in_complement (K W : Submodule ℂ A) (hKW : K ⊓ W = ⊥)
    (hdim : finrank ℂ A ≤ finrank ℂ K + finrank ℂ W) (e : A) :
    ∃ k ∈ K, ∃ w ∈ W, k + w = e := by
  have hsup : K ⊔ W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq K W
    rw [hKW, finrank_bot] at h1
    have h2 := Submodule.finrank_le (K ⊔ W)
    omega
  have he : e ∈ K ⊔ W := hsup ▸ Submodule.mem_top
  exact Submodule.mem_sup.mp he


set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 16000000 in
theorem lowerA : 33 ≤ bilinearRank (LinearMap.mul ℂ A) := by
  set f := LinearMap.mul ℂ A
  have hf : ∀ x y, f x y = x * y := fun _ _ => rfl
  let jW : (Fin 11 → ℂ) →ₗ[ℂ] A := lin11 (bv 3) (bv 5) (bv 6) (bv 7) (bv 9) (bv 10) (bv 11) (bv 12) (bv 13) (bv 14) (bv 15)
  have hjinj : Function.Injective jW := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have h0 := congrFun hv 3
    have h1 := congrFun hv 5
    have h2 := congrFun hv 6
    have h3 := congrFun hv 7
    have h4 := congrFun hv 9
    have h5 := congrFun hv 10
    have h6 := congrFun hv 11
    have h7 := congrFun hv 12
    have h8 := congrFun hv 13
    have h9 := congrFun hv 14
    have h10 := congrFun hv 15
    simp only [jW, lin11_apply, StructAlg.add_apply, StructAlg.smul_apply, bv_apply,
      StructAlg.zero_apply] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    simp at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    funext i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
    · simpa using h4
    · simpa using h5
    · simpa using h6
    · simpa using h7
    · simpa using h8
    · simpa using h9
    · simpa using h10
  have hWdim : finrank ℂ (LinearMap.range jW) = 11 := by
    rw [LinearMap.finrank_range_of_inj hjinj, Module.finrank_fin_fun]
  have hW : ∀ w ∈ LinearMap.range jW, f w = 0 → w = 0 := by
    rintro _ ⟨v, rfl⟩ hv
    have g1 := LinearMap.congr_fun hv (bv 0)
    rw [LinearMap.zero_apply] at g1
    change jW v * bv 0 = 0 at g1
    have h0 := congrFun g1 3
    have h1 := congrFun g1 5
    have h2 := congrFun g1 6
    have h3 := congrFun g1 7
    have h4 := congrFun g1 9
    have h5 := congrFun g1 10
    have h6 := congrFun g1 11
    have h7 := congrFun g1 12
    have h8 := congrFun g1 13
    have h9 := congrFun g1 14
    have h10 := congrFun g1 15
    change _ = (0 : ℂ) at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    simp only [mul0, mul1, mul2, mul3, mul4, mul5, mul6, mul7, mul8, mul9, mul10, mul11, mul12, mul13, mul14, mul15, jW, lin11_apply, StructAlg.add_apply, StructAlg.smul_apply, bv_apply] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    simp at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
    have : v = 0 := by
      funext i
      fin_cases i
      · simpa using h0
      · simpa using h1
      · simpa using h2
      · simpa using h3
      · simpa using h4
      · simpa using h5
      · simpa using h6
      · simpa using h7
      · simpa using h8
      · simpa using h9
      · simpa using h10
    rw [this, map_zero]
  have key := le_bilinearRank_of_complement f (LinearMap.range jW) hW (s := 22) (by
    intro K hKW hdim
    obtain ⟨k0, hk0, _, ⟨a0, rfl⟩, hs0⟩ := exists_in_complement K _ hKW hdim (bv 0)
    obtain ⟨k1, hk1, _, ⟨a1, rfl⟩, hs1⟩ := exists_in_complement K _ hKW hdim (bv 1)
    obtain ⟨k2, hk2, _, ⟨a2, rfl⟩, hs2⟩ := exists_in_complement K _ hKW hdim (bv 2)
    obtain ⟨k3, hk3, _, ⟨a3, rfl⟩, hs3⟩ := exists_in_complement K _ hKW hdim (bv 4)
    obtain ⟨k4, hk4, _, ⟨a4, rfl⟩, hs4⟩ := exists_in_complement K _ hKW hdim (bv 8)
    have ck0 : ∀ O, k0 O = bv 0 O - jW a0 O := fun O => by rw [← hs0]; simp
    have k0_0 : k0 0 = 1 := by rw [ck0]; simp [jW, lin11_apply, bv_apply]
    have k0_1 : k0 1 = 0 := by rw [ck0]; simp [jW, lin11_apply, bv_apply]
    have k0_2 : k0 2 = 0 := by rw [ck0]; simp [jW, lin11_apply, bv_apply]
    have k0_3 : k0 3 = -a0 0 := by rw [ck0]; simp [jW, lin11_apply, bv_apply]
    have k0_4 : k0 4 = 0 := by rw [ck0]; simp [jW, lin11_apply, bv_apply]
    have k0_5 : k0 5 = -a0 1 := by rw [ck0]; simp [jW, lin11_apply, bv_apply]
    have k0_6 : k0 6 = -a0 2 := by rw [ck0]; simp [jW, lin11_apply, bv_apply]
    have k0_7 : k0 7 = -a0 3 := by rw [ck0]; simp [jW, lin11_apply, bv_apply]
    have k0_8 : k0 8 = 0 := by rw [ck0]; simp [jW, lin11_apply, bv_apply]
    have k0_9 : k0 9 = -a0 4 := by rw [ck0]; simp [jW, lin11_apply, bv_apply]
    have k0_10 : k0 10 = -a0 5 := by rw [ck0]; simp [jW, lin11_apply, bv_apply]
    have k0_11 : k0 11 = -a0 6 := by rw [ck0]; simp [jW, lin11_apply, bv_apply]
    have k0_12 : k0 12 = -a0 7 := by rw [ck0]; simp [jW, lin11_apply, bv_apply]
    have k0_13 : k0 13 = -a0 8 := by rw [ck0]; simp [jW, lin11_apply, bv_apply]
    have k0_14 : k0 14 = -a0 9 := by rw [ck0]; simp [jW, lin11_apply, bv_apply]
    have k0_15 : k0 15 = -a0 10 := by rw [ck0]; simp [jW, lin11_apply, bv_apply]
    have ck1 : ∀ O, k1 O = bv 1 O - jW a1 O := fun O => by rw [← hs1]; simp
    have k1_0 : k1 0 = 0 := by rw [ck1]; simp [jW, lin11_apply, bv_apply]
    have k1_1 : k1 1 = 1 := by rw [ck1]; simp [jW, lin11_apply, bv_apply]
    have k1_2 : k1 2 = 0 := by rw [ck1]; simp [jW, lin11_apply, bv_apply]
    have k1_3 : k1 3 = -a1 0 := by rw [ck1]; simp [jW, lin11_apply, bv_apply]
    have k1_4 : k1 4 = 0 := by rw [ck1]; simp [jW, lin11_apply, bv_apply]
    have k1_5 : k1 5 = -a1 1 := by rw [ck1]; simp [jW, lin11_apply, bv_apply]
    have k1_6 : k1 6 = -a1 2 := by rw [ck1]; simp [jW, lin11_apply, bv_apply]
    have k1_7 : k1 7 = -a1 3 := by rw [ck1]; simp [jW, lin11_apply, bv_apply]
    have k1_8 : k1 8 = 0 := by rw [ck1]; simp [jW, lin11_apply, bv_apply]
    have k1_9 : k1 9 = -a1 4 := by rw [ck1]; simp [jW, lin11_apply, bv_apply]
    have k1_10 : k1 10 = -a1 5 := by rw [ck1]; simp [jW, lin11_apply, bv_apply]
    have k1_11 : k1 11 = -a1 6 := by rw [ck1]; simp [jW, lin11_apply, bv_apply]
    have k1_12 : k1 12 = -a1 7 := by rw [ck1]; simp [jW, lin11_apply, bv_apply]
    have k1_13 : k1 13 = -a1 8 := by rw [ck1]; simp [jW, lin11_apply, bv_apply]
    have k1_14 : k1 14 = -a1 9 := by rw [ck1]; simp [jW, lin11_apply, bv_apply]
    have k1_15 : k1 15 = -a1 10 := by rw [ck1]; simp [jW, lin11_apply, bv_apply]
    have ck2 : ∀ O, k2 O = bv 2 O - jW a2 O := fun O => by rw [← hs2]; simp
    have k2_0 : k2 0 = 0 := by rw [ck2]; simp [jW, lin11_apply, bv_apply]
    have k2_1 : k2 1 = 0 := by rw [ck2]; simp [jW, lin11_apply, bv_apply]
    have k2_2 : k2 2 = 1 := by rw [ck2]; simp [jW, lin11_apply, bv_apply]
    have k2_3 : k2 3 = -a2 0 := by rw [ck2]; simp [jW, lin11_apply, bv_apply]
    have k2_4 : k2 4 = 0 := by rw [ck2]; simp [jW, lin11_apply, bv_apply]
    have k2_5 : k2 5 = -a2 1 := by rw [ck2]; simp [jW, lin11_apply, bv_apply]
    have k2_6 : k2 6 = -a2 2 := by rw [ck2]; simp [jW, lin11_apply, bv_apply]
    have k2_7 : k2 7 = -a2 3 := by rw [ck2]; simp [jW, lin11_apply, bv_apply]
    have k2_8 : k2 8 = 0 := by rw [ck2]; simp [jW, lin11_apply, bv_apply]
    have k2_9 : k2 9 = -a2 4 := by rw [ck2]; simp [jW, lin11_apply, bv_apply]
    have k2_10 : k2 10 = -a2 5 := by rw [ck2]; simp [jW, lin11_apply, bv_apply]
    have k2_11 : k2 11 = -a2 6 := by rw [ck2]; simp [jW, lin11_apply, bv_apply]
    have k2_12 : k2 12 = -a2 7 := by rw [ck2]; simp [jW, lin11_apply, bv_apply]
    have k2_13 : k2 13 = -a2 8 := by rw [ck2]; simp [jW, lin11_apply, bv_apply]
    have k2_14 : k2 14 = -a2 9 := by rw [ck2]; simp [jW, lin11_apply, bv_apply]
    have k2_15 : k2 15 = -a2 10 := by rw [ck2]; simp [jW, lin11_apply, bv_apply]
    have ck3 : ∀ O, k3 O = bv 4 O - jW a3 O := fun O => by rw [← hs3]; simp
    have k3_0 : k3 0 = 0 := by rw [ck3]; simp [jW, lin11_apply, bv_apply]
    have k3_1 : k3 1 = 0 := by rw [ck3]; simp [jW, lin11_apply, bv_apply]
    have k3_2 : k3 2 = 0 := by rw [ck3]; simp [jW, lin11_apply, bv_apply]
    have k3_3 : k3 3 = -a3 0 := by rw [ck3]; simp [jW, lin11_apply, bv_apply]
    have k3_4 : k3 4 = 1 := by rw [ck3]; simp [jW, lin11_apply, bv_apply]
    have k3_5 : k3 5 = -a3 1 := by rw [ck3]; simp [jW, lin11_apply, bv_apply]
    have k3_6 : k3 6 = -a3 2 := by rw [ck3]; simp [jW, lin11_apply, bv_apply]
    have k3_7 : k3 7 = -a3 3 := by rw [ck3]; simp [jW, lin11_apply, bv_apply]
    have k3_8 : k3 8 = 0 := by rw [ck3]; simp [jW, lin11_apply, bv_apply]
    have k3_9 : k3 9 = -a3 4 := by rw [ck3]; simp [jW, lin11_apply, bv_apply]
    have k3_10 : k3 10 = -a3 5 := by rw [ck3]; simp [jW, lin11_apply, bv_apply]
    have k3_11 : k3 11 = -a3 6 := by rw [ck3]; simp [jW, lin11_apply, bv_apply]
    have k3_12 : k3 12 = -a3 7 := by rw [ck3]; simp [jW, lin11_apply, bv_apply]
    have k3_13 : k3 13 = -a3 8 := by rw [ck3]; simp [jW, lin11_apply, bv_apply]
    have k3_14 : k3 14 = -a3 9 := by rw [ck3]; simp [jW, lin11_apply, bv_apply]
    have k3_15 : k3 15 = -a3 10 := by rw [ck3]; simp [jW, lin11_apply, bv_apply]
    have ck4 : ∀ O, k4 O = bv 8 O - jW a4 O := fun O => by rw [← hs4]; simp
    have k4_0 : k4 0 = 0 := by rw [ck4]; simp [jW, lin11_apply, bv_apply]
    have k4_1 : k4 1 = 0 := by rw [ck4]; simp [jW, lin11_apply, bv_apply]
    have k4_2 : k4 2 = 0 := by rw [ck4]; simp [jW, lin11_apply, bv_apply]
    have k4_3 : k4 3 = -a4 0 := by rw [ck4]; simp [jW, lin11_apply, bv_apply]
    have k4_4 : k4 4 = 0 := by rw [ck4]; simp [jW, lin11_apply, bv_apply]
    have k4_5 : k4 5 = -a4 1 := by rw [ck4]; simp [jW, lin11_apply, bv_apply]
    have k4_6 : k4 6 = -a4 2 := by rw [ck4]; simp [jW, lin11_apply, bv_apply]
    have k4_7 : k4 7 = -a4 3 := by rw [ck4]; simp [jW, lin11_apply, bv_apply]
    have k4_8 : k4 8 = 1 := by rw [ck4]; simp [jW, lin11_apply, bv_apply]
    have k4_9 : k4 9 = -a4 4 := by rw [ck4]; simp [jW, lin11_apply, bv_apply]
    have k4_10 : k4 10 = -a4 5 := by rw [ck4]; simp [jW, lin11_apply, bv_apply]
    have k4_11 : k4 11 = -a4 6 := by rw [ck4]; simp [jW, lin11_apply, bv_apply]
    have k4_12 : k4 12 = -a4 7 := by rw [ck4]; simp [jW, lin11_apply, bv_apply]
    have k4_13 : k4 13 = -a4 8 := by rw [ck4]; simp [jW, lin11_apply, bv_apply]
    have k4_14 : k4 14 = -a4 9 := by rw [ck4]; simp [jW, lin11_apply, bv_apply]
    have k4_15 : k4 15 = -a4 10 := by rw [ck4]; simp [jW, lin11_apply, bv_apply]
    let ψ : (Fin 5 → ℂ) →ₗ[ℂ] K := lin5 (⟨k0, hk0⟩ : K) (⟨k1, hk1⟩ : K) (⟨k2, hk2⟩ : K) (⟨k3, hk3⟩ : K) (⟨k4, hk4⟩ : K)
    let g2 := (f.comp K.subtype).comp ψ
    have hg2 : ∀ c y, g2 c y = (c 0 • k0 + c 1 • k1 + c 2 • k2 + c 3 • k3 + c 4 • k4) * y := fun _ _ => rfl
    have hle2 : bilinearRank g2 ≤ bilinearRank (f.comp K.subtype) :=
      bilinearRank_comp_le _ g2 ψ LinearMap.id LinearMap.id fun _ _ => rfl
    let j2 : (Fin 11 → ℂ) →ₗ[ℂ] A := lin11 (bv 3) (bv 5) (bv 6) (bv 7) (bv 9) (bv 10) (bv 11) (bv 12) (bv 13) (bv 14) (bv 15)
    have hj2inj : Function.Injective j2 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have h0 := congrFun hv 3
      have h1 := congrFun hv 5
      have h2 := congrFun hv 6
      have h3 := congrFun hv 7
      have h4 := congrFun hv 9
      have h5 := congrFun hv 10
      have h6 := congrFun hv 11
      have h7 := congrFun hv 12
      have h8 := congrFun hv 13
      have h9 := congrFun hv 14
      have h10 := congrFun hv 15
      simp only [j2, lin11_apply, StructAlg.add_apply, StructAlg.smul_apply, bv_apply,
        StructAlg.zero_apply] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      simp at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      funext i
      fin_cases i
      · simpa using h0
      · simpa using h1
      · simpa using h2
      · simpa using h3
      · simpa using h4
      · simpa using h5
      · simpa using h6
      · simpa using h7
      · simpa using h8
      · simpa using h9
      · simpa using h10
    have hW2dim : finrank ℂ (LinearMap.range j2) = 11 := by
      rw [LinearMap.finrank_range_of_inj hj2inj, Module.finrank_fin_fun]
    have hW2 : ∀ y ∈ LinearMap.range j2, g2.flip y = 0 → y = 0 := by
      rintro _ ⟨v, rfl⟩ hv
      have g0 : k0 * j2 v = 0 := by
        have h := LinearMap.congr_fun hv (Pi.single 0 1)
        rw [LinearMap.flip_apply, LinearMap.zero_apply, hg2] at h
        simpa using h
      have h0 := congrFun g0 3
      have h1 := congrFun g0 5
      have h2 := congrFun g0 6
      have h3 := congrFun g0 7
      have h4 := congrFun g0 9
      have h5 := congrFun g0 10
      have h6 := congrFun g0 11
      have h7 := congrFun g0 12
      have h8 := congrFun g0 13
      have h9 := congrFun g0 14
      have h10 := congrFun g0 15
      change _ = (0 : ℂ) at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      simp only [mul0, mul1, mul2, mul3, mul4, mul5, mul6, mul7, mul8, mul9, mul10, mul11, mul12, mul13, mul14, mul15, k0_0, k0_1, k0_2, k0_3, k0_4, k0_5, k0_6, k0_7, k0_8, k0_9, k0_10, k0_11, k0_12, k0_13, k0_14, k0_15, j2, lin11_apply, StructAlg.add_apply,
        StructAlg.smul_apply, bv_apply] at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      simp at h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      have v0 : v 0 = 0 := by linear_combination (1) * h0
      have v1 : v 1 = 0 := by linear_combination (1) * h1
      have v2 : v 2 = 0 := by linear_combination (1) * h2
      have v3 : v 3 = 0 := by linear_combination (1) * h3
      have v4 : v 4 = 0 := by linear_combination (1) * h4
      have v5 : v 5 = 0 := by linear_combination (1) * h5
      have v6 : v 6 = 0 := by linear_combination (1) * h6
      have v7 : v 7 = 0 := by linear_combination (1) * h7
      have v8 : v 8 = 0 := by linear_combination (1) * h8
      have v9 : v 9 = 0 := by linear_combination (1) * h9
      have v10 : v 10 = 0 := by linear_combination (a0 7) * h0 + (-a0 5) * h1 + (a0 4) * h2 + (a0 2) * h4 + (-a0 1) * h5 + (a0 0) * h7 + (1) * h10
      have : v = 0 := by
        funext i
        fin_cases i
        · exact v0
        · exact v1
        · exact v2
        · exact v3
        · exact v4
        · exact v5
        · exact v6
        · exact v7
        · exact v8
        · exact v9
        · exact v10
      rw [this, map_zero]
    have key2 := le_bilinearRank_of_complement g2.flip (LinearMap.range j2) hW2 (s := 11) (by
      intro K' hKW' hdim'
      obtain ⟨n0, hn0, _, ⟨b0, rfl⟩, ht0⟩ := exists_in_complement K' _ hKW' hdim' (bv 0)
      obtain ⟨n1, hn1, _, ⟨b1, rfl⟩, ht1⟩ := exists_in_complement K' _ hKW' hdim' (bv 1)
      obtain ⟨n2, hn2, _, ⟨b2, rfl⟩, ht2⟩ := exists_in_complement K' _ hKW' hdim' (bv 2)
      obtain ⟨n3, hn3, _, ⟨b3, rfl⟩, ht3⟩ := exists_in_complement K' _ hKW' hdim' (bv 4)
      obtain ⟨n4, hn4, _, ⟨b4, rfl⟩, ht4⟩ := exists_in_complement K' _ hKW' hdim' (bv 8)
      have cn0 : ∀ O, n0 O = bv 0 O - j2 b0 O := fun O => by rw [← ht0]; simp
      have n0_0 : n0 0 = 1 := by rw [cn0]; simp [j2, lin11_apply, bv_apply]
      have n0_1 : n0 1 = 0 := by rw [cn0]; simp [j2, lin11_apply, bv_apply]
      have n0_2 : n0 2 = 0 := by rw [cn0]; simp [j2, lin11_apply, bv_apply]
      have n0_3 : n0 3 = -b0 0 := by rw [cn0]; simp [j2, lin11_apply, bv_apply]
      have n0_4 : n0 4 = 0 := by rw [cn0]; simp [j2, lin11_apply, bv_apply]
      have n0_5 : n0 5 = -b0 1 := by rw [cn0]; simp [j2, lin11_apply, bv_apply]
      have n0_6 : n0 6 = -b0 2 := by rw [cn0]; simp [j2, lin11_apply, bv_apply]
      have n0_7 : n0 7 = -b0 3 := by rw [cn0]; simp [j2, lin11_apply, bv_apply]
      have n0_8 : n0 8 = 0 := by rw [cn0]; simp [j2, lin11_apply, bv_apply]
      have n0_9 : n0 9 = -b0 4 := by rw [cn0]; simp [j2, lin11_apply, bv_apply]
      have n0_10 : n0 10 = -b0 5 := by rw [cn0]; simp [j2, lin11_apply, bv_apply]
      have n0_11 : n0 11 = -b0 6 := by rw [cn0]; simp [j2, lin11_apply, bv_apply]
      have n0_12 : n0 12 = -b0 7 := by rw [cn0]; simp [j2, lin11_apply, bv_apply]
      have n0_13 : n0 13 = -b0 8 := by rw [cn0]; simp [j2, lin11_apply, bv_apply]
      have n0_14 : n0 14 = -b0 9 := by rw [cn0]; simp [j2, lin11_apply, bv_apply]
      have n0_15 : n0 15 = -b0 10 := by rw [cn0]; simp [j2, lin11_apply, bv_apply]
      have cn1 : ∀ O, n1 O = bv 1 O - j2 b1 O := fun O => by rw [← ht1]; simp
      have n1_0 : n1 0 = 0 := by rw [cn1]; simp [j2, lin11_apply, bv_apply]
      have n1_1 : n1 1 = 1 := by rw [cn1]; simp [j2, lin11_apply, bv_apply]
      have n1_2 : n1 2 = 0 := by rw [cn1]; simp [j2, lin11_apply, bv_apply]
      have n1_3 : n1 3 = -b1 0 := by rw [cn1]; simp [j2, lin11_apply, bv_apply]
      have n1_4 : n1 4 = 0 := by rw [cn1]; simp [j2, lin11_apply, bv_apply]
      have n1_5 : n1 5 = -b1 1 := by rw [cn1]; simp [j2, lin11_apply, bv_apply]
      have n1_6 : n1 6 = -b1 2 := by rw [cn1]; simp [j2, lin11_apply, bv_apply]
      have n1_7 : n1 7 = -b1 3 := by rw [cn1]; simp [j2, lin11_apply, bv_apply]
      have n1_8 : n1 8 = 0 := by rw [cn1]; simp [j2, lin11_apply, bv_apply]
      have n1_9 : n1 9 = -b1 4 := by rw [cn1]; simp [j2, lin11_apply, bv_apply]
      have n1_10 : n1 10 = -b1 5 := by rw [cn1]; simp [j2, lin11_apply, bv_apply]
      have n1_11 : n1 11 = -b1 6 := by rw [cn1]; simp [j2, lin11_apply, bv_apply]
      have n1_12 : n1 12 = -b1 7 := by rw [cn1]; simp [j2, lin11_apply, bv_apply]
      have n1_13 : n1 13 = -b1 8 := by rw [cn1]; simp [j2, lin11_apply, bv_apply]
      have n1_14 : n1 14 = -b1 9 := by rw [cn1]; simp [j2, lin11_apply, bv_apply]
      have n1_15 : n1 15 = -b1 10 := by rw [cn1]; simp [j2, lin11_apply, bv_apply]
      have cn2 : ∀ O, n2 O = bv 2 O - j2 b2 O := fun O => by rw [← ht2]; simp
      have n2_0 : n2 0 = 0 := by rw [cn2]; simp [j2, lin11_apply, bv_apply]
      have n2_1 : n2 1 = 0 := by rw [cn2]; simp [j2, lin11_apply, bv_apply]
      have n2_2 : n2 2 = 1 := by rw [cn2]; simp [j2, lin11_apply, bv_apply]
      have n2_3 : n2 3 = -b2 0 := by rw [cn2]; simp [j2, lin11_apply, bv_apply]
      have n2_4 : n2 4 = 0 := by rw [cn2]; simp [j2, lin11_apply, bv_apply]
      have n2_5 : n2 5 = -b2 1 := by rw [cn2]; simp [j2, lin11_apply, bv_apply]
      have n2_6 : n2 6 = -b2 2 := by rw [cn2]; simp [j2, lin11_apply, bv_apply]
      have n2_7 : n2 7 = -b2 3 := by rw [cn2]; simp [j2, lin11_apply, bv_apply]
      have n2_8 : n2 8 = 0 := by rw [cn2]; simp [j2, lin11_apply, bv_apply]
      have n2_9 : n2 9 = -b2 4 := by rw [cn2]; simp [j2, lin11_apply, bv_apply]
      have n2_10 : n2 10 = -b2 5 := by rw [cn2]; simp [j2, lin11_apply, bv_apply]
      have n2_11 : n2 11 = -b2 6 := by rw [cn2]; simp [j2, lin11_apply, bv_apply]
      have n2_12 : n2 12 = -b2 7 := by rw [cn2]; simp [j2, lin11_apply, bv_apply]
      have n2_13 : n2 13 = -b2 8 := by rw [cn2]; simp [j2, lin11_apply, bv_apply]
      have n2_14 : n2 14 = -b2 9 := by rw [cn2]; simp [j2, lin11_apply, bv_apply]
      have n2_15 : n2 15 = -b2 10 := by rw [cn2]; simp [j2, lin11_apply, bv_apply]
      have cn3 : ∀ O, n3 O = bv 4 O - j2 b3 O := fun O => by rw [← ht3]; simp
      have n3_0 : n3 0 = 0 := by rw [cn3]; simp [j2, lin11_apply, bv_apply]
      have n3_1 : n3 1 = 0 := by rw [cn3]; simp [j2, lin11_apply, bv_apply]
      have n3_2 : n3 2 = 0 := by rw [cn3]; simp [j2, lin11_apply, bv_apply]
      have n3_3 : n3 3 = -b3 0 := by rw [cn3]; simp [j2, lin11_apply, bv_apply]
      have n3_4 : n3 4 = 1 := by rw [cn3]; simp [j2, lin11_apply, bv_apply]
      have n3_5 : n3 5 = -b3 1 := by rw [cn3]; simp [j2, lin11_apply, bv_apply]
      have n3_6 : n3 6 = -b3 2 := by rw [cn3]; simp [j2, lin11_apply, bv_apply]
      have n3_7 : n3 7 = -b3 3 := by rw [cn3]; simp [j2, lin11_apply, bv_apply]
      have n3_8 : n3 8 = 0 := by rw [cn3]; simp [j2, lin11_apply, bv_apply]
      have n3_9 : n3 9 = -b3 4 := by rw [cn3]; simp [j2, lin11_apply, bv_apply]
      have n3_10 : n3 10 = -b3 5 := by rw [cn3]; simp [j2, lin11_apply, bv_apply]
      have n3_11 : n3 11 = -b3 6 := by rw [cn3]; simp [j2, lin11_apply, bv_apply]
      have n3_12 : n3 12 = -b3 7 := by rw [cn3]; simp [j2, lin11_apply, bv_apply]
      have n3_13 : n3 13 = -b3 8 := by rw [cn3]; simp [j2, lin11_apply, bv_apply]
      have n3_14 : n3 14 = -b3 9 := by rw [cn3]; simp [j2, lin11_apply, bv_apply]
      have n3_15 : n3 15 = -b3 10 := by rw [cn3]; simp [j2, lin11_apply, bv_apply]
      have cn4 : ∀ O, n4 O = bv 8 O - j2 b4 O := fun O => by rw [← ht4]; simp
      have n4_0 : n4 0 = 0 := by rw [cn4]; simp [j2, lin11_apply, bv_apply]
      have n4_1 : n4 1 = 0 := by rw [cn4]; simp [j2, lin11_apply, bv_apply]
      have n4_2 : n4 2 = 0 := by rw [cn4]; simp [j2, lin11_apply, bv_apply]
      have n4_3 : n4 3 = -b4 0 := by rw [cn4]; simp [j2, lin11_apply, bv_apply]
      have n4_4 : n4 4 = 0 := by rw [cn4]; simp [j2, lin11_apply, bv_apply]
      have n4_5 : n4 5 = -b4 1 := by rw [cn4]; simp [j2, lin11_apply, bv_apply]
      have n4_6 : n4 6 = -b4 2 := by rw [cn4]; simp [j2, lin11_apply, bv_apply]
      have n4_7 : n4 7 = -b4 3 := by rw [cn4]; simp [j2, lin11_apply, bv_apply]
      have n4_8 : n4 8 = 1 := by rw [cn4]; simp [j2, lin11_apply, bv_apply]
      have n4_9 : n4 9 = -b4 4 := by rw [cn4]; simp [j2, lin11_apply, bv_apply]
      have n4_10 : n4 10 = -b4 5 := by rw [cn4]; simp [j2, lin11_apply, bv_apply]
      have n4_11 : n4 11 = -b4 6 := by rw [cn4]; simp [j2, lin11_apply, bv_apply]
      have n4_12 : n4 12 = -b4 7 := by rw [cn4]; simp [j2, lin11_apply, bv_apply]
      have n4_13 : n4 13 = -b4 8 := by rw [cn4]; simp [j2, lin11_apply, bv_apply]
      have n4_14 : n4 14 = -b4 9 := by rw [cn4]; simp [j2, lin11_apply, bv_apply]
      have n4_15 : n4 15 = -b4 10 := by rw [cn4]; simp [j2, lin11_apply, bv_apply]
      let ψ' : (Fin 5 → ℂ) →ₗ[ℂ] K' := lin5 (⟨n0, hn0⟩ : K') (⟨n1, hn1⟩ : K') (⟨n2, hn2⟩ : K') (⟨n3, hn3⟩ : K') (⟨n4, hn4⟩ : K')
      let g3 := (g2.flip.comp K'.subtype).comp ψ'
      have hg3 : ∀ c d, g3 c d = (d 0 • k0 + d 1 • k1 + d 2 • k2 + d 3 • k3 + d 4 • k4) *
          (c 0 • n0 + c 1 • n1 + c 2 • n2 + c 3 • n3 + c 4 • n4) := fun _ _ => rfl
      have hle3 : bilinearRank g3 ≤ bilinearRank (g2.flip.comp K'.subtype) :=
        bilinearRank_comp_le _ g3 ψ' LinearMap.id LinearMap.id fun _ _ => rfl
      let V : Fin 11 → A := ![k0 * n0, k1 * n0, k2 * n0, k3 * n0, k4 * n0, k1 * n2, k1 * n3, k1 * n4, k2 * n3, k2 * n4, k3 * n4]
      have hV : ∀ t, V t ∈ Set.range fun p : (Fin 5 → ℂ) × (Fin 5 → ℂ) => g3 p.1 p.2 := by
        intro t
        fin_cases t
        · exact ⟨(Pi.single 0 1, Pi.single 0 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 0 1, Pi.single 1 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 0 1, Pi.single 2 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 0 1, Pi.single 3 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 0 1, Pi.single 4 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 2 1, Pi.single 1 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 3 1, Pi.single 1 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 4 1, Pi.single 1 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 3 1, Pi.single 2 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 4 1, Pi.single 2 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 4 1, Pi.single 3 1), by simp [hg3, V]⟩
      have hli : LinearIndependent ℂ V := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc' : c 0 • (k0 * n0) + c 1 • (k1 * n0) + c 2 • (k2 * n0) + c 3 • (k3 * n0) + c 4 • (k4 * n0) + c 5 • (k1 * n2) + c 6 • (k1 * n3) + c 7 • (k1 * n4) + c 8 • (k2 * n3) + c 9 • (k2 * n4) + c 10 • (k3 * n4) = 0 := by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
          simpa [V, add_assoc] using hc
        have q0 := congrFun hc' 0
        have q1 := congrFun hc' 1
        have q2 := congrFun hc' 2
        have q3 := congrFun hc' 4
        have q4 := congrFun hc' 8
        have q5 := congrFun hc' 3
        have q6 := congrFun hc' 5
        have q7 := congrFun hc' 9
        have q8 := congrFun hc' 6
        have q9 := congrFun hc' 10
        have q10 := congrFun hc' 12
        simp only [StructAlg.add_apply, StructAlg.smul_apply, StructAlg.zero_apply, mul0, mul1, mul2, mul4, mul8, mul3, mul5, mul9, mul6, mul10, mul12] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
        simp only [k0_0, k0_1, k0_2, k0_3, k0_4, k0_5, k0_6, k0_7, k0_8, k0_9, k0_10, k0_11, k0_12, k0_13, k0_14, k0_15, k1_0, k1_1, k1_2, k1_3, k1_4, k1_5, k1_6, k1_7, k1_8, k1_9, k1_10, k1_11, k1_12, k1_13, k1_14, k1_15, k2_0, k2_1, k2_2, k2_3, k2_4, k2_5, k2_6, k2_7, k2_8, k2_9, k2_10, k2_11, k2_12, k2_13, k2_14, k2_15, k3_0, k3_1, k3_2, k3_3, k3_4, k3_5, k3_6, k3_7, k3_8, k3_9, k3_10, k3_11, k3_12, k3_13, k3_14, k3_15, k4_0, k4_1, k4_2, k4_3, k4_4, k4_5, k4_6, k4_7, k4_8, k4_9, k4_10, k4_11, k4_12, k4_13, k4_14, k4_15, n0_0, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n0_10, n0_11, n0_12, n0_13, n0_14, n0_15, n1_0, n1_1, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n1_10, n1_11, n1_12, n1_13, n1_14, n1_15, n2_0, n2_1, n2_2, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n2_10, n2_11, n2_12, n2_13, n2_14, n2_15, n3_0, n3_1, n3_2, n3_3, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n3_10, n3_11, n3_12, n3_13, n3_14, n3_15, n4_0, n4_1, n4_2, n4_3, n4_4, n4_5, n4_6, n4_7, n4_8, n4_9, n4_10, n4_11, n4_12, n4_13, n4_14, n4_15] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9 q10
        have e0 : c 0 = 0 := by linear_combination (1) * q0
        have e1 : c 1 = 0 := by linear_combination (1) * q1
        have e2 : c 2 = 0 := by linear_combination (1) * q2
        have e3 : c 3 = 0 := by linear_combination (1) * q3
        have e4 : c 4 = 0 := by linear_combination (1) * q4
        have e5 : c 5 = 0 := by linear_combination (a0 0 + b0 0) * q0 + (a1 0) * q1 + (a2 0) * q2 + (a3 0) * q3 + (a4 0) * q4 + (1) * q5
        have e6 : c 6 = 0 := by linear_combination (a0 1 + b0 1) * q0 + (a1 1) * q1 + (a2 1) * q2 + (a3 1) * q3 + (a4 1) * q4 + (1) * q6
        have e7 : c 7 = 0 := by linear_combination (a0 4 + b0 4) * q0 + (a1 4) * q1 + (a2 4) * q2 + (a3 4) * q3 + (a4 4) * q4 + (1) * q7
        have e8 : c 8 = 0 := by linear_combination (a0 2 + b0 2) * q0 + (a1 2) * q1 + (a2 2) * q2 + (a3 2) * q3 + (a4 2) * q4 + (1) * q8
        have e9 : c 9 = 0 := by linear_combination (a0 5 + b0 5) * q0 + (a1 5) * q1 + (a2 5) * q2 + (a3 5) * q3 + (a4 5) * q4 + (1) * q9
        have e10 : c 10 = 0 := by linear_combination (a0 7 + b0 7) * q0 + (a1 7) * q1 + (a2 7) * q2 + (a3 7) * q3 + (a4 7) * q4 + (1) * q10
        intro i
        fin_cases i
        · exact e0
        · exact e1
        · exact e2
        · exact e3
        · exact e4
        · exact e5
        · exact e6
        · exact e7
        · exact e8
        · exact e9
        · exact e10
      have hspan : Submodule.span ℂ (Set.range V) ≤
          Submodule.span ℂ (Set.range fun p : (Fin 5 → ℂ) × (Fin 5 → ℂ) => g3 p.1 p.2) := by
        apply Submodule.span_mono
        rintro _ ⟨t, rfl⟩
        exact hV t
      have hD := (Submodule.finrank_mono hspan).trans (finrank_span_values_le_bilinearRank g3)
      rw [finrank_span_eq_card hli, Fintype.card_fin] at hD
      omega)
    rw [hW2dim, bilinearRank_flip] at key2
    omega)
  rw [hWdim] at key
  exact key

theorem main  :
    33 ≤ OpenTanuki.bilinearRank (Catalogue.exteriorProduct 4 ℂ) := by
  exact lowerA

end ExteriorAlgebras.R003524