import Catalogue.ExteriorAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.MoreInstances
import OpenTanuki.Bilinear.UniformSubstitution
import OpenTanuki.Algebra.RadicalRank
import Mathlib.Basic.Complex.Basic

/-! Multiplication in the exterior algebra `Λ(ℂ^n)` has tensor rank at least `2^(n+1)` for `n ≥ 2`.
The base case `R(Λ(ℂ^2)) ≥ 8` is the double substitution with a complement: substitute two first
factors that are independent on the span of `a` and `ab`, which leaves a complement containing a unit
`k₁` and `k₂ = b + …`; then substitute two second factors that are independent on the span of
`k₁⁻¹ k₂` and `ab`; the four remaining products of the complements are linearly independent. For the
step, sending the last generator `e_{n+1}` to `0` is a surjective algebra map
`Λ(ℂ^(n+1)) → Λ(ℂ^n)` whose kernel `e_{n+1} Λ(ℂ^(n+1))` squares to zero and has dimension `2^n`, so
`R(Λ(ℂ^(n+1))) ≥ R(Λ(ℂ^n)) + 2 · 2^n` by the bound for quotients by nilpotent ideals. -/

namespace ExteriorAlgebras.R003604
open OpenTanuki Catalogue Module Finset

namespace Base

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

/-- The integer structure constants of `Λ(ℂ^2)` in the basis `1, a, b, ab`. -/
def table (i j k : Fin 4) : ℤ :=
  if i = 0 ∧ j = k then 1
  else if j = 0 ∧ i = k ∧ i ≠ 0 then 1
  else if i = 1 ∧ j = 2 ∧ k = 3 then 1
  else if i = 2 ∧ j = 1 ∧ k = 3 then -1
  else 0

theorem table_eq : ∀ i j k : Fin 4, ExteriorAlgebras.tensor 2 ℤ i j k = table i j k := by
  decide

theorem tensor_cast (i j k : Fin (2 ^ 2)) :
    ExteriorAlgebras.tensor 2 ℂ i j k = ((ExteriorAlgebras.tensor 2 ℤ i j k : ℤ) : ℂ) := by
  simp only [ExteriorAlgebras.tensor]
  split_ifs <;> simp

theorem tensor_eq (i j k : Fin 4) :
    ExteriorAlgebras.tensor 2 ℂ i j k = ((table i j k : ℤ) : ℂ) := by
  rw [tensor_cast, table_eq]

abbrev A := ExteriorAlgebras 2 ℂ

theorem mul0 (x y : A) : (x * y) 0 = x 0 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 4, ∑ j : Fin 4, ExteriorAlgebras.tensor 2 ℂ i j 0 * x i * y j = _
  simp only [tensor_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, table]
  simp

theorem mul1 (x y : A) : (x * y) 1 = x 0 * y 1 + x 1 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 4, ∑ j : Fin 4, ExteriorAlgebras.tensor 2 ℂ i j 1 * x i * y j = _
  simp only [tensor_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, table]
  simp

theorem mul2 (x y : A) : (x * y) 2 = x 0 * y 2 + x 2 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 4, ∑ j : Fin 4, ExteriorAlgebras.tensor 2 ℂ i j 2 * x i * y j = _
  simp only [tensor_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, table]
  simp

theorem mul3 (x y : A) : (x * y) 3 = x 0 * y 3 + x 3 * y 0 + x 1 * y 2 - x 2 * y 1 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 4, ∑ j : Fin 4, ExteriorAlgebras.tensor 2 ℂ i j 3 * x i * y j = _
  simp only [tensor_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, table]
  simp
  ring

theorem basis_coord (i k : Fin (2 ^ 2)) :
    (ExteriorAlgebras.basis 2 ℂ i : A) k = if i = k then 1 else 0 := by
  simp [ExteriorAlgebras.basis, StructAlg.basis_apply]

/-- The coordinate form `x ↦ x i`. -/
noncomputable def cf (i : Fin 4) : A →ₗ[ℂ] ℂ :=
  (LinearMap.proj i : (Fin 4 → ℂ) →ₗ[ℂ] ℂ) ∘ₗ StructAlg.equivFun.toLinearMap

theorem cf_apply (i : Fin 4) (x : A) : cf i x = x i := rfl

/-- The element of `A` with the given coordinates. -/
def vec (v : Fin 4 → ℂ) : A := v

theorem vec_apply (v : Fin 4 → ℂ) (k : Fin (2 ^ 2)) : vec v k = v k := rfl

theorem sum_coord {ι : Type*} (s : Finset ι) (g : ι → A) (k : Fin (2 ^ 2)) :
    (∑ i ∈ s, g i) k = ∑ i ∈ s, g i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, StructAlg.add_apply, ih]

theorem upper : bilinearRank (exteriorProduct 2 ℂ) ≤ 8 := by
  have h := bilinearRank_le_of_sum (f := exteriorProduct 2 ℂ) (univ : Finset (Fin 8))
    ![cf 0, cf 0 + cf 2, cf 2, cf 0 + cf 1 + cf 2, cf 0, cf 0, cf 3, cf 1]
    ![cf 0, cf 0 - cf 1, cf 1, cf 0, cf 0 - cf 1 - cf 2, cf 3, cf 0, cf 2]
    ![vec ![1, 0, 0, 0], vec ![0, -1, 1, 0], vec ![0, -1, 1, -1], vec ![0, 1, 0, 0],
      vec ![0, 0, -1, 0], vec ![0, 0, 0, 1], vec ![0, 0, 0, 1], vec ![0, 0, 0, 1]] (by
      intro x y
      change x * y = _
      funext k
      rw [sum_coord]
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      fin_cases k
      · simp [mul0, cf_apply, vec_apply]
      · simp [mul1, cf_apply, vec_apply]; ring
      · simp [mul2, cf_apply, vec_apply]; ring
      · simp [mul3, cf_apply, vec_apply]; ring)
  simpa using h

/-- `c • u + d • v` as a linear map of `(c, d)`. -/
noncomputable def pair {V : Type*} [AddCommGroup V] [Module ℂ V] (u v : V) : (Fin 2 → ℂ) →ₗ[ℂ] V :=
  (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ).smulRight u +
    (LinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ).smulRight v

theorem pair_apply {V : Type*} [AddCommGroup V] [Module ℂ V] (u v : V) (c : Fin 2 → ℂ) :
    pair u v c = c 0 • u + c 1 • v := rfl

theorem finrank_A : finrank ℂ A = 4 := finrank_eq_of_basis (ExteriorAlgebras.basis 2 ℂ)

/-- Elements `e_i - w` with `w ∈ W` exist in every complement of a two-dimensional `W`. -/
theorem exists_in_complement (K W : Submodule ℂ A) (hKW : K ⊓ W = ⊥)
    (hW : finrank ℂ W = 2) (hdim : finrank ℂ A ≤ finrank ℂ K + 2) (e : A) :
    ∃ k ∈ K, ∃ w ∈ W, k + w = e := by
  have hsup : K ⊔ W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq K W
    rw [hKW, finrank_bot, hW] at h1
    have h2 := Submodule.finrank_le (K ⊔ W)
    omega
  have he : e ∈ K ⊔ W := hsup ▸ Submodule.mem_top
  exact Submodule.mem_sup.mp he

theorem lower : 8 ≤ bilinearRank (exteriorProduct 2 ℂ) := by
  set f := exteriorProduct 2 ℂ
  have hf : ∀ x y, f x y = x * y := fun _ _ => rfl
  let e3 : A := ExteriorAlgebras.basis 2 ℂ 3
  let jW : (Fin 2 → ℂ) →ₗ[ℂ] A := pair (ExteriorAlgebras.basis 2 ℂ 1) e3
  have hjW : ∀ v k, jW v k = v 0 * (if (1 : Fin (2 ^ 2)) = k then 1 else 0) +
      v 1 * (if (3 : Fin (2 ^ 2)) = k then 1 else 0) := fun v k => by
    simp only [jW, pair_apply, e3, StructAlg.add_apply, StructAlg.smul_apply, basis_coord]
  have hjinj : Function.Injective jW := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have h1 := congrFun hv 1
    have h3 := congrFun hv 3
    change jW v 1 = 0 at h1
    change jW v 3 = 0 at h3
    rw [hjW] at h1 h3
    simp at h1 h3
    funext i
    fin_cases i
    · exact h1
    · exact h3
  have hWdim : finrank ℂ (LinearMap.range jW) = 2 := by
    rw [LinearMap.finrank_range_of_inj hjinj, Module.finrank_fin_fun]
  have hW : ∀ w ∈ LinearMap.range jW, f w = 0 → w = 0 := by
    rintro _ ⟨v, rfl⟩ hv
    have e1 := congrFun (LinearMap.congr_fun hv (ExteriorAlgebras.basis 2 ℂ 0)) 1
    have e3' := congrFun (LinearMap.congr_fun hv (ExteriorAlgebras.basis 2 ℂ 0)) 3
    rw [LinearMap.zero_apply, hf] at e1 e3'
    change (jW v * ExteriorAlgebras.basis 2 ℂ 0) 1 = 0 at e1
    change (jW v * ExteriorAlgebras.basis 2 ℂ 0) 3 = 0 at e3'
    rw [mul1] at e1
    rw [mul3] at e3'
    simp only [basis_coord, hjW] at e1 e3'
    simp at e1 e3'
    have : v = 0 := by
      funext i
      fin_cases i
      · simpa using e1
      · simpa using e3'
    rw [this, map_zero]
  have key := le_bilinearRank_of_complement f (LinearMap.range jW) hW (s := 6) (by
    intro K hKW hdim
    rw [hWdim] at hdim
    obtain ⟨k1, hk1, _, ⟨v1, rfl⟩, hs1⟩ :=
      exists_in_complement K _ hKW hWdim hdim (ExteriorAlgebras.basis 2 ℂ 0)
    obtain ⟨k2, hk2, _, ⟨v2, rfl⟩, hs2⟩ :=
      exists_in_complement K _ hKW hWdim hdim (ExteriorAlgebras.basis 2 ℂ 2)
    have c1 : ∀ k, k1 k = (if (0 : Fin (2 ^ 2)) = k then 1 else 0) - jW v1 k := fun k => by
      rw [← basis_coord, ← hs1]; simp
    have c2 : ∀ k, k2 k = (if (2 : Fin (2 ^ 2)) = k then 1 else 0) - jW v2 k := fun k => by
      rw [← basis_coord, ← hs2]; simp
    set α := v1 0
    set β := v1 1
    set γ := v2 0
    set δ := v2 1
    have k10 : k1 0 = 1 := by rw [c1, hjW]; simp
    have k11 : k1 1 = -α := by rw [c1, hjW]; simp [α]
    have k12 : k1 2 = 0 := by rw [c1, hjW]; simp
    have k13 : k1 3 = -β := by rw [c1, hjW]; simp [β]
    have k20 : k2 0 = 0 := by rw [c2, hjW]; simp
    have k21 : k2 1 = -γ := by rw [c2, hjW]; simp [γ]
    have k22 : k2 2 = 1 := by rw [c2, hjW]; simp
    have k23 : k2 3 = -δ := by rw [c2, hjW]; simp [δ]
    let ψ : (Fin 2 → ℂ) →ₗ[ℂ] K := pair ⟨k1, hk1⟩ ⟨k2, hk2⟩
    let g2 := (f.comp K.subtype).comp ψ
    have hg2 : ∀ c y, g2 c y = (c 0 • k1 + c 1 • k2) * y := fun _ _ => rfl
    have hle2 : bilinearRank g2 ≤ bilinearRank (f.comp K.subtype) :=
      bilinearRank_comp_le _ g2 ψ LinearMap.id LinearMap.id fun _ _ => rfl
    -- the second substitution, on the span of `w = k₁⁻¹ k₂` and `ab`
    let w : A := vec ![0, -γ, 1, α - δ]
    let j2 : (Fin 2 → ℂ) →ₗ[ℂ] A := pair w e3
    have hj2 : ∀ v k, j2 v k = v 0 * w k + v 1 * (if (3 : Fin (2 ^ 2)) = k then 1 else 0) :=
      fun v k => by simp only [j2, pair_apply, e3, StructAlg.add_apply, StructAlg.smul_apply, basis_coord]
    have hw : ∀ k, w k = ![0, -γ, 1, α - δ] k := fun k => rfl
    have hj2inj : Function.Injective j2 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have h2 := congrFun hv 2
      have h3 := congrFun hv 3
      change j2 v 2 = 0 at h2
      change j2 v 3 = 0 at h3
      rw [hj2, hw] at h2 h3
      simp at h2 h3
      rw [h2] at h3
      simp at h3
      funext i
      fin_cases i
      · exact h2
      · exact h3
    have hW2dim : finrank ℂ (LinearMap.range j2) = 2 := by
      rw [LinearMap.finrank_range_of_inj hj2inj, Module.finrank_fin_fun]
    have hW2 : ∀ y ∈ LinearMap.range j2, g2.flip y = 0 → y = 0 := by
      rintro _ ⟨v, rfl⟩ hv
      have e0 : k1 * j2 v = 0 := by
        have h := LinearMap.congr_fun hv (Pi.single 0 1)
        rw [LinearMap.flip_apply, LinearMap.zero_apply, hg2] at h
        simpa using h
      have e2 := congrFun e0 2
      have e3' := congrFun e0 3
      change (k1 * j2 v) 2 = 0 at e2
      change (k1 * j2 v) 3 = 0 at e3'
      rw [mul2] at e2
      rw [mul3] at e3'
      rw [k10, k12] at e2
      rw [k10, k11, k12, k13] at e3'
      simp only [hj2, hw] at e2 e3'
      simp at e2 e3'
      rw [e2] at e3'
      simp at e3'
      have : v = 0 := by
        funext i
        fin_cases i
        · exact e2
        · exact e3'
      rw [this, map_zero]
    have key2 := le_bilinearRank_of_complement g2.flip (LinearMap.range j2) hW2 (s := 4) (by
      intro K' hKW' hdim'
      rw [hW2dim] at hdim'
      obtain ⟨m1, hm1, _, ⟨u1, rfl⟩, ht1⟩ :=
        exists_in_complement K' _ hKW' hW2dim hdim' (ExteriorAlgebras.basis 2 ℂ 0)
      obtain ⟨m2, hm2, _, ⟨u2, rfl⟩, ht2⟩ :=
        exists_in_complement K' _ hKW' hW2dim hdim' (ExteriorAlgebras.basis 2 ℂ 1)
      have d1 : ∀ k, m1 k = (if (0 : Fin (2 ^ 2)) = k then 1 else 0) - j2 u1 k := fun k => by
        rw [← basis_coord, ← ht1]; simp
      have d2 : ∀ k, m2 k = (if (1 : Fin (2 ^ 2)) = k then 1 else 0) - j2 u2 k := fun k => by
        rw [← basis_coord, ← ht2]; simp
      have m10 : m1 0 = 1 := by rw [d1, hj2, hw]; simp
      have m11 : m1 1 = u1 0 * γ := by rw [d1, hj2, hw]; simp
      have m12 : m1 2 = -u1 0 := by rw [d1, hj2, hw]; simp
      have m13 : m1 3 = -(u1 0 * (α - δ)) - u1 1 := by rw [d1, hj2, hw]; simp; ring
      have m20 : m2 0 = 0 := by rw [d2, hj2, hw]; simp
      have m21 : m2 1 = 1 + u2 0 * γ := by rw [d2, hj2, hw]; simp
      have m22 : m2 2 = -u2 0 := by rw [d2, hj2, hw]; simp
      have m23 : m2 3 = -(u2 0 * (α - δ)) - u2 1 := by rw [d2, hj2, hw]; simp; ring
      let ψ' : (Fin 2 → ℂ) →ₗ[ℂ] K' := pair ⟨m1, hm1⟩ ⟨m2, hm2⟩
      let g3 := (g2.flip.comp K'.subtype).comp ψ'
      have hg3 : ∀ c d, g3 c d = (d 0 • k1 + d 1 • k2) * (c 0 • m1 + c 1 • m2) := fun _ _ => rfl
      have hle3 : bilinearRank g3 ≤ bilinearRank (g2.flip.comp K'.subtype) :=
        bilinearRank_comp_le _ g3 ψ' LinearMap.id LinearMap.id fun _ _ => rfl
      let V : Fin 4 → A := ![k1 * m1, k1 * m2, k2 * m1, k2 * m2]
      have hV : ∀ t, V t ∈ Set.range fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) => g3 p.1 p.2 := by
        intro t
        fin_cases t
        · exact ⟨(Pi.single 0 1, Pi.single 0 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 1 1, Pi.single 0 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 0 1, Pi.single 1 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 1 1, Pi.single 1 1), by simp [hg3, V]⟩
      have hli : LinearIndependent ℂ V := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc' : c 0 • (k1 * m1) + c 1 • (k1 * m2) + c 2 • (k2 * m1) + c 3 • (k2 * m2) = 0 := by
          rw [Fin.sum_univ_four] at hc
          simpa [V] using hc
        have q0 := congrFun hc' 0
        have q1 := congrFun hc' 1
        have q2 := congrFun hc' 2
        have q3 := congrFun hc' 3
        simp only [StructAlg.add_apply, StructAlg.smul_apply, StructAlg.zero_apply] at q0 q1 q2 q3
        rw [mul0, mul0, mul0, mul0] at q0
        rw [mul1, mul1, mul1, mul1] at q1
        rw [mul2, mul2, mul2, mul2] at q2
        rw [mul3, mul3, mul3, mul3] at q3
        simp only [k10, k11, k12, k13, k20, k21, k22, k23, m10, m11, m12, m13, m20, m21, m22,
          m23] at q0 q1 q2 q3
        have c0 : c 0 = 0 := by linear_combination q0
        have c1' : c 1 = 0 := by linear_combination q1 + γ * q2 + α * q0
        have c2' : c 2 = 0 := by linear_combination q2 + u1 0 * q0 + u2 0 * c1'
        have c3' : c 3 = 0 := by
          linear_combination -q3 + (-β + δ * u1 0 - u1 1) * q0 + (δ * u2 0 - u2 1) * c1' + (-δ) * c2'
        intro i
        fin_cases i
        · exact c0
        · exact c1'
        · exact c2'
        · exact c3'
      have hspan : Submodule.span ℂ (Set.range V) ≤
          Submodule.span ℂ (Set.range fun p : (Fin 2 → ℂ) × (Fin 2 → ℂ) => g3 p.1 p.2) := by
        apply Submodule.span_mono
        rintro _ ⟨t, rfl⟩
        exact hV t
      have h4 := (Submodule.finrank_mono hspan).trans (finrank_span_values_le_bilinearRank g3)
      rw [finrank_span_eq_card hli, Fintype.card_fin] at h4
      omega)
    rw [hW2dim, bilinearRank_flip] at key2
    omega)
  rw [hWdim] at key
  exact key

end Base

section Drop

variable (n : ℕ)

theorem pow_le_succ : 2 ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n)

/-- A number in `[2^n, 2^(n+1))` has binary digit `n`. -/
theorem testBit_of_ge {a : ℕ} (h1 : 2 ^ n ≤ a) (h2 : a < 2 ^ (n + 1)) : a.testBit n = true := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h1
  have hr : r < 2 ^ n := by rw [pow_succ] at h2; omega
  rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hr]
  rfl

theorem tensor_eq_zero_of_left (a b c : Fin (2 ^ (n + 1))) (hc : (c : ℕ) < 2 ^ n)
    (ha : 2 ^ n ≤ (a : ℕ)) : ExteriorAlgebras.tensor (n + 1) ℂ a b c = 0 := by
  simp only [ExteriorAlgebras.tensor, ite_eq_right_iff]
  rintro ⟨-, h⟩
  exfalso
  have h1 := testBit_of_ge n ha a.2
  have h2 : (c : ℕ).testBit n = false := Nat.testBit_lt_two_pow hc
  rw [← h, Nat.testBit_or, h1] at h2
  simp at h2

theorem tensor_eq_zero_of_right (a b c : Fin (2 ^ (n + 1))) (hc : (c : ℕ) < 2 ^ n)
    (hb : 2 ^ n ≤ (b : ℕ)) : ExteriorAlgebras.tensor (n + 1) ℂ a b c = 0 := by
  simp only [ExteriorAlgebras.tensor, ite_eq_right_iff]
  rintro ⟨-, h⟩
  exfalso
  have h1 := testBit_of_ge n hb b.2
  have h2 : (c : ℕ).testBit n = false := Nat.testBit_lt_two_pow hc
  rw [← h, Nat.testBit_or, h1] at h2
  simp at h2

theorem card_filter_succ (a b : ℕ) (ha : a < 2 ^ n) :
    (univ.filter fun st : Fin n × Fin n => st.2 < st.1 ∧ a.testBit st.1 ∧ b.testBit st.2).card =
    (univ.filter fun st : Fin (n + 1) × Fin (n + 1) =>
      st.2 < st.1 ∧ a.testBit st.1 ∧ b.testBit st.2).card := by
  refine Finset.card_bij (fun st _ => (st.1.castSucc, st.2.castSucc)) ?_ ?_ ?_
  · intro st hst
    simp only [mem_filter, mem_univ, true_and] at hst ⊢
    simpa only [Fin.castSucc_lt_castSucc_iff, Fin.val_castSucc] using hst
  · intro s1 _ s2 _ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (Fin.castSucc_injective _ h.1) (Fin.castSucc_injective _ h.2)
  · intro st hst
    simp only [mem_filter, mem_univ, true_and] at hst
    obtain ⟨hlt, h1, h2⟩ := hst
    have hn1 : (st.1 : ℕ) < n := by
      by_contra hc
      replace hc := Nat.le_of_not_lt hc
      have := Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by norm_num) hc))
      rw [this] at h1
      exact Bool.false_ne_true h1
    have hn2 : (st.2 : ℕ) < n := lt_trans (Fin.lt_def.mp hlt) hn1
    refine ⟨(⟨st.1, hn1⟩, ⟨st.2, hn2⟩), ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      exact ⟨Fin.lt_def.mpr (Fin.lt_def.mp hlt), h1, h2⟩
    · ext <;> simp

theorem tensor_castLE (a b c : Fin (2 ^ n)) :
    ExteriorAlgebras.tensor (n + 1) ℂ (Fin.castLE (pow_le_succ n) a) (Fin.castLE (pow_le_succ n) b)
      (Fin.castLE (pow_le_succ n) c) = ExteriorAlgebras.tensor n ℂ a b c := by
  simp only [ExteriorAlgebras.tensor, Fin.val_castLE]
  rw [card_filter_succ n a b a.2]

/-- Dropping the last generator: the coordinates of index below `2^n`. -/
noncomputable def dropL : ExteriorAlgebras (n + 1) ℂ →ₗ[ℂ] ExteriorAlgebras n ℂ where
  toFun x := fun a => x (Fin.castLE (pow_le_succ n) a)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem dropL_apply (x : ExteriorAlgebras (n + 1) ℂ) (a : Fin (2 ^ n)) :
    dropL n x a = x (Fin.castLE (pow_le_succ n) a) := rfl

theorem not_mem_range {a : Fin (2 ^ (n + 1))} (ha : a ∉ Set.range (Fin.castLE (pow_le_succ n))) :
    2 ^ n ≤ (a : ℕ) := by
  by_contra h
  replace h := Nat.lt_of_not_le h
  exact ha ⟨⟨a, h⟩, Fin.ext (by simp)⟩

theorem dropL_mul (x y : ExteriorAlgebras (n + 1) ℂ) : dropL n (x * y) = dropL n x * dropL n y := by
  refine StructAlg.ext fun c => ?_
  rw [dropL_apply, StructAlg.mul_apply, StructAlg.mul_apply]
  symm
  refine Fintype.sum_of_injective (Fin.castLE (pow_le_succ n)) (Fin.castLE_injective _) _ _ ?_ ?_
  · intro a ha
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [tensor_eq_zero_of_left n a b _ (by simp) (not_mem_range n ha), zero_mul, zero_mul]
  · intro a
    refine Fintype.sum_of_injective (Fin.castLE (pow_le_succ n)) (Fin.castLE_injective _) _ _ ?_ ?_
    · intro b hb
      rw [tensor_eq_zero_of_right n _ b _ (by simp) (not_mem_range n hb), zero_mul, zero_mul]
    · intro b
      rw [tensor_castLE, dropL_apply, dropL_apply]

theorem dropL_one : dropL n 1 = 1 := by
  refine StructAlg.ext fun a => ?_
  change (StructAlg.basis ⟨0, Nat.two_pow_pos _⟩ : ExteriorAlgebras (n + 1) ℂ)
      (Fin.castLE (pow_le_succ n) a) = (StructAlg.basis ⟨0, Nat.two_pow_pos _⟩ : ExteriorAlgebras n ℂ) a
  rw [StructAlg.basis_apply, StructAlg.basis_apply]
  simp [Fin.ext_iff]

/-- The algebra map `Λ(ℂ^(n+1)) → Λ(ℂ^n)` that sends the last generator to `0`. -/
noncomputable def drop : ExteriorAlgebras (n + 1) ℂ →ₐ[ℂ] ExteriorAlgebras n ℂ :=
  AlgHom.ofLinearMap (dropL n) (dropL_one n) (dropL_mul n)

theorem drop_apply (x : ExteriorAlgebras (n + 1) ℂ) : drop n x = dropL n x := rfl

/-- The element with the coordinates of `z` below `2^n` and `0` above. -/
def liftE (z : ExteriorAlgebras n ℂ) : ExteriorAlgebras (n + 1) ℂ :=
  fun a => if h : (a : ℕ) < 2 ^ n then z ⟨a, h⟩ else 0

theorem drop_surjective : Function.Surjective (drop n) := by
  intro z
  refine ⟨liftE n z, ?_⟩
  refine StructAlg.ext fun a => ?_
  rw [drop_apply, dropL_apply]
  simp [liftE]

theorem mem_ker {x : ExteriorAlgebras (n + 1) ℂ} (hx : x ∈ RingHom.ker (drop n))
    (a : Fin (2 ^ (n + 1))) (ha : (a : ℕ) < 2 ^ n) : x a = 0 := by
  rw [RingHom.mem_ker] at hx
  have := congrFun (show dropL n x = 0 from hx) ⟨a, ha⟩
  rw [dropL_apply] at this
  have e : Fin.castLE (pow_le_succ n) ⟨a, ha⟩ = a := Fin.ext rfl
  rw [e] at this
  exact this

theorem ker_sq : RingHom.ker (drop n) * RingHom.ker (drop n) = ⊥ := by
  refine le_bot_iff.mp (Ideal.mul_le.mpr fun x hx y hy => ?_)
  rw [Ideal.mem_bot]
  refine StructAlg.ext fun c => ?_
  rw [StructAlg.mul_apply, StructAlg.zero_apply]
  refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
  by_cases ha : (a : ℕ) < 2 ^ n
  · rw [mem_ker n hx a ha]; ring
  by_cases hb : (b : ℕ) < 2 ^ n
  · rw [mem_ker n hy b hb]; ring
  replace ha := Nat.le_of_not_lt ha
  replace hb := Nat.le_of_not_lt hb
  have h0 : ExteriorAlgebras.tensor (n + 1) ℂ a b c = 0 := by
    simp only [ExteriorAlgebras.tensor, ite_eq_right_iff]
    rintro ⟨h, -⟩
    exfalso
    have h1 := testBit_of_ge n ha a.2
    have h2 := testBit_of_ge n hb b.2
    have h3 : ((a : ℕ) &&& (b : ℕ)).testBit n = true := by rw [Nat.testBit_and, h1, h2]; rfl
    rw [h, Nat.zero_testBit] at h3
    exact Bool.false_ne_true h3
  rw [h0]; ring

theorem finrank_ext (m : ℕ) : finrank ℂ (ExteriorAlgebras m ℂ) = 2 ^ m := by
  rw [Module.finrank_eq_card_basis (ExteriorAlgebras.basis m ℂ), Fintype.card_fin]

/-- `R(Λ(ℂ^(n+1))) ≥ R(Λ(ℂ^n)) + 2^(n+1)`: the last generator spans a square-zero ideal of
dimension `2^n` with quotient `Λ(ℂ^n)`. -/
theorem step : algebraRank ℂ (ExteriorAlgebras n ℂ) + 2 * 2 ^ n ≤
    algebraRank ℂ (ExteriorAlgebras (n + 1) ℂ) := by
  let I := RingHom.ker (drop n)
  have hnil : IsNilpotent I := ⟨2, by
    have h2 : I ^ 2 = I * I := by
      rw [Submodule.pow_succ, Submodule.pow_one]
    rw [h2]
    exact ker_sq n⟩
  have h1 := algebraRank_quotient_add_two_finrank_le ℂ I hnil
  let e := Ideal.quotientKerAlgEquivOfSurjective (drop_surjective n)
  have h2 : algebraRank ℂ (ExteriorAlgebras n ℂ) =
      algebraRank ℂ (ExteriorAlgebras (n + 1) ℂ ⧸ I) :=
    algebraRank_congr e.toLinearEquiv (map_mul e)
  have hI : finrank ℂ (I.restrictScalars ℂ) = 2 ^ n := by
    have hrn := LinearMap.finrank_range_add_finrank_ker (drop n).toLinearMap
    have hr : LinearMap.range (drop n).toLinearMap = ⊤ :=
      LinearMap.range_eq_top.mpr (drop_surjective n)
    have hk : LinearMap.ker (drop n).toLinearMap = I.restrictScalars ℂ := by
      ext x
      simp [I, RingHom.mem_ker]
    rw [hr, finrank_top, hk, finrank_ext, finrank_ext] at hrn
    have : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega
  omega

end Drop

theorem lower_all (n : ℕ) (hn : 2 ≤ n) : 2 ^ (n + 1) ≤ algebraRank ℂ (ExteriorAlgebras n ℂ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h : 8 ≤ bilinearRank (exteriorProduct 2 ℂ) := Base.lower
    exact h
  | succ k hk ih =>
    have hs := step k
    have e1 : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    have e2 : 2 ^ (k + 1 + 1) = 4 * 2 ^ k := by ring
    omega

theorem main (n : ℕ) (h_n : 3 ≤ n) :
    (2 ^ (n + 1)) ≤ OpenTanuki.bilinearRank (Catalogue.exteriorProduct n ℂ) := by
  exact lower_all n (by omega)

end ExteriorAlgebras.R003604