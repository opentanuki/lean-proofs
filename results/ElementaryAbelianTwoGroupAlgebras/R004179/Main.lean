import Catalogue.ElementaryAbelian2GroupAlgebras
import Catalogue.ExteriorAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.UniformSubstitution
import Mathlib.FieldTheory.Finite.Basic

/-! Over a field with two elements, multiplication in the group algebra of `C_2 × C_2` has tensor
rank `8`. In characteristic `2` the elements `a := 1 + g₁` and `b := 1 + g₂` satisfy
`a^2 = b^2 = 0` and `ab = ba`, so the group algebra is isomorphic to the exterior algebra on two
generators, where `ba = -ab = ab`. Over every field the exterior algebra `Λ(F^2)` has rank `8`:
eight products suffice, and substituting first factors on a complement of the span of `a` and
`ab`, then second factors on a complement of the span of `k₁⁻¹ k₂` and `ab`, leaves four
linearly independent values, so the rank is at least `2 + 2 + 4`. -/

namespace ElementaryAbelianTwoGroupAlgebras.R004179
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

section Exterior

variable {F : Type*} [Field F]


/-- The integer structure constants of `Λ(F^2)` in the basis `1, a, b, ab`. -/
def table (i j k : Fin 4) : ℤ :=
  if i = 0 ∧ j = k then 1
  else if j = 0 ∧ i = k ∧ i ≠ 0 then 1
  else if i = 1 ∧ j = 2 ∧ k = 3 then 1
  else if i = 2 ∧ j = 1 ∧ k = 3 then -1
  else 0

theorem table_eq : ∀ i j k : Fin 4, ExteriorAlgebras.tensor 2 ℤ i j k = table i j k := by
  decide

theorem tensor_cast (i j k : Fin (2 ^ 2)) :
    ExteriorAlgebras.tensor 2 F i j k = ((ExteriorAlgebras.tensor 2 ℤ i j k : ℤ) : F) := by
  simp only [ExteriorAlgebras.tensor]
  split_ifs <;> simp

theorem tensor_eq (i j k : Fin 4) :
    ExteriorAlgebras.tensor 2 F i j k = ((table i j k : ℤ) : F) := by
  rw [tensor_cast, table_eq]

abbrev A (F : Type*) [Field F] : Type _ := ExteriorAlgebras 2 F

theorem mul0 (x y : (A F)) : (x * y) 0 = x 0 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 4, ∑ j : Fin 4, ExteriorAlgebras.tensor 2 F i j 0 * x i * y j = _
  simp only [tensor_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, table]
  simp

theorem mul1 (x y : (A F)) : (x * y) 1 = x 0 * y 1 + x 1 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 4, ∑ j : Fin 4, ExteriorAlgebras.tensor 2 F i j 1 * x i * y j = _
  simp only [tensor_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, table]
  simp

theorem mul2 (x y : (A F)) : (x * y) 2 = x 0 * y 2 + x 2 * y 0 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 4, ∑ j : Fin 4, ExteriorAlgebras.tensor 2 F i j 2 * x i * y j = _
  simp only [tensor_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, table]
  simp

theorem mul3 (x y : (A F)) : (x * y) 3 = x 0 * y 3 + x 3 * y 0 + x 1 * y 2 - x 2 * y 1 := by
  rw [StructAlg.mul_apply]
  change ∑ i : Fin 4, ∑ j : Fin 4, ExteriorAlgebras.tensor 2 F i j 3 * x i * y j = _
  simp only [tensor_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, table]
  simp
  ring

theorem basis_coord (i k : Fin (2 ^ 2)) :
    (ExteriorAlgebras.basis 2 F i : (A F)) k = if i = k then 1 else 0 := by
  simp [ExteriorAlgebras.basis, StructAlg.basis_apply]

/-- The coordinate form `x ↦ x i`. -/
noncomputable def cf (i : Fin 4) : (A F) →ₗ[F] F :=
  (LinearMap.proj i : (Fin 4 → F) →ₗ[F] F) ∘ₗ StructAlg.equivFun.toLinearMap

theorem cf_apply (i : Fin 4) (x : (A F)) : cf i x = x i := rfl

/-- The element of `(A F)` with the given coordinates. -/
def vec (v : Fin 4 → F) : (A F) := v

theorem vec_apply (v : Fin 4 → F) (k : Fin (2 ^ 2)) : vec v k = v k := rfl

theorem sum_coord {ι : Type*} (s : Finset ι) (g : ι → (A F)) (k : Fin (2 ^ 2)) :
    (∑ i ∈ s, g i) k = ∑ i ∈ s, g i k := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, StructAlg.add_apply, ih]

theorem upper : bilinearRank (exteriorProduct 2 F) ≤ 8 := by
  have h := bilinearRank_le_of_sum (f := exteriorProduct 2 F) (univ : Finset (Fin 8))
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
noncomputable def pair {V : Type*} [AddCommGroup V] [Module F V] (u v : V) : (Fin 2 → F) →ₗ[F] V :=
  (LinearMap.proj (0 : Fin 2) : (Fin 2 → F) →ₗ[F] F).smulRight u +
    (LinearMap.proj (1 : Fin 2) : (Fin 2 → F) →ₗ[F] F).smulRight v

theorem pair_apply {V : Type*} [AddCommGroup V] [Module F V] (u v : V) (c : Fin 2 → F) :
    pair u v c = c 0 • u + c 1 • v := rfl

theorem finrank_A : finrank F (A F) = 4 := finrank_eq_of_basis (ExteriorAlgebras.basis 2 F)

/-- Elements `e_i - w` with `w ∈ W` exist in every complement of a two-dimensional `W`. -/
theorem exists_in_complement (K W : Submodule F (A F)) (hKW : K ⊓ W = ⊥)
    (hW : finrank F W = 2) (hdim : finrank F (A F) ≤ finrank F K + 2) (e : (A F)) :
    ∃ k ∈ K, ∃ w ∈ W, k + w = e := by
  have hsup : K ⊔ W = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq K W
    rw [hKW, finrank_bot, hW] at h1
    have h2 := Submodule.finrank_le (K ⊔ W)
    omega
  have he : e ∈ K ⊔ W := hsup ▸ Submodule.mem_top
  exact Submodule.mem_sup.mp he

theorem lower : 8 ≤ bilinearRank (exteriorProduct 2 F) := by
  set f := exteriorProduct 2 F
  have hf : ∀ x y, f x y = x * y := fun _ _ => rfl
  let e3 : (A F) := ExteriorAlgebras.basis 2 F 3
  let jW : (Fin 2 → F) →ₗ[F] (A F) := pair (ExteriorAlgebras.basis 2 F 1) e3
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
  have hWdim : finrank F (LinearMap.range jW) = 2 := by
    rw [LinearMap.finrank_range_of_inj hjinj, Module.finrank_fin_fun]
  have hW : ∀ w ∈ LinearMap.range jW, f w = 0 → w = 0 := by
    rintro _ ⟨v, rfl⟩ hv
    have e1 := congrFun (LinearMap.congr_fun hv (ExteriorAlgebras.basis 2 F 0)) 1
    have e3' := congrFun (LinearMap.congr_fun hv (ExteriorAlgebras.basis 2 F 0)) 3
    rw [LinearMap.zero_apply, hf] at e1 e3'
    change (jW v * ExteriorAlgebras.basis 2 F 0) 1 = 0 at e1
    change (jW v * ExteriorAlgebras.basis 2 F 0) 3 = 0 at e3'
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
      exists_in_complement K _ hKW hWdim hdim (ExteriorAlgebras.basis 2 F 0)
    obtain ⟨k2, hk2, _, ⟨v2, rfl⟩, hs2⟩ :=
      exists_in_complement K _ hKW hWdim hdim (ExteriorAlgebras.basis 2 F 2)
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
    let ψ : (Fin 2 → F) →ₗ[F] K := pair ⟨k1, hk1⟩ ⟨k2, hk2⟩
    let g2 := (f.comp K.subtype).comp ψ
    have hg2 : ∀ c y, g2 c y = (c 0 • k1 + c 1 • k2) * y := fun _ _ => rfl
    have hle2 : bilinearRank g2 ≤ bilinearRank (f.comp K.subtype) :=
      bilinearRank_comp_le _ g2 ψ LinearMap.id LinearMap.id fun _ _ => rfl
    -- the second substitution, on the span of `w = k₁⁻¹ k₂` and `ab`
    let w : (A F) := vec ![0, -γ, 1, α - δ]
    let j2 : (Fin 2 → F) →ₗ[F] (A F) := pair w e3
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
    have hW2dim : finrank F (LinearMap.range j2) = 2 := by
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
        exists_in_complement K' _ hKW' hW2dim hdim' (ExteriorAlgebras.basis 2 F 0)
      obtain ⟨m2, hm2, _, ⟨u2, rfl⟩, ht2⟩ :=
        exists_in_complement K' _ hKW' hW2dim hdim' (ExteriorAlgebras.basis 2 F 1)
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
      let ψ' : (Fin 2 → F) →ₗ[F] K' := pair ⟨m1, hm1⟩ ⟨m2, hm2⟩
      let g3 := (g2.flip.comp K'.subtype).comp ψ'
      have hg3 : ∀ c d, g3 c d = (d 0 • k1 + d 1 • k2) * (c 0 • m1 + c 1 • m2) := fun _ _ => rfl
      have hle3 : bilinearRank g3 ≤ bilinearRank (g2.flip.comp K'.subtype) :=
        bilinearRank_comp_le _ g3 ψ' LinearMap.id LinearMap.id fun _ _ => rfl
      let V : Fin 4 → (A F) := ![k1 * m1, k1 * m2, k2 * m1, k2 * m2]
      have hV : ∀ t, V t ∈ Set.range fun p : (Fin 2 → F) × (Fin 2 → F) => g3 p.1 p.2 := by
        intro t
        fin_cases t
        · exact ⟨(Pi.single 0 1, Pi.single 0 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 1 1, Pi.single 0 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 0 1, Pi.single 1 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 1 1, Pi.single 1 1), by simp [hg3, V]⟩
      have hli : LinearIndependent F V := by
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
      have hspan : Submodule.span F (Set.range V) ≤
          Submodule.span F (Set.range fun p : (Fin 2 → F) × (Fin 2 → F) => g3 p.1 p.2) := by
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

end Exterior


section Dyadic

variable (R : Type) [Field R]

/-- The table of `i ⊕ k` for `i, k < 4`. -/
def X : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]]

theorem dtable_eq : ∀ i j k : Fin 4,
    (Tensor.dyadicConvolution 2 : Tensor (2 ^ 2) (2 ^ 2) (2 ^ 2) ℤ) i j k =
      if j = X i k then 1 else 0 := by
  decide

theorem dcast (i j k : Fin (2 ^ 2)) :
    (Tensor.dyadicConvolution 2 : Tensor (2 ^ 2) (2 ^ 2) (2 ^ 2) R) i j k =
      (((Tensor.dyadicConvolution 2 : Tensor (2 ^ 2) (2 ^ 2) (2 ^ 2) ℤ) i j k : ℤ) : R) := by
  simp only [Tensor.dyadicConvolution]
  split_ifs <;> simp

/-- The integer table of dyadic convolution for indices below `4`. -/
def dtable (i j k : Fin 4) : ℤ := if j = X i k then 1 else 0

theorem dtable_eq' : ∀ i j k : Fin 4,
    (Tensor.dyadicConvolution 2 : Tensor (2 ^ 2) (2 ^ 2) (2 ^ 2) ℤ) i j k = dtable i j k := by
  decide

theorem dten (i j k : Fin 4) :
    (Tensor.dyadicConvolution 2 : Tensor (2 ^ 2) (2 ^ 2) (2 ^ 2) R) i j k = ((dtable i j k : ℤ) : R) := by
  rw [dcast, dtable_eq']

theorem deval0 (x y : Fin (2 ^ 2) → R) :
    (Tensor.dyadicConvolution 2 : Tensor (2 ^ 2) (2 ^ 2) (2 ^ 2) R).eval x y 0 =
      x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3 := by
  simp only [Tensor.eval]
  change ∑ i : Fin 4, ∑ j : Fin 4,
    (Tensor.dyadicConvolution 2 : Tensor (2 ^ 2) (2 ^ 2) (2 ^ 2) R) i j 0 * x i * y j = _
  simp only [Fin.sum_univ_four, dten, dtable, X]
  simp

theorem deval1 (x y : Fin (2 ^ 2) → R) :
    (Tensor.dyadicConvolution 2 : Tensor (2 ^ 2) (2 ^ 2) (2 ^ 2) R).eval x y 1 =
      x 0 * y 1 + x 1 * y 0 + x 2 * y 3 + x 3 * y 2 := by
  simp only [Tensor.eval]
  change ∑ i : Fin 4, ∑ j : Fin 4,
    (Tensor.dyadicConvolution 2 : Tensor (2 ^ 2) (2 ^ 2) (2 ^ 2) R) i j 1 * x i * y j = _
  simp only [Fin.sum_univ_four, dten, dtable, X]
  simp

theorem deval2 (x y : Fin (2 ^ 2) → R) :
    (Tensor.dyadicConvolution 2 : Tensor (2 ^ 2) (2 ^ 2) (2 ^ 2) R).eval x y 2 =
      x 0 * y 2 + x 1 * y 3 + x 2 * y 0 + x 3 * y 1 := by
  simp only [Tensor.eval]
  change ∑ i : Fin 4, ∑ j : Fin 4,
    (Tensor.dyadicConvolution 2 : Tensor (2 ^ 2) (2 ^ 2) (2 ^ 2) R) i j 2 * x i * y j = _
  simp only [Fin.sum_univ_four, dten, dtable, X]
  simp

theorem deval3 (x y : Fin (2 ^ 2) → R) :
    (Tensor.dyadicConvolution 2 : Tensor (2 ^ 2) (2 ^ 2) (2 ^ 2) R).eval x y 3 =
      x 0 * y 3 + x 1 * y 2 + x 2 * y 1 + x 3 * y 0 := by
  simp only [Tensor.eval]
  change ∑ i : Fin 4, ∑ j : Fin 4,
    (Tensor.dyadicConvolution 2 : Tensor (2 ^ 2) (2 ^ 2) (2 ^ 2) R) i j 3 * x i * y j = _
  simp only [Fin.sum_univ_four, dten, dtable, X]
  simp

/-- The element of `Λ(R^2)` with coordinates `v`. -/
def vecD (v : Fin 4 → R) : Fin (2 ^ 2) → R := v

omit [Field R] in
theorem vecD_apply (v : Fin 4 → R) (k : Fin (2 ^ 2)) : vecD R v k = v k := rfl

/-- Coordinates in the basis `1, a, b, ab` of the group algebra, with `a = 1 + g₁`, `b = 1 + g₂`. -/
def nu : (Fin (2 ^ 2) → R) ≃ₗ[R] ExteriorAlgebras 2 R where
  toFun x := vec ![x 0 + x 1 + x 2 + x 3, x 1 + x 3, x 2 + x 3, x 3]
  invFun p := vecD R ![p 0 - p 1 - p 2 + p 3, p 1 - p 3, p 2 - p 3, p 3]
  map_add' x y := by
    funext k
    fin_cases k
    all_goals simp [vec_apply]
    all_goals ring
  map_smul' c x := by
    funext k
    fin_cases k
    all_goals simp [vec_apply]
    all_goals ring
  left_inv x := by
    funext k
    fin_cases k
    all_goals simp [vec_apply, vecD_apply]
    all_goals ring
  right_inv p := by
    funext k
    fin_cases k
    all_goals simp [vec_apply, vecD_apply]
    all_goals ring

theorem nu0 (x : Fin (2 ^ 2) → R) : nu R x 0 = x 0 + x 1 + x 2 + x 3 := rfl
theorem nu1 (x : Fin (2 ^ 2) → R) : nu R x 1 = x 1 + x 3 := rfl
theorem nu2 (x : Fin (2 ^ 2) → R) : nu R x 2 = x 2 + x 3 := rfl
theorem nu3 (x : Fin (2 ^ 2) → R) : nu R x 3 = x 3 := rfl

theorem nu_mul (h2 : (2 : R) = 0) (x y : Fin (2 ^ 2) → R) :
    exteriorProduct 2 R (nu R x) (nu R y) =
      nu R (tensorBilin (Tensor.dyadicConvolution 2 : Tensor (2 ^ 2) (2 ^ 2) (2 ^ 2) R) x y) := by
  change nu R x * nu R y = nu R ((Tensor.dyadicConvolution 2 : Tensor (2 ^ 2) (2 ^ 2) (2 ^ 2) R).eval x y)
  funext k
  fin_cases k
  · change (nu R x * nu R y) 0 = nu R _ 0
    rw [mul0, nu0, nu0, nu0, deval0, deval1, deval2, deval3]
    ring
  · change (nu R x * nu R y) 1 = nu R _ 1
    rw [mul1, nu0, nu0, nu1, nu1, nu1, deval1, deval3]
    linear_combination (x 1 * y 1 + x 1 * y 3 + x 3 * y 1 + x 3 * y 3) * h2
  · change (nu R x * nu R y) 2 = nu R _ 2
    rw [mul2, nu0, nu0, nu2, nu2, nu2, deval2, deval3]
    linear_combination (x 2 * y 2 + x 2 * y 3 + x 3 * y 2 + x 3 * y 3) * h2
  · change (nu R x * nu R y) 3 = nu R _ 3
    rw [mul3, nu0, nu0, nu1, nu1, nu2, nu2, nu3, nu3, nu3, deval3]
    linear_combination (x 1 * y 3 - x 2 * y 1 + x 3 * y 2 + x 3 * y 3) * h2

theorem dyadic_eq :
    bilinearRank (dyadicConvolution 2 R) =
      bilinearRank (tensorBilin (Tensor.dyadicConvolution 2 : Tensor (2 ^ 2) (2 ^ 2) (2 ^ 2) R)) := by
  rw [bilinearRank_eq (ElementaryAbelian2GroupAlgebras.basis 2 R)
    (ElementaryAbelian2GroupAlgebras.basis 2 R) (ElementaryAbelian2GroupAlgebras.basis 2 R),
    bilinearRank_eq (Pi.basisFun R _) (Pi.basisFun R _) (Pi.basisFun R _), bilinearTensor_tensorBilin]
  change tensorRank (structureTensor (ElementaryAbelian2GroupAlgebras.basis 2 R)) = _
  rw [ElementaryAbelian2GroupAlgebras.structureTensor_basis]

end Dyadic

theorem main (R : Type) [Field R] [Fintype R] (hcard : Fintype.card R = 2) :
    OpenTanuki.bilinearRank (Catalogue.dyadicConvolution 2 R) = 8 := by
  have h2 : (2 : R) = 0 := by
    have h := FiniteField.cast_card_eq_zero R
    rw [hcard] at h
    exact_mod_cast h
  rw [dyadic_eq, ← bilinearRank_congr _ (exteriorProduct 2 R) (nu R) (nu R) (nu R) (nu_mul R h2)]
  exact le_antisymm upper lower

end ElementaryAbelianTwoGroupAlgebras.R004179