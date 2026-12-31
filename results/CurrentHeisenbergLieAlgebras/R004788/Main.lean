import Catalogue.CurrentHeisenbergLieAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.UniformSubstitution
import Mathlib.Basic.Complex.Basic

/-! The bracket of `𝔥_3 ⊗ F[t]/(t^2)` over the complex numbers has tensor rank `6`. Its nonzero
brackets of basis elements are `[x, y] = z`, `[x, y t] = [x t, y] = z t` and their negatives, six
products in all. For the lower bound, substitute two first factors of a decomposition whose
restrictions to the span `W` of `x t` and `y t` are independent: the first argument is restricted
to a complement `K` of `W`, which contains `x - w₁` and `y - w₂` with `w₁, w₂ ∈ W`. Their brackets
with `a x + b y + c x t + d y t` determine `a, b, c, d`, so the restriction still has rank at
least `4`. -/

namespace CurrentHeisenbergLieAlgebras.R004788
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

/-- The integer structure constants of `𝔥_3 ⊗ F[t]/(t^2)` in the basis
`x, y, z, x t, y t, z t`. -/
def table (i j k : Fin 6) : ℤ :=
  if i = 0 ∧ j = 1 ∧ k = 2 then 1
  else if i = 1 ∧ j = 0 ∧ k = 2 then -1
  else if i = 0 ∧ j = 4 ∧ k = 5 then 1
  else if i = 4 ∧ j = 0 ∧ k = 5 then -1
  else if i = 3 ∧ j = 1 ∧ k = 5 then 1
  else if i = 1 ∧ j = 3 ∧ k = 5 then -1
  else 0

theorem table_eq : ∀ i j k : Fin 6, CurrentHeisenbergLieAlgebras.tensor 1 ℤ i j k = table i j k := by
  decide

theorem tensor_cast (i j k : Fin 6) :
    CurrentHeisenbergLieAlgebras.tensor 1 ℂ i j k =
      ((CurrentHeisenbergLieAlgebras.tensor 1 ℤ i j k : ℤ) : ℂ) := by
  simp only [CurrentHeisenbergLieAlgebras.tensor, HeisenbergLieAlgebras.tensor]
  split_ifs <;> simp

theorem tensor_eq (i j k : Fin 6) :
    CurrentHeisenbergLieAlgebras.tensor 1 ℂ i j k = ((table i j k : ℤ) : ℂ) := by
  rw [tensor_cast, table_eq]

theorem mul_two (a b : CurrentHeisenbergLieAlgebras 1 ℂ) : (a * b) 2 = a 0 * b 1 - a 1 * b 0 := by
  rw [StructAlg.mul_apply]
  simp only [tensor_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, table]
  simp
  ring

theorem mul_five (a b : CurrentHeisenbergLieAlgebras 1 ℂ) :
    (a * b) 5 = a 0 * b 4 - a 4 * b 0 + a 3 * b 1 - a 1 * b 3 := by
  rw [StructAlg.mul_apply]
  simp only [tensor_eq, Fin.sum_univ_succ, Fin.sum_univ_zero, table]
  simp
  ring

theorem basis_coord (i k : Fin 6) :
    (CurrentHeisenbergLieAlgebras.basis 1 ℂ i : CurrentHeisenbergLieAlgebras 1 ℂ) k =
      if i = k then 1 else 0 := by
  simp [CurrentHeisenbergLieAlgebras.basis, StructAlg.basis_apply]

/-- The span `W` of `x t` and `y t`, as the range of `(c, d) ↦ c x t + d y t`. -/
noncomputable def jW : (Fin 2 → ℂ) →ₗ[ℂ] CurrentHeisenbergLieAlgebras 1 ℂ :=
  StructAlg.equivFun.symm.toLinearMap ∘ₗ LinearMap.pi fun k : Fin 6 =>
    if k = 3 then (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
    else if k = 4 then (LinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) else 0

theorem jW_apply (v : Fin 2 → ℂ) (k : Fin 6) :
    jW v k = if k = 3 then v 0 else if k = 4 then v 1 else 0 := by
  change (LinearMap.pi (fun k : Fin 6 =>
    if k = 3 then (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ)
    else if k = 4 then (LinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) else 0) v) k = _
  rw [LinearMap.pi_apply]
  split_ifs <;> simp

/-- The coordinates `x, y, x t, y t` of the second argument. -/
noncomputable def iY : (Fin 4 → ℂ) →ₗ[ℂ] CurrentHeisenbergLieAlgebras 1 ℂ :=
  StructAlg.equivFun.symm.toLinearMap ∘ₗ LinearMap.pi fun k : Fin 6 =>
    if k = 0 then (LinearMap.proj (0 : Fin 4) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ)
    else if k = 1 then (LinearMap.proj (1 : Fin 4) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ)
    else if k = 3 then (LinearMap.proj (2 : Fin 4) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ)
    else if k = 4 then (LinearMap.proj (3 : Fin 4) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ) else 0

theorem iY_apply (v : Fin 4 → ℂ) (k : Fin 6) :
    iY v k = if k = 0 then v 0 else if k = 1 then v 1 else if k = 3 then v 2
      else if k = 4 then v 3 else 0 := by
  change (LinearMap.pi (fun k : Fin 6 =>
    if k = 0 then (LinearMap.proj (0 : Fin 4) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ)
    else if k = 1 then (LinearMap.proj (1 : Fin 4) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ)
    else if k = 3 then (LinearMap.proj (2 : Fin 4) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ)
    else if k = 4 then (LinearMap.proj (3 : Fin 4) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ) else 0) v) k = _
  rw [LinearMap.pi_apply]
  split_ifs <;> simp

theorem lower : 6 ≤ bilinearRank (currentHeisenbergLieBracket 1 ℂ) := by
  set f := currentHeisenbergLieBracket 1 ℂ
  have hf : ∀ x y, f x y = x * y := fun _ _ => rfl
  have hjinj : Function.Injective jW := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have h3 := congrFun hv 3
    have h4 := congrFun hv 4
    change jW v 3 = 0 at h3
    change jW v 4 = 0 at h4
    rw [jW_apply] at h3 h4
    simp at h3 h4
    funext i
    fin_cases i
    · exact h3
    · exact h4
  have hWdim : finrank ℂ (LinearMap.range jW) = 2 := by
    rw [LinearMap.finrank_range_of_inj hjinj, Module.finrank_fin_fun]
  have hW : ∀ w ∈ LinearMap.range jW, f w = 0 → w = 0 := by
    rintro _ ⟨v, rfl⟩ hv
    have e1 := congrFun (LinearMap.congr_fun hv (CurrentHeisenbergLieAlgebras.basis 1 ℂ 1)) 5
    have e0 := congrFun (LinearMap.congr_fun hv (CurrentHeisenbergLieAlgebras.basis 1 ℂ 0)) 5
    rw [LinearMap.zero_apply, hf, mul_five] at e1 e0
    simp only [basis_coord, jW_apply] at e1 e0
    simp at e1 e0
    have : v = 0 := by
      funext i
      fin_cases i
      · simpa using e1
      · simpa using e0
    rw [this, map_zero]
  have key := le_bilinearRank_of_complement f (LinearMap.range jW) hW (s := 4) (by
    intro K hKW hdim
    rw [hWdim] at hdim
    have hsup : K ⊔ LinearMap.range jW = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have h1 := Submodule.finrank_sup_add_finrank_inf_eq K (LinearMap.range jW)
      rw [hKW, finrank_bot, hWdim] at h1
      have h2 := Submodule.finrank_le (K ⊔ LinearMap.range jW)
      have h3 : finrank ℂ (CurrentHeisenbergLieAlgebras 1 ℂ) = 6 :=
        finrank_eq_of_basis (CurrentHeisenbergLieAlgebras.basis 1 ℂ)
      omega
    have hm0 : CurrentHeisenbergLieAlgebras.basis 1 ℂ 0 ∈ K ⊔ LinearMap.range jW :=
      hsup ▸ Submodule.mem_top
    have hm1 : CurrentHeisenbergLieAlgebras.basis 1 ℂ 1 ∈ K ⊔ LinearMap.range jW :=
      hsup ▸ Submodule.mem_top
    obtain ⟨k1, hk1, _, ⟨v1, rfl⟩, hs1⟩ := Submodule.mem_sup.mp hm0
    obtain ⟨k2, hk2, _, ⟨v2, rfl⟩, hs2⟩ := Submodule.mem_sup.mp hm1
    have c1 : ∀ k, k1 k = (if (0 : Fin 6) = k then 1 else 0) - jW v1 k := fun k => by
      rw [← basis_coord, ← hs1]; simp
    have c2 : ∀ k, k2 k = (if (1 : Fin 6) = k then 1 else 0) - jW v2 k := fun k => by
      rw [← basis_coord, ← hs2]; simp
    let g := (f.comp K.subtype).compl₂ iY
    have hle : bilinearRank g ≤ bilinearRank (f.comp K.subtype) :=
      bilinearRank_comp_le _ g LinearMap.id iY LinearMap.id fun _ _ => rfl
    have hinj : Function.Injective g.flip := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro y hy
      rw [LinearMap.mem_ker] at hy
      have a1 := LinearMap.congr_fun hy ⟨k1, hk1⟩
      have a2 := LinearMap.congr_fun hy ⟨k2, hk2⟩
      change k1 * iY y = 0 at a1
      change k2 * iY y = 0 at a2
      have a12 := congrFun a1 2
      have a15 := congrFun a1 5
      have a22 := congrFun a2 2
      have a25 := congrFun a2 5
      change (k1 * iY y) 2 = 0 at a12
      change (k1 * iY y) 5 = 0 at a15
      change (k2 * iY y) 2 = 0 at a22
      change (k2 * iY y) 5 = 0 at a25
      rw [mul_two] at a12 a22
      rw [mul_five] at a15 a25
      simp only [c1, c2, iY_apply, jW_apply] at a12 a15 a22 a25
      simp at a12 a15 a22 a25
      have y1 : y 1 = 0 := a12
      have y0 : y 0 = 0 := a22
      rw [y0, y1] at a15 a25
      simp at a15 a25
      funext i
      fin_cases i
      · exact y0
      · exact y1
      · simpa using a25
      · simpa using a15
    have h4 := finrank_le_bilinearRank_of_injective_flip g hinj
    rw [Module.finrank_fin_fun] at h4
    omega)
  rw [hWdim] at key
  exact key

theorem upper : bilinearRank (currentHeisenbergLieBracket 1 ℂ) ≤ 6 := by
  have h := bilinearRank_le_card_support (CurrentHeisenbergLieAlgebras.basis 1 ℂ)
    (CurrentHeisenbergLieAlgebras.basis 1 ℂ) (f := currentHeisenbergLieBracket 1 ℂ)
    ({(0, 1), (1, 0), (0, 4), (4, 0), (3, 1), (1, 3)} : Finset (Fin 6 × Fin 6)) (by
      intro i j hij
      funext k
      change (CurrentHeisenbergLieAlgebras.basis 1 ℂ i * CurrentHeisenbergLieAlgebras.basis 1 ℂ j) k = 0
      rw [StructAlg.mul_apply]
      simp only [basis_coord]
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
      rw [tensor_eq]
      have : table i j k = 0 := by
        revert hij
        revert i j k
        decide
      rw [this]
      simp)
  simpa using h

theorem main  :
    OpenTanuki.bilinearRank (Catalogue.currentHeisenbergLieBracket 1 ℂ) = 6 := by
  exact le_antisymm upper lower

end CurrentHeisenbergLieAlgebras.R004788