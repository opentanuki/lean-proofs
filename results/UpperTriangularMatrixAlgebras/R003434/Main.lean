import Catalogue.UpperTriangularMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.UniformSubstitution
import Mathlib.Basic.Complex.Basic

/-! Multiplication of upper triangular `3 × 3` matrices over the complex numbers has tensor rank
`10`. The ten products `x_ij y_jk`, `i ≤ j ≤ k`, compute it. For the lower bound, substitute two
first factors that are independent on the span `W` of `E_13` and `E_23`: the first argument becomes
a complement of `W`, which contains `E_11 - w₁`, `E_12 - w₂`, `E_22 - w₃` and `E_33 - w₄` with
`w_i ∈ W`. Then substitute two second factors that are independent on the span `W'` of `E_12` and
`E_13`, which leaves `E_11 - w'₁`, `E_22 - w'₂`, `E_23 - w'₃` and `E_33 - w'₄` with `w'_i ∈ W'`.
Six of the products of these elements form a unitriangular system in the six coordinates, so the
rank is at least `2 + 2 + 6`. -/

namespace UpperTriangularMatrixAlgebras.R003434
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

/-- The positions `(i, j)`, `i ≤ j`, in row-major order. -/
def pos : Fin 6 → Fin 3 × Fin 3 := ![(0, 0), (0, 1), (0, 2), (1, 1), (1, 2), (2, 2)]

theorem pos_le : ∀ I : Fin 6, (pos I).1 ≤ (pos I).2 := by decide

theorem upperCoord_pos : ∀ I : Fin 6, upperCoord 3 (pos I).1 (pos I).2 (pos_le I) = I := by decide

theorem pos_upperCoord : ∀ (i j : Fin 3) (h : i ≤ j), pos (upperCoord 3 i j h) = (i, j) := by decide

/-- The structure constants of `T_3` in the coordinates `pos`. -/
def ttab (P Q O : Fin 6) : ℤ :=
  if (pos P).2 = (pos Q).1 ∧ (pos O).1 = (pos P).1 ∧ (pos O).2 = (pos Q).2 then 1 else 0

abbrev B := StructAlg ℂ (fun P Q O : Fin 6 => ((ttab P Q O : ℤ) : ℂ))

set_option linter.unusedSimpArgs false in
theorem mul0 (x y : B) : (x * y) 0 = x 0 * y 0 := by
  rw [StructAlg.mul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ttab, pos]
  simp [add_assoc]

set_option linter.unusedSimpArgs false in
theorem mul1 (x y : B) : (x * y) 1 = x 0 * y 1 + x 1 * y 3 := by
  rw [StructAlg.mul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ttab, pos]
  simp [add_assoc]

set_option linter.unusedSimpArgs false in
theorem mul2 (x y : B) : (x * y) 2 = x 0 * y 2 + x 1 * y 4 + x 2 * y 5 := by
  rw [StructAlg.mul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ttab, pos]
  simp [add_assoc]

set_option linter.unusedSimpArgs false in
theorem mul3 (x y : B) : (x * y) 3 = x 3 * y 3 := by
  rw [StructAlg.mul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ttab, pos]
  simp [add_assoc]

set_option linter.unusedSimpArgs false in
theorem mul4 (x y : B) : (x * y) 4 = x 3 * y 4 + x 4 * y 5 := by
  rw [StructAlg.mul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ttab, pos]
  simp [add_assoc]

set_option linter.unusedSimpArgs false in
theorem mul5 (x y : B) : (x * y) 5 = x 5 * y 5 := by
  rw [StructAlg.mul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ttab, pos]
  simp [add_assoc]


abbrev TT := UpperTriangularMatrixAlgebras 3 ℂ

theorem low (x : TT) (i j : Fin 3) (h : j < i) : (x : Matrix (Fin 3) (Fin 3) ℂ) i j = 0 :=
  x.2 h

/-- The upper triangular matrix with the coordinates `v`. -/
def ofCoords (v : B) : TT :=
  ⟨Matrix.of fun i j => if h : i ≤ j then v (upperCoord 3 i j h) else 0, fun i j h => by
    show (if h' : i ≤ j then v (upperCoord 3 i j h') else 0) = 0
    split_ifs with h'
    · exact absurd h' (not_le.mpr h)
    · rfl⟩

/-- Coordinates of an upper triangular matrix. -/
def coordsE : TT ≃ₗ[ℂ] B where
  toFun x := fun P => (x : Matrix (Fin 3) (Fin 3) ℂ) (pos P).1 (pos P).2
  invFun := ofCoords
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    apply Subtype.ext
    ext i j
    change (if h : i ≤ j then _ else 0) = _
    split_ifs with h
    · show (x : Matrix (Fin 3) (Fin 3) ℂ) (pos (upperCoord 3 i j h)).1 (pos (upperCoord 3 i j h)).2 = _
      rw [pos_upperCoord]
    · exact (low x i j (not_le.mp h)).symm
  right_inv v := by
    funext P
    change (if h : (pos P).1 ≤ (pos P).2 then v (upperCoord 3 _ _ h) else 0) = v P
    split_ifs with h
    · exact congrArg v (upperCoord_pos P)
    · exact absurd (pos_le P) h

theorem coordsE_apply (x : TT) (P : Fin 6) :
    coordsE x P = (x : Matrix (Fin 3) (Fin 3) ℂ) (pos P).1 (pos P).2 := rfl

theorem entry_mul (x y : TT) (i k : Fin 3) :
    ((x * y : TT) : Matrix (Fin 3) (Fin 3) ℂ) i k =
      ∑ j, (x : Matrix (Fin 3) (Fin 3) ℂ) i j * (y : Matrix (Fin 3) (Fin 3) ℂ) j k := rfl

set_option linter.unusedSimpArgs false in
theorem bridge : bilinearRank (upperTriangularMatrixMultiplication 3 ℂ) =
    bilinearRank (LinearMap.mul ℂ B) := by
  refine (bilinearRank_congr (upperTriangularMatrixMultiplication 3 ℂ) (LinearMap.mul ℂ B)
    coordsE coordsE coordsE fun x y => ?_).symm
  change coordsE x * coordsE y = coordsE (x * y)

  funext P
  fin_cases P

  · change (coordsE x * coordsE y) 0 = coordsE (x * y) 0
    rw [mul0]
    simp only [coordsE_apply, entry_mul, pos, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [add_assoc, low x 1 0 (by decide), low y 1 0 (by decide), low x 2 0 (by decide), low y 2 0 (by decide), low x 2 1 (by decide), low y 2 1 (by decide)]

  · change (coordsE x * coordsE y) 1 = coordsE (x * y) 1
    rw [mul1]
    simp only [coordsE_apply, entry_mul, pos, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [add_assoc, low x 1 0 (by decide), low y 1 0 (by decide), low x 2 0 (by decide), low y 2 0 (by decide), low x 2 1 (by decide), low y 2 1 (by decide)]

  · change (coordsE x * coordsE y) 2 = coordsE (x * y) 2
    rw [mul2]
    simp only [coordsE_apply, entry_mul, pos, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [add_assoc, low x 1 0 (by decide), low y 1 0 (by decide), low x 2 0 (by decide), low y 2 0 (by decide), low x 2 1 (by decide), low y 2 1 (by decide)]

  · change (coordsE x * coordsE y) 3 = coordsE (x * y) 3
    rw [mul3]
    simp only [coordsE_apply, entry_mul, pos, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [add_assoc, low x 1 0 (by decide), low y 1 0 (by decide), low x 2 0 (by decide), low y 2 0 (by decide), low x 2 1 (by decide), low y 2 1 (by decide)]

  · change (coordsE x * coordsE y) 4 = coordsE (x * y) 4
    rw [mul4]
    simp only [coordsE_apply, entry_mul, pos, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [add_assoc, low x 1 0 (by decide), low y 1 0 (by decide), low x 2 0 (by decide), low y 2 0 (by decide), low x 2 1 (by decide), low y 2 1 (by decide)]

  · change (coordsE x * coordsE y) 5 = coordsE (x * y) 5
    rw [mul5]
    simp only [coordsE_apply, entry_mul, pos, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [add_assoc, low x 1 0 (by decide), low y 1 0 (by decide), low x 2 0 (by decide), low y 2 0 (by decide), low x 2 1 (by decide), low y 2 1 (by decide)]


/-- `∑ c_t • u_t` for 2 vectors as a linear map of `c`. -/
noncomputable def lin2 {V : Type*} [AddCommGroup V] [Module ℂ V] (u0 u1 : V) :
    (Fin 2 → ℂ) →ₗ[ℂ] V :=
  (LinearMap.proj (0 : Fin 2) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ).smulRight u0 +
    (LinearMap.proj (1 : Fin 2) : (Fin 2 → ℂ) →ₗ[ℂ] ℂ).smulRight u1

theorem lin2_apply {V : Type*} [AddCommGroup V] [Module ℂ V] (u0 u1 : V) (c : Fin 2 → ℂ) :
    lin2 u0 u1 c = c 0 • u0 + c 1 • u1 := rfl


/-- `∑ c_t • u_t` for 4 vectors as a linear map of `c`. -/
noncomputable def lin4 {V : Type*} [AddCommGroup V] [Module ℂ V] (u0 u1 u2 u3 : V) :
    (Fin 4 → ℂ) →ₗ[ℂ] V :=
  (LinearMap.proj (0 : Fin 4) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ).smulRight u0 +
    (LinearMap.proj (1 : Fin 4) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ).smulRight u1 +
    (LinearMap.proj (2 : Fin 4) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ).smulRight u2 +
    (LinearMap.proj (3 : Fin 4) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ).smulRight u3

theorem lin4_apply {V : Type*} [AddCommGroup V] [Module ℂ V] (u0 u1 u2 u3 : V) (c : Fin 4 → ℂ) :
    lin4 u0 u1 u2 u3 c = c 0 • u0 + c 1 • u1 + c 2 • u2 + c 3 • u3 := rfl


/-- The basis vector of index `P`. -/
def bv (P : Fin 6) : B := fun O => if P = O then 1 else 0

theorem bv_apply (P O : Fin 6) : bv P O = if P = O then 1 else 0 := rfl

theorem finrank_B : finrank ℂ B = 6 := finrank_eq_of_basis (StructAlg.basis : Basis (Fin 6) ℂ B)

/-- Elements `e - w` with `w ∈ W` exist in every complement of `W`. -/
theorem exists_in_complement (K W : Submodule ℂ B) (hKW : K ⊓ W = ⊥)
    (hdim : finrank ℂ B ≤ finrank ℂ K + finrank ℂ W) (e : B) :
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
set_option maxHeartbeats 4000000 in
theorem lowerB : 10 ≤ bilinearRank (LinearMap.mul ℂ B) := by
  set f := LinearMap.mul ℂ B
  have hf : ∀ x y, f x y = x * y := fun _ _ => rfl
  let jW : (Fin 2 → ℂ) →ₗ[ℂ] B := lin2 (bv 2) (bv 4)
  have hjinj : Function.Injective jW := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have h0 := congrFun hv 2
    have h1 := congrFun hv 4
    simp only [jW, lin2_apply, StructAlg.add_apply, StructAlg.smul_apply, bv_apply,
      StructAlg.zero_apply] at h0 h1
    simp at h0 h1
    funext i
    fin_cases i
    · simpa using h0
    · simpa using h1
  have hWdim : finrank ℂ (LinearMap.range jW) = 2 := by
    rw [LinearMap.finrank_range_of_inj hjinj, Module.finrank_fin_fun]
  have hW : ∀ w ∈ LinearMap.range jW, f w = 0 → w = 0 := by
    rintro _ ⟨v, rfl⟩ hv
    have g2 := LinearMap.congr_fun hv (bv 5)
    rw [LinearMap.zero_apply] at g2
    change jW v * bv 5 = 0 at g2
    have h0 := congrFun g2 2
    have h1 := congrFun g2 4
    change _ = (0 : ℂ) at h0 h1
    simp only [mul0, mul1, mul2, mul3, mul4, mul5, jW, lin2_apply, StructAlg.add_apply, StructAlg.smul_apply, bv_apply] at h0 h1
    simp at h0 h1
    have : v = 0 := by
      funext i
      fin_cases i
      · simpa using h0
      · simpa using h1
    rw [this, map_zero]
  have key := le_bilinearRank_of_complement f (LinearMap.range jW) hW (s := 8) (by
    intro K hKW hdim
    obtain ⟨k0, hk0, _, ⟨a0, rfl⟩, hs0⟩ := exists_in_complement K _ hKW hdim (bv 0)
    obtain ⟨k1, hk1, _, ⟨a1, rfl⟩, hs1⟩ := exists_in_complement K _ hKW hdim (bv 1)
    obtain ⟨k2, hk2, _, ⟨a2, rfl⟩, hs2⟩ := exists_in_complement K _ hKW hdim (bv 3)
    obtain ⟨k3, hk3, _, ⟨a3, rfl⟩, hs3⟩ := exists_in_complement K _ hKW hdim (bv 5)
    have ck0 : ∀ O, k0 O = bv 0 O - jW a0 O := fun O => by rw [← hs0]; simp
    have k0_0 : k0 0 = 1 := by rw [ck0]; simp [jW, lin2_apply, bv_apply]
    have k0_1 : k0 1 = 0 := by rw [ck0]; simp [jW, lin2_apply, bv_apply]
    have k0_2 : k0 2 = -a0 0 := by rw [ck0]; simp [jW, lin2_apply, bv_apply]
    have k0_3 : k0 3 = 0 := by rw [ck0]; simp [jW, lin2_apply, bv_apply]
    have k0_4 : k0 4 = -a0 1 := by rw [ck0]; simp [jW, lin2_apply, bv_apply]
    have k0_5 : k0 5 = 0 := by rw [ck0]; simp [jW, lin2_apply, bv_apply]
    have ck1 : ∀ O, k1 O = bv 1 O - jW a1 O := fun O => by rw [← hs1]; simp
    have k1_0 : k1 0 = 0 := by rw [ck1]; simp [jW, lin2_apply, bv_apply]
    have k1_1 : k1 1 = 1 := by rw [ck1]; simp [jW, lin2_apply, bv_apply]
    have k1_2 : k1 2 = -a1 0 := by rw [ck1]; simp [jW, lin2_apply, bv_apply]
    have k1_3 : k1 3 = 0 := by rw [ck1]; simp [jW, lin2_apply, bv_apply]
    have k1_4 : k1 4 = -a1 1 := by rw [ck1]; simp [jW, lin2_apply, bv_apply]
    have k1_5 : k1 5 = 0 := by rw [ck1]; simp [jW, lin2_apply, bv_apply]
    have ck2 : ∀ O, k2 O = bv 3 O - jW a2 O := fun O => by rw [← hs2]; simp
    have k2_0 : k2 0 = 0 := by rw [ck2]; simp [jW, lin2_apply, bv_apply]
    have k2_1 : k2 1 = 0 := by rw [ck2]; simp [jW, lin2_apply, bv_apply]
    have k2_2 : k2 2 = -a2 0 := by rw [ck2]; simp [jW, lin2_apply, bv_apply]
    have k2_3 : k2 3 = 1 := by rw [ck2]; simp [jW, lin2_apply, bv_apply]
    have k2_4 : k2 4 = -a2 1 := by rw [ck2]; simp [jW, lin2_apply, bv_apply]
    have k2_5 : k2 5 = 0 := by rw [ck2]; simp [jW, lin2_apply, bv_apply]
    have ck3 : ∀ O, k3 O = bv 5 O - jW a3 O := fun O => by rw [← hs3]; simp
    have k3_0 : k3 0 = 0 := by rw [ck3]; simp [jW, lin2_apply, bv_apply]
    have k3_1 : k3 1 = 0 := by rw [ck3]; simp [jW, lin2_apply, bv_apply]
    have k3_2 : k3 2 = -a3 0 := by rw [ck3]; simp [jW, lin2_apply, bv_apply]
    have k3_3 : k3 3 = 0 := by rw [ck3]; simp [jW, lin2_apply, bv_apply]
    have k3_4 : k3 4 = -a3 1 := by rw [ck3]; simp [jW, lin2_apply, bv_apply]
    have k3_5 : k3 5 = 1 := by rw [ck3]; simp [jW, lin2_apply, bv_apply]
    let ψ : (Fin 4 → ℂ) →ₗ[ℂ] K := lin4 (⟨k0, hk0⟩ : K) (⟨k1, hk1⟩ : K) (⟨k2, hk2⟩ : K) (⟨k3, hk3⟩ : K)
    let g2 := (f.comp K.subtype).comp ψ
    have hg2 : ∀ c y, g2 c y = (c 0 • k0 + c 1 • k1 + c 2 • k2 + c 3 • k3) * y := fun _ _ => rfl
    have hle2 : bilinearRank g2 ≤ bilinearRank (f.comp K.subtype) :=
      bilinearRank_comp_le _ g2 ψ LinearMap.id LinearMap.id fun _ _ => rfl
    let j2 : (Fin 2 → ℂ) →ₗ[ℂ] B := lin2 (bv 1) (bv 2)
    have hj2inj : Function.Injective j2 := by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro v hv
      rw [LinearMap.mem_ker] at hv
      have h0 := congrFun hv 1
      have h1 := congrFun hv 2
      simp only [j2, lin2_apply, StructAlg.add_apply, StructAlg.smul_apply, bv_apply,
        StructAlg.zero_apply] at h0 h1
      simp at h0 h1
      funext i
      fin_cases i
      · simpa using h0
      · simpa using h1
    have hW2dim : finrank ℂ (LinearMap.range j2) = 2 := by
      rw [LinearMap.finrank_range_of_inj hj2inj, Module.finrank_fin_fun]
    have hW2 : ∀ y ∈ LinearMap.range j2, g2.flip y = 0 → y = 0 := by
      rintro _ ⟨v, rfl⟩ hv
      have g0 : k0 * j2 v = 0 := by
        have h := LinearMap.congr_fun hv (Pi.single 0 1)
        rw [LinearMap.flip_apply, LinearMap.zero_apply, hg2] at h
        simpa using h
      have h0 := congrFun g0 1
      have h1 := congrFun g0 2
      change _ = (0 : ℂ) at h0 h1
      simp only [mul0, mul1, mul2, mul3, mul4, mul5, k0_0, k0_1, k0_2, k0_3, k0_4, k0_5, j2, lin2_apply, StructAlg.add_apply, StructAlg.smul_apply,
        bv_apply] at h0 h1
      simp at h0 h1
      have : v = 0 := by
        funext i
        fin_cases i
        · simpa using h0
        · simpa using h1
      rw [this, map_zero]
    have key2 := le_bilinearRank_of_complement g2.flip (LinearMap.range j2) hW2 (s := 6) (by
      intro K' hKW' hdim'
      obtain ⟨n0, hn0, _, ⟨b0, rfl⟩, ht0⟩ := exists_in_complement K' _ hKW' hdim' (bv 0)
      obtain ⟨n1, hn1, _, ⟨b1, rfl⟩, ht1⟩ := exists_in_complement K' _ hKW' hdim' (bv 3)
      obtain ⟨n2, hn2, _, ⟨b2, rfl⟩, ht2⟩ := exists_in_complement K' _ hKW' hdim' (bv 4)
      obtain ⟨n3, hn3, _, ⟨b3, rfl⟩, ht3⟩ := exists_in_complement K' _ hKW' hdim' (bv 5)
      have cn0 : ∀ O, n0 O = bv 0 O - j2 b0 O := fun O => by rw [← ht0]; simp
      have n0_0 : n0 0 = 1 := by rw [cn0]; simp [j2, lin2_apply, bv_apply]
      have n0_1 : n0 1 = -b0 0 := by rw [cn0]; simp [j2, lin2_apply, bv_apply]
      have n0_2 : n0 2 = -b0 1 := by rw [cn0]; simp [j2, lin2_apply, bv_apply]
      have n0_3 : n0 3 = 0 := by rw [cn0]; simp [j2, lin2_apply, bv_apply]
      have n0_4 : n0 4 = 0 := by rw [cn0]; simp [j2, lin2_apply, bv_apply]
      have n0_5 : n0 5 = 0 := by rw [cn0]; simp [j2, lin2_apply, bv_apply]
      have cn1 : ∀ O, n1 O = bv 3 O - j2 b1 O := fun O => by rw [← ht1]; simp
      have n1_0 : n1 0 = 0 := by rw [cn1]; simp [j2, lin2_apply, bv_apply]
      have n1_1 : n1 1 = -b1 0 := by rw [cn1]; simp [j2, lin2_apply, bv_apply]
      have n1_2 : n1 2 = -b1 1 := by rw [cn1]; simp [j2, lin2_apply, bv_apply]
      have n1_3 : n1 3 = 1 := by rw [cn1]; simp [j2, lin2_apply, bv_apply]
      have n1_4 : n1 4 = 0 := by rw [cn1]; simp [j2, lin2_apply, bv_apply]
      have n1_5 : n1 5 = 0 := by rw [cn1]; simp [j2, lin2_apply, bv_apply]
      have cn2 : ∀ O, n2 O = bv 4 O - j2 b2 O := fun O => by rw [← ht2]; simp
      have n2_0 : n2 0 = 0 := by rw [cn2]; simp [j2, lin2_apply, bv_apply]
      have n2_1 : n2 1 = -b2 0 := by rw [cn2]; simp [j2, lin2_apply, bv_apply]
      have n2_2 : n2 2 = -b2 1 := by rw [cn2]; simp [j2, lin2_apply, bv_apply]
      have n2_3 : n2 3 = 0 := by rw [cn2]; simp [j2, lin2_apply, bv_apply]
      have n2_4 : n2 4 = 1 := by rw [cn2]; simp [j2, lin2_apply, bv_apply]
      have n2_5 : n2 5 = 0 := by rw [cn2]; simp [j2, lin2_apply, bv_apply]
      have cn3 : ∀ O, n3 O = bv 5 O - j2 b3 O := fun O => by rw [← ht3]; simp
      have n3_0 : n3 0 = 0 := by rw [cn3]; simp [j2, lin2_apply, bv_apply]
      have n3_1 : n3 1 = -b3 0 := by rw [cn3]; simp [j2, lin2_apply, bv_apply]
      have n3_2 : n3 2 = -b3 1 := by rw [cn3]; simp [j2, lin2_apply, bv_apply]
      have n3_3 : n3 3 = 0 := by rw [cn3]; simp [j2, lin2_apply, bv_apply]
      have n3_4 : n3 4 = 0 := by rw [cn3]; simp [j2, lin2_apply, bv_apply]
      have n3_5 : n3 5 = 1 := by rw [cn3]; simp [j2, lin2_apply, bv_apply]
      let ψ' : (Fin 4 → ℂ) →ₗ[ℂ] K' := lin4 (⟨n0, hn0⟩ : K') (⟨n1, hn1⟩ : K') (⟨n2, hn2⟩ : K') (⟨n3, hn3⟩ : K')
      let g3 := (g2.flip.comp K'.subtype).comp ψ'
      have hg3 : ∀ c d, g3 c d = (d 0 • k0 + d 1 • k1 + d 2 • k2 + d 3 • k3) * (c 0 • n0 + c 1 • n1 + c 2 • n2 + c 3 • n3) := fun _ _ => rfl
      have hle3 : bilinearRank g3 ≤ bilinearRank (g2.flip.comp K'.subtype) :=
        bilinearRank_comp_le _ g3 ψ' LinearMap.id LinearMap.id fun _ _ => rfl
      let V : Fin 6 → B := ![k0 * n0, k1 * n1, k1 * n2, k2 * n1, k2 * n2, k3 * n3]
      have hV : ∀ t, V t ∈ Set.range fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) => g3 p.1 p.2 := by
        intro t
        fin_cases t
        · exact ⟨(Pi.single 0 1, Pi.single 0 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 1 1, Pi.single 1 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 2 1, Pi.single 1 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 1 1, Pi.single 2 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 2 1, Pi.single 2 1), by simp [hg3, V]⟩
        · exact ⟨(Pi.single 3 1, Pi.single 3 1), by simp [hg3, V]⟩
      have hli : LinearIndependent ℂ V := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have hc' : c 0 • (k0 * n0) + c 1 • (k1 * n1) + c 2 • (k1 * n2) + c 3 • (k2 * n1) + c 4 • (k2 * n2) + c 5 • (k3 * n3) = 0 := by
          simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
          simpa [V, add_assoc] using hc
        have q0 := congrFun hc' 0
        have q1 := congrFun hc' 1
        have q2 := congrFun hc' 2
        have q3 := congrFun hc' 3
        have q4 := congrFun hc' 4
        have q5 := congrFun hc' 5
        simp only [StructAlg.add_apply, StructAlg.smul_apply, StructAlg.zero_apply, mul0, mul1, mul2, mul3, mul4, mul5] at q0 q1 q2 q3 q4 q5
        simp only [k0_0, k0_1, k0_2, k0_3, k0_4, k0_5, k1_0, k1_1, k1_2, k1_3, k1_4, k1_5, k2_0, k2_1, k2_2, k2_3, k2_4, k2_5, k3_0, k3_1, k3_2, k3_3, k3_4, k3_5, n0_0, n0_1, n0_2, n0_3, n0_4, n0_5, n1_0, n1_1, n1_2, n1_3, n1_4, n1_5, n2_0, n2_1, n2_2, n2_3, n2_4, n2_5, n3_0, n3_1, n3_2, n3_3, n3_4, n3_5] at q0 q1 q2 q3 q4 q5
        have c0 : c 0 = 0 := by linear_combination (1) * q0
        have c1 : c 1 = 0 := by linear_combination (b0 0) * q0 + (1) * q1
        have c2 : c 2 = 0 := by linear_combination (b0 1) * q0 + (1) * q2 + (a3 0) * q5
        have c3 : c 3 = 0 := by linear_combination (1) * q3
        have c4 : c 4 = 0 := by linear_combination (1) * q4 + (a3 1) * q5
        have c5 : c 5 = 0 := by linear_combination (1) * q5
        intro i
        fin_cases i
        · exact c0
        · exact c1
        · exact c2
        · exact c3
        · exact c4
        · exact c5
      have hspan : Submodule.span ℂ (Set.range V) ≤
          Submodule.span ℂ (Set.range fun p : (Fin 4 → ℂ) × (Fin 4 → ℂ) => g3 p.1 p.2) := by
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

theorem lower : 10 ≤ bilinearRank (upperTriangularMatrixMultiplication 3 ℂ) := by
  rw [bridge]
  exact lowerB



/-- The matrix unit `E_ij` of `T_3`. -/
noncomputable def Eu (i j : Fin 3) (h : i ≤ j) : TT :=
  UpperTriangularMatrixAlgebras.basis 3 ℂ (upperCoord 3 i j h)

theorem Eu_val (i j : Fin 3) (h : i ≤ j) :
    (Eu i j h : Matrix (Fin 3) (Fin 3) ℂ) = Matrix.single i j 1 :=
  UpperTriangularMatrixAlgebras.basis_apply 3 ℂ i j h

/-- The entry `(i, j)` as a linear form. -/
def ent (i j : Fin 3) : TT →ₗ[ℂ] ℂ where
  toFun x := (x : Matrix (Fin 3) (Fin 3) ℂ) i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ent_apply (i j : Fin 3) (x : TT) : ent i j x = (x : Matrix (Fin 3) (Fin 3) ℂ) i j := rfl

theorem upper : bilinearRank (upperTriangularMatrixMultiplication 3 ℂ) ≤ 10 := by
  have h := bilinearRank_le_of_sum (f := upperTriangularMatrixMultiplication 3 ℂ)
    (univ : Finset (Fin 10))
    ![ent 0 0, ent 0 0, ent 0 1, ent 0 0, ent 0 1, ent 0 2, ent 1 1, ent 1 1, ent 1 2, ent 2 2]
    ![ent 0 0, ent 0 1, ent 1 1, ent 0 2, ent 1 2, ent 2 2, ent 1 1, ent 1 2, ent 2 2, ent 2 2]
    ![Eu 0 0 (by decide), Eu 0 1 (by decide), Eu 0 1 (by decide), Eu 0 2 (by decide),
      Eu 0 2 (by decide), Eu 0 2 (by decide), Eu 1 1 (by decide), Eu 1 2 (by decide),
      Eu 1 2 (by decide), Eu 2 2 (by decide)] (by
      intro x y
      apply Subtype.ext
      change (x : Matrix (Fin 3) (Fin 3) ℂ) * (y : Matrix (Fin 3) (Fin 3) ℂ) = _
      have x10 := low x 1 0 (by decide)
      have x20 := low x 2 0 (by decide)
      have x21 := low x 2 1 (by decide)
      have y10 := low y 1 0 (by decide)
      have y20 := low y 2 0 (by decide)
      have y21 := low y 2 1 (by decide)
      ext i k
      simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Subalgebra.coe_add, Subalgebra.coe_smul,
        Subalgebra.coe_zero, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply,
        Matrix.mul_apply]
      fin_cases i <;> fin_cases k <;> simp [Eu_val, ent_apply, x10, x20, x21, y10, y20, y21])
  simpa using h


theorem main  :
    OpenTanuki.bilinearRank (Catalogue.upperTriangularMatrixMultiplication 3 ℂ) = 10 := by
  exact le_antisymm upper lower

end UpperTriangularMatrixAlgebras.R003434