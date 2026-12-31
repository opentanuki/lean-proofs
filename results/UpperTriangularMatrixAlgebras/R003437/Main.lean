import Catalogue.UpperTriangularMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.UniformSubstitution
import OpenTanuki.Algebra.QuadraticAlderStrassen
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic

/-! Multiplication of upper triangular `3 × 3` matrices over the complex numbers needs exactly `10`
nonscalar products in a quadratic algorithm. The ten products `x_ij y_jk`, `i ≤ j ≤ k`, compute it.
For the lower bound, move the algebra to its coordinates and let `W` be the span of `E_13`, `E_23`
in the first argument and `W'` the span of `E_12`, `E_13` in the second, so that `W W' = 0`. Killing
the products whose factors do not vanish on a complement of `W × W'` removes `2 + 2` of them, and the
polar values of the rest contain `(E_ij - w_ij)(E_kl - w'_kl)` with `w_ij ∈ W`, `w'_kl ∈ W'`. Six
of these form a unitriangular system in the six coordinates, so at least `2 + 2 + 6` products are
needed. -/

namespace UpperTriangularMatrixAlgebras.R003437
open OpenTanuki Catalogue Module Finset

section QuadComplement

variable {F : Type*} [Field F]
variable {M N P : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup P] [Module F P] [Module.Finite F M] [Module.Finite F N]

/-- Substitution with a complement for quadratic algorithms. Let `W` and `W'` be subspaces of the
two arguments with `f(W, W') = 0`, such that `f` vanishes on no nonzero element of `W × 0` or of
`0 × W'`. Kill the products whose factors do not vanish on a complement of `W × W'`; at most
`dim W + dim W'` products die, and the polar values of the rest give `f(x - w, y - w')` for every
`x`, `y` and some `w ∈ W`, `w' ∈ W'` depending linearly on them. -/
theorem quad_complement_prod (f : M →ₗ[F] N →ₗ[F] P) (W : Submodule F M) (W' : Submodule F N)
    (hWW : ∀ w ∈ W, ∀ w' ∈ W', f w w' = 0)
    (hW : ∀ w ∈ W, (∀ y, f w y = 0) → w = 0) (hW' : ∀ w' ∈ W', (∀ x, f x w' = 0) → w' = 0)
    {s : ℕ}
    (hs : ∀ (α : M → M) (β : N → N), (∀ x, x - α x ∈ W) → (∀ y, y - β y ∈ W') →
      s ≤ finrank F (Submodule.span F (Set.range fun p : M × N => f (α p.1) (β p.2))))
    {r : ℕ} (h : QuadraticAlgorithmWithin f r) :
    s + finrank F W + finrank F W' ≤ r := by
  classical
  obtain ⟨u, v, c, hc⟩ := h
  have hpol := polar_of_quadraticAlgorithm hc
  let J : Submodule F (M × N) := W.prod W'
  obtain ⟨Ls, Ks, -, -, hkill, hsup, hdim, hstuck⟩ := exists_kill u v Finset.univ J ⊤
  rw [top_inf_eq] at hsup
  have hpz : ∀ w ∈ Ls ⊓ J, ∀ w' ∈ Ls, f w.1 w'.2 + f w'.1 w.2 = 0 := by
    intro w hw w' hw'
    rw [hpol w w']
    refine Finset.sum_eq_zero fun t _ => ?_
    by_cases htK : t ∈ Ks
    · rcases hkill t htK with h0 | h0
      · rw [h0 w (Submodule.mem_inf.mp hw).1, h0 w' hw', zero_mul, zero_mul, add_zero, zero_smul]
      · rw [h0 w (Submodule.mem_inf.mp hw).1, h0 w' hw', mul_zero, mul_zero, add_zero, zero_smul]
    · obtain ⟨h1, h2⟩ := hstuck t (Finset.mem_univ t) htK w hw
      rw [h1, h2, zero_mul, mul_zero, add_zero, zero_smul]
  have hmem : ∀ p : M × N, p ∈ Ls ⊔ J := fun p => by rw [hsup]; exact Submodule.mem_top
  have hbot : Ls ⊓ J = ⊥ := by
    rw [eq_bot_iff]
    intro w hw
    rw [Submodule.mem_bot]
    obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp (Submodule.mem_inf.mp hw).2
    have hall : ∀ z : M × N, f z.1 w.2 + f w.1 z.2 = 0 := by
      intro z
      obtain ⟨l, hl, j, hj, hlj⟩ := Submodule.mem_sup.mp (hmem z)
      obtain ⟨hj1, hj2⟩ := Submodule.mem_prod.mp hj
      have e := hpz w hw l hl
      rw [← hlj]
      simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply]
      rw [hWW _ hj1 _ hy, hWW _ hx _ hj2, add_zero, add_zero, add_comm]
      exact e
    have h1 : w.1 = 0 := hW _ hx fun y => by simpa using hall (0, y)
    have h2 : w.2 = 0 := hW' _ hy fun x => by simpa using hall (x, 0)
    exact Prod.ext h1 h2
  have hJ : finrank F J = finrank F W + finrank F W' := by
    rw [(Submodule.prodEquiv _ _).finrank_eq, Module.finrank_prod]
  have hcard : Ks.card = finrank F W + finrank F W' := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq Ls J
    rw [hsup, hbot, finrank_bot, finrank_top] at h
    rw [finrank_top] at hdim
    rw [← hJ]
    omega
  obtain ⟨σ, hσ⟩ := exists_retraction_of_sup_eq_top Ls J hsup
  let S := Submodule.span F ((Finset.univ \ Ks).image c : Set P)
  have hS : finrank F S ≤ r - Ks.card := by
    have := finrank_span_finset_le_card (R := F) ((Finset.univ \ Ks).image c)
    have h2 := Finset.card_image_le (s := Finset.univ \ Ks) (f := c)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin] at h2
    exact this.trans h2
  let α : M → M := fun x => (σ (x, 0)).1
  let β : N → N := fun y => (σ (0, y)).2
  have hα : ∀ x, x - α x ∈ W := fun x => by
    have := (Submodule.mem_prod.mp (hσ (x, 0)).2).1
    simpa [α] using this
  have hβ : ∀ y, y - β y ∈ W' := fun y => by
    have := (Submodule.mem_prod.mp (hσ (0, y)).2).2
    simpa [β] using this
  have hle : Submodule.span F (Set.range fun p : M × N => f (α p.1) (β p.2)) ≤ S := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨x, y⟩, rfl⟩
    obtain ⟨hl1, hj1⟩ := hσ (x, 0)
    obtain ⟨hl2, hj2⟩ := hσ (0, y)
    obtain ⟨-, hy1⟩ := Submodule.mem_prod.mp hj1
    obtain ⟨hx2, -⟩ := Submodule.mem_prod.mp hj2
    have hval := hpol (σ (x, 0)) (σ (0, y))
    have hmemS : f (σ (x, 0)).1 (σ (0, y)).2 + f (σ (0, y)).1 (σ (x, 0)).2 ∈ S := by
      rw [hval, ← Finset.sum_sdiff (Finset.subset_univ Ks)]
      rw [Finset.sum_eq_zero (s := Ks) (fun t ht => by
        rcases hkill t ht with h0 | h0
        · rw [h0 _ hl1, h0 _ hl2, zero_mul, zero_mul, add_zero, zero_smul]
        · rw [h0 _ hl1, h0 _ hl2, mul_zero, mul_zero, add_zero, zero_smul]), add_zero]
      refine Submodule.sum_mem _ fun t ht => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
      simp only [Finset.coe_image]
      exact ⟨t, ht, rfl⟩
    have hrest : f (σ (0, y)).1 (σ (x, 0)).2 = 0 := by
      have e1 : (σ (0, y)).1 = -((0, y) - σ (0, y)).1 := by simp
      have e2 : (σ (x, 0)).2 = -((x, 0) - σ (x, 0)).2 := by simp
      rw [e1, e2]
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
      exact hWW _ hx2 _ hy1
    rw [hrest, add_zero] at hmemS
    exact hmemS
  have h1 := hs α β hα hβ
  have h2 := Submodule.finrank_mono hle
  have hKr : Ks.card ≤ r := (Finset.card_le_univ Ks).trans (by simp)
  omega

end QuadComplement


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
theorem coordsE_mul (x y : TT) : coordsE x * coordsE y = coordsE (x * y) := by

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


/-- Quadratic algorithms move along the coordinate isomorphism. -/
theorem qbridge {r : ℕ} (h : QuadraticAlgorithmWithin (upperTriangularMatrixMultiplication 3 ℂ) r) :
    QuadraticAlgorithmWithin (LinearMap.mul ℂ B) r := by
  obtain ⟨u, v, c, hc⟩ := h
  have h' := QuadraticAlgorithmWithin.of_kill hc (f' := LinearMap.mul ℂ B)
    (LinearMap.prodMap coordsE.symm.toLinearMap coordsE.symm.toLinearMap) coordsE.toLinearMap
    (fun x y => by
      change x * y = coordsE (coordsE.symm x * coordsE.symm y)
      rw [← coordsE_mul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]) ∅ (by simp)
  simpa using h'


set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 4000000 in
theorem lowerB (r : ℕ) (hr : QuadraticAlgorithmWithin (LinearMap.mul ℂ B) r) : 10 ≤ r := by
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
  have hWW : ∀ w ∈ LinearMap.range jW, ∀ w' ∈ LinearMap.range j2, f w w' = 0 := by
    rintro _ ⟨v, rfl⟩ _ ⟨v', rfl⟩
    rw [hf]
    refine StructAlg.ext fun O => ?_
    fin_cases O <;> simp [mul0, mul1, mul2, mul3, mul4, mul5, jW, j2, lin2_apply, lin2_apply, bv_apply]
  have hW : ∀ w ∈ LinearMap.range jW, (∀ y, f w y = 0) → w = 0 := by
    rintro _ ⟨v, rfl⟩ hv
    have g2 : jW v * bv 5 = 0 := hv (bv 5)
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
  have hW' : ∀ w' ∈ LinearMap.range j2, (∀ x, f x w' = 0) → w' = 0 := by
    rintro _ ⟨v, rfl⟩ hv
    have g0 : bv 0 * j2 v = 0 := hv (bv 0)
    have h0 := congrFun g0 1
    have h1 := congrFun g0 2
    change _ = (0 : ℂ) at h0 h1
    simp only [mul0, mul1, mul2, mul3, mul4, mul5, j2, lin2_apply, StructAlg.add_apply, StructAlg.smul_apply, bv_apply] at h0 h1
    simp at h0 h1
    have : v = 0 := by
      funext i
      fin_cases i
      · simpa using h0
      · simpa using h1
    rw [this, map_zero]
  have key := quad_complement_prod f (LinearMap.range jW) (LinearMap.range j2) hWW hW hW' (s := 6)
    (fun α β hα hβ => by
    obtain ⟨a0, ha0⟩ := hα (bv 0)
    generalize hk0 : α (bv 0) = k0 at ha0
    have hs0 : k0 + jW a0 = bv 0 := by rw [ha0]; abel
    have ck0 : ∀ O, k0 O = bv 0 O - jW a0 O := fun O => by rw [← hs0]; simp
    have k0_0 : k0 0 = 1 := by rw [ck0]; simp [jW, lin2_apply, bv_apply]
    have k0_1 : k0 1 = 0 := by rw [ck0]; simp [jW, lin2_apply, bv_apply]
    have k0_2 : k0 2 = -a0 0 := by rw [ck0]; simp [jW, lin2_apply, bv_apply]
    have k0_3 : k0 3 = 0 := by rw [ck0]; simp [jW, lin2_apply, bv_apply]
    have k0_4 : k0 4 = -a0 1 := by rw [ck0]; simp [jW, lin2_apply, bv_apply]
    have k0_5 : k0 5 = 0 := by rw [ck0]; simp [jW, lin2_apply, bv_apply]
    obtain ⟨a1, ha1⟩ := hα (bv 1)
    generalize hk1 : α (bv 1) = k1 at ha1
    have hs1 : k1 + jW a1 = bv 1 := by rw [ha1]; abel
    have ck1 : ∀ O, k1 O = bv 1 O - jW a1 O := fun O => by rw [← hs1]; simp
    have k1_0 : k1 0 = 0 := by rw [ck1]; simp [jW, lin2_apply, bv_apply]
    have k1_1 : k1 1 = 1 := by rw [ck1]; simp [jW, lin2_apply, bv_apply]
    have k1_2 : k1 2 = -a1 0 := by rw [ck1]; simp [jW, lin2_apply, bv_apply]
    have k1_3 : k1 3 = 0 := by rw [ck1]; simp [jW, lin2_apply, bv_apply]
    have k1_4 : k1 4 = -a1 1 := by rw [ck1]; simp [jW, lin2_apply, bv_apply]
    have k1_5 : k1 5 = 0 := by rw [ck1]; simp [jW, lin2_apply, bv_apply]
    obtain ⟨a2, ha2⟩ := hα (bv 3)
    generalize hk2 : α (bv 3) = k2 at ha2
    have hs2 : k2 + jW a2 = bv 3 := by rw [ha2]; abel
    have ck2 : ∀ O, k2 O = bv 3 O - jW a2 O := fun O => by rw [← hs2]; simp
    have k2_0 : k2 0 = 0 := by rw [ck2]; simp [jW, lin2_apply, bv_apply]
    have k2_1 : k2 1 = 0 := by rw [ck2]; simp [jW, lin2_apply, bv_apply]
    have k2_2 : k2 2 = -a2 0 := by rw [ck2]; simp [jW, lin2_apply, bv_apply]
    have k2_3 : k2 3 = 1 := by rw [ck2]; simp [jW, lin2_apply, bv_apply]
    have k2_4 : k2 4 = -a2 1 := by rw [ck2]; simp [jW, lin2_apply, bv_apply]
    have k2_5 : k2 5 = 0 := by rw [ck2]; simp [jW, lin2_apply, bv_apply]
    obtain ⟨a3, ha3⟩ := hα (bv 5)
    generalize hk3 : α (bv 5) = k3 at ha3
    have hs3 : k3 + jW a3 = bv 5 := by rw [ha3]; abel
    have ck3 : ∀ O, k3 O = bv 5 O - jW a3 O := fun O => by rw [← hs3]; simp
    have k3_0 : k3 0 = 0 := by rw [ck3]; simp [jW, lin2_apply, bv_apply]
    have k3_1 : k3 1 = 0 := by rw [ck3]; simp [jW, lin2_apply, bv_apply]
    have k3_2 : k3 2 = -a3 0 := by rw [ck3]; simp [jW, lin2_apply, bv_apply]
    have k3_3 : k3 3 = 0 := by rw [ck3]; simp [jW, lin2_apply, bv_apply]
    have k3_4 : k3 4 = -a3 1 := by rw [ck3]; simp [jW, lin2_apply, bv_apply]
    have k3_5 : k3 5 = 1 := by rw [ck3]; simp [jW, lin2_apply, bv_apply]
    obtain ⟨b0, hb0⟩ := hβ (bv 0)
    generalize hn0 : β (bv 0) = n0 at hb0
    have ht0 : n0 + j2 b0 = bv 0 := by rw [hb0]; abel
    have cn0 : ∀ O, n0 O = bv 0 O - j2 b0 O := fun O => by rw [← ht0]; simp
    have n0_0 : n0 0 = 1 := by rw [cn0]; simp [j2, lin2_apply, bv_apply]
    have n0_1 : n0 1 = -b0 0 := by rw [cn0]; simp [j2, lin2_apply, bv_apply]
    have n0_2 : n0 2 = -b0 1 := by rw [cn0]; simp [j2, lin2_apply, bv_apply]
    have n0_3 : n0 3 = 0 := by rw [cn0]; simp [j2, lin2_apply, bv_apply]
    have n0_4 : n0 4 = 0 := by rw [cn0]; simp [j2, lin2_apply, bv_apply]
    have n0_5 : n0 5 = 0 := by rw [cn0]; simp [j2, lin2_apply, bv_apply]
    obtain ⟨b1, hb1⟩ := hβ (bv 3)
    generalize hn1 : β (bv 3) = n1 at hb1
    have ht1 : n1 + j2 b1 = bv 3 := by rw [hb1]; abel
    have cn1 : ∀ O, n1 O = bv 3 O - j2 b1 O := fun O => by rw [← ht1]; simp
    have n1_0 : n1 0 = 0 := by rw [cn1]; simp [j2, lin2_apply, bv_apply]
    have n1_1 : n1 1 = -b1 0 := by rw [cn1]; simp [j2, lin2_apply, bv_apply]
    have n1_2 : n1 2 = -b1 1 := by rw [cn1]; simp [j2, lin2_apply, bv_apply]
    have n1_3 : n1 3 = 1 := by rw [cn1]; simp [j2, lin2_apply, bv_apply]
    have n1_4 : n1 4 = 0 := by rw [cn1]; simp [j2, lin2_apply, bv_apply]
    have n1_5 : n1 5 = 0 := by rw [cn1]; simp [j2, lin2_apply, bv_apply]
    obtain ⟨b2, hb2⟩ := hβ (bv 4)
    generalize hn2 : β (bv 4) = n2 at hb2
    have ht2 : n2 + j2 b2 = bv 4 := by rw [hb2]; abel
    have cn2 : ∀ O, n2 O = bv 4 O - j2 b2 O := fun O => by rw [← ht2]; simp
    have n2_0 : n2 0 = 0 := by rw [cn2]; simp [j2, lin2_apply, bv_apply]
    have n2_1 : n2 1 = -b2 0 := by rw [cn2]; simp [j2, lin2_apply, bv_apply]
    have n2_2 : n2 2 = -b2 1 := by rw [cn2]; simp [j2, lin2_apply, bv_apply]
    have n2_3 : n2 3 = 0 := by rw [cn2]; simp [j2, lin2_apply, bv_apply]
    have n2_4 : n2 4 = 1 := by rw [cn2]; simp [j2, lin2_apply, bv_apply]
    have n2_5 : n2 5 = 0 := by rw [cn2]; simp [j2, lin2_apply, bv_apply]
    obtain ⟨b3, hb3⟩ := hβ (bv 5)
    generalize hn3 : β (bv 5) = n3 at hb3
    have ht3 : n3 + j2 b3 = bv 5 := by rw [hb3]; abel
    have cn3 : ∀ O, n3 O = bv 5 O - j2 b3 O := fun O => by rw [← ht3]; simp
    have n3_0 : n3 0 = 0 := by rw [cn3]; simp [j2, lin2_apply, bv_apply]
    have n3_1 : n3 1 = -b3 0 := by rw [cn3]; simp [j2, lin2_apply, bv_apply]
    have n3_2 : n3 2 = -b3 1 := by rw [cn3]; simp [j2, lin2_apply, bv_apply]
    have n3_3 : n3 3 = 0 := by rw [cn3]; simp [j2, lin2_apply, bv_apply]
    have n3_4 : n3 4 = 0 := by rw [cn3]; simp [j2, lin2_apply, bv_apply]
    have n3_5 : n3 5 = 1 := by rw [cn3]; simp [j2, lin2_apply, bv_apply]
    let V : Fin 6 → B := ![k0 * n0, k1 * n1, k1 * n2, k2 * n1, k2 * n2, k3 * n3]
    have hV : ∀ t, V t ∈ Set.range fun p : B × B => f (α p.1) (β p.2) := by
      intro t
      fin_cases t
      · exact ⟨(bv 0, bv 0), by simp only [hk0, hn0]; rfl⟩
      · exact ⟨(bv 1, bv 3), by simp only [hk1, hn1]; rfl⟩
      · exact ⟨(bv 1, bv 4), by simp only [hk1, hn2]; rfl⟩
      · exact ⟨(bv 3, bv 3), by simp only [hk2, hn1]; rfl⟩
      · exact ⟨(bv 3, bv 4), by simp only [hk2, hn2]; rfl⟩
      · exact ⟨(bv 5, bv 5), by simp only [hk3, hn3]; rfl⟩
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
        Submodule.span ℂ (Set.range fun p : B × B => f (α p.1) (β p.2)) := by
      apply Submodule.span_mono
      rintro _ ⟨t, rfl⟩
      exact hV t
    have hD := Submodule.finrank_mono hspan
    rw [finrank_span_eq_card hli, Fintype.card_fin] at hD
    exact hD) hr
  rw [hWdim, hW2dim] at key
  exact key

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


theorem upperQ : OpenTanuki.StraightLine.quadraticComplexity
    (OpenTanuki.bilinearPolynomials (upperTriangularMatrixMultiplication 3 ℂ)) ≤ 10 :=
  (quadraticComplexity_bilinearPolynomials_le_bilinearRank _).trans upper

theorem main  :
    OpenTanuki.StraightLine.quadraticComplexity (OpenTanuki.bilinearPolynomials (Catalogue.upperTriangularMatrixMultiplication 3 ℂ)) = 10 := by
  exact le_antisymm upperQ (le_quadraticComplexity_of_forall _ fun r hr => lowerB r (qbridge hr))

end UpperTriangularMatrixAlgebras.R003437