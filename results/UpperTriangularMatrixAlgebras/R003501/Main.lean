import Catalogue.UpperTriangularMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.UniformSubstitution
import OpenTanuki.Algebra.QuadraticAlderStrassen
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic

/-! Multiplication of upper triangular `4 × 4` matrices over the complex numbers needs at least `17`
nonscalar products. Move the algebra to its coordinates and let `W` be the span of `E_14`, `E_24`,
`E_34` in the first argument and `W'` the span of `E_12`, `E_13`, `E_14`, `E_23` in the second, so that
`W W' = 0`. Killing the products whose factors do not vanish on a complement of `W × W'` removes
`3 + 4` of them, and the polar values of the rest contain `(E_ij - w_ij)(E_kl - w'_kl)` with
`w_ij ∈ W`, `w'_kl ∈ W'`. Ten of these form a unitriangular system in the ten coordinates, so at
least `3 + 4 + 10` products are needed. A program needs as many products as a quadratic
algorithm. -/

namespace UpperTriangularMatrixAlgebras.R003501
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
def pos : Fin 10 → Fin 4 × Fin 4 := ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]

theorem pos_le : ∀ I : Fin 10, (pos I).1 ≤ (pos I).2 := by decide

theorem upperCoord_pos : ∀ I : Fin 10, upperCoord 4 (pos I).1 (pos I).2 (pos_le I) = I := by decide

theorem pos_upperCoord : ∀ (i j : Fin 4) (h : i ≤ j), pos (upperCoord 4 i j h) = (i, j) := by decide

/-- The structure constants of `T_4` in the coordinates `pos`. -/
def ttab (P Q O : Fin 10) : ℤ :=
  if (pos P).2 = (pos Q).1 ∧ (pos O).1 = (pos P).1 ∧ (pos O).2 = (pos Q).2 then 1 else 0

abbrev B := StructAlg ℂ (fun P Q O : Fin 10 => ((ttab P Q O : ℤ) : ℂ))

set_option linter.unusedSimpArgs false in
theorem mul0 (x y : B) : (x * y) 0 = x 0 * y 0 := by
  rw [StructAlg.mul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ttab, pos]
  simp [add_assoc]

set_option linter.unusedSimpArgs false in
theorem mul1 (x y : B) : (x * y) 1 = x 0 * y 1 + x 1 * y 4 := by
  rw [StructAlg.mul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ttab, pos]
  simp [add_assoc]

set_option linter.unusedSimpArgs false in
theorem mul2 (x y : B) : (x * y) 2 = x 0 * y 2 + x 1 * y 5 + x 2 * y 7 := by
  rw [StructAlg.mul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ttab, pos]
  simp [add_assoc]

set_option linter.unusedSimpArgs false in
theorem mul3 (x y : B) : (x * y) 3 = x 0 * y 3 + x 1 * y 6 + x 2 * y 8 + x 3 * y 9 := by
  rw [StructAlg.mul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ttab, pos]
  simp [add_assoc]

set_option linter.unusedSimpArgs false in
theorem mul4 (x y : B) : (x * y) 4 = x 4 * y 4 := by
  rw [StructAlg.mul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ttab, pos]
  simp [add_assoc]

set_option linter.unusedSimpArgs false in
theorem mul5 (x y : B) : (x * y) 5 = x 4 * y 5 + x 5 * y 7 := by
  rw [StructAlg.mul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ttab, pos]
  simp [add_assoc]

set_option linter.unusedSimpArgs false in
theorem mul6 (x y : B) : (x * y) 6 = x 4 * y 6 + x 5 * y 8 + x 6 * y 9 := by
  rw [StructAlg.mul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ttab, pos]
  simp [add_assoc]

set_option linter.unusedSimpArgs false in
theorem mul7 (x y : B) : (x * y) 7 = x 7 * y 7 := by
  rw [StructAlg.mul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ttab, pos]
  simp [add_assoc]

set_option linter.unusedSimpArgs false in
theorem mul8 (x y : B) : (x * y) 8 = x 7 * y 8 + x 8 * y 9 := by
  rw [StructAlg.mul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ttab, pos]
  simp [add_assoc]

set_option linter.unusedSimpArgs false in
theorem mul9 (x y : B) : (x * y) 9 = x 9 * y 9 := by
  rw [StructAlg.mul_apply]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, ttab, pos]
  simp [add_assoc]


abbrev TT := UpperTriangularMatrixAlgebras 4 ℂ

theorem low (x : TT) (i j : Fin 4) (h : j < i) : (x : Matrix (Fin 4) (Fin 4) ℂ) i j = 0 :=
  x.2 h

/-- The upper triangular matrix with the coordinates `v`. -/
def ofCoords (v : B) : TT :=
  ⟨Matrix.of fun i j => if h : i ≤ j then v (upperCoord 4 i j h) else 0, fun i j h => by
    show (if h' : i ≤ j then v (upperCoord 4 i j h') else 0) = 0
    split_ifs with h'
    · exact absurd h' (not_le.mpr h)
    · rfl⟩

/-- Coordinates of an upper triangular matrix. -/
def coordsE : TT ≃ₗ[ℂ] B where
  toFun x := fun P => (x : Matrix (Fin 4) (Fin 4) ℂ) (pos P).1 (pos P).2
  invFun := ofCoords
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    apply Subtype.ext
    ext i j
    change (if h : i ≤ j then _ else 0) = _
    split_ifs with h
    · show (x : Matrix (Fin 4) (Fin 4) ℂ) (pos (upperCoord 4 i j h)).1 (pos (upperCoord 4 i j h)).2 = _
      rw [pos_upperCoord]
    · exact (low x i j (not_le.mp h)).symm
  right_inv v := by
    funext P
    change (if h : (pos P).1 ≤ (pos P).2 then v (upperCoord 4 _ _ h) else 0) = v P
    split_ifs with h
    · exact congrArg v (upperCoord_pos P)
    · exact absurd (pos_le P) h

theorem coordsE_apply (x : TT) (P : Fin 10) :
    coordsE x P = (x : Matrix (Fin 4) (Fin 4) ℂ) (pos P).1 (pos P).2 := rfl

theorem entry_mul (x y : TT) (i k : Fin 4) :
    ((x * y : TT) : Matrix (Fin 4) (Fin 4) ℂ) i k =
      ∑ j, (x : Matrix (Fin 4) (Fin 4) ℂ) i j * (y : Matrix (Fin 4) (Fin 4) ℂ) j k := rfl

set_option linter.unusedSimpArgs false in
theorem coordsE_mul (x y : TT) : coordsE x * coordsE y = coordsE (x * y) := by

  funext P
  fin_cases P

  · change (coordsE x * coordsE y) 0 = coordsE (x * y) 0
    rw [mul0]
    simp only [coordsE_apply, entry_mul, pos, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [add_assoc, low x 1 0 (by decide), low y 1 0 (by decide), low x 2 0 (by decide), low y 2 0 (by decide), low x 2 1 (by decide), low y 2 1 (by decide), low x 3 0 (by decide), low y 3 0 (by decide), low x 3 1 (by decide), low y 3 1 (by decide), low x 3 2 (by decide), low y 3 2 (by decide)]

  · change (coordsE x * coordsE y) 1 = coordsE (x * y) 1
    rw [mul1]
    simp only [coordsE_apply, entry_mul, pos, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [add_assoc, low x 1 0 (by decide), low y 1 0 (by decide), low x 2 0 (by decide), low y 2 0 (by decide), low x 2 1 (by decide), low y 2 1 (by decide), low x 3 0 (by decide), low y 3 0 (by decide), low x 3 1 (by decide), low y 3 1 (by decide), low x 3 2 (by decide), low y 3 2 (by decide)]

  · change (coordsE x * coordsE y) 2 = coordsE (x * y) 2
    rw [mul2]
    simp only [coordsE_apply, entry_mul, pos, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [add_assoc, low x 1 0 (by decide), low y 1 0 (by decide), low x 2 0 (by decide), low y 2 0 (by decide), low x 2 1 (by decide), low y 2 1 (by decide), low x 3 0 (by decide), low y 3 0 (by decide), low x 3 1 (by decide), low y 3 1 (by decide), low x 3 2 (by decide), low y 3 2 (by decide)]

  · change (coordsE x * coordsE y) 3 = coordsE (x * y) 3
    rw [mul3]
    simp only [coordsE_apply, entry_mul, pos, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [add_assoc, low x 1 0 (by decide), low y 1 0 (by decide), low x 2 0 (by decide), low y 2 0 (by decide), low x 2 1 (by decide), low y 2 1 (by decide), low x 3 0 (by decide), low y 3 0 (by decide), low x 3 1 (by decide), low y 3 1 (by decide), low x 3 2 (by decide), low y 3 2 (by decide)]

  · change (coordsE x * coordsE y) 4 = coordsE (x * y) 4
    rw [mul4]
    simp only [coordsE_apply, entry_mul, pos, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [add_assoc, low x 1 0 (by decide), low y 1 0 (by decide), low x 2 0 (by decide), low y 2 0 (by decide), low x 2 1 (by decide), low y 2 1 (by decide), low x 3 0 (by decide), low y 3 0 (by decide), low x 3 1 (by decide), low y 3 1 (by decide), low x 3 2 (by decide), low y 3 2 (by decide)]

  · change (coordsE x * coordsE y) 5 = coordsE (x * y) 5
    rw [mul5]
    simp only [coordsE_apply, entry_mul, pos, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [add_assoc, low x 1 0 (by decide), low y 1 0 (by decide), low x 2 0 (by decide), low y 2 0 (by decide), low x 2 1 (by decide), low y 2 1 (by decide), low x 3 0 (by decide), low y 3 0 (by decide), low x 3 1 (by decide), low y 3 1 (by decide), low x 3 2 (by decide), low y 3 2 (by decide)]

  · change (coordsE x * coordsE y) 6 = coordsE (x * y) 6
    rw [mul6]
    simp only [coordsE_apply, entry_mul, pos, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [add_assoc, low x 1 0 (by decide), low y 1 0 (by decide), low x 2 0 (by decide), low y 2 0 (by decide), low x 2 1 (by decide), low y 2 1 (by decide), low x 3 0 (by decide), low y 3 0 (by decide), low x 3 1 (by decide), low y 3 1 (by decide), low x 3 2 (by decide), low y 3 2 (by decide)]

  · change (coordsE x * coordsE y) 7 = coordsE (x * y) 7
    rw [mul7]
    simp only [coordsE_apply, entry_mul, pos, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [add_assoc, low x 1 0 (by decide), low y 1 0 (by decide), low x 2 0 (by decide), low y 2 0 (by decide), low x 2 1 (by decide), low y 2 1 (by decide), low x 3 0 (by decide), low y 3 0 (by decide), low x 3 1 (by decide), low y 3 1 (by decide), low x 3 2 (by decide), low y 3 2 (by decide)]

  · change (coordsE x * coordsE y) 8 = coordsE (x * y) 8
    rw [mul8]
    simp only [coordsE_apply, entry_mul, pos, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [add_assoc, low x 1 0 (by decide), low y 1 0 (by decide), low x 2 0 (by decide), low y 2 0 (by decide), low x 2 1 (by decide), low y 2 1 (by decide), low x 3 0 (by decide), low y 3 0 (by decide), low x 3 1 (by decide), low y 3 1 (by decide), low x 3 2 (by decide), low y 3 2 (by decide)]

  · change (coordsE x * coordsE y) 9 = coordsE (x * y) 9
    rw [mul9]
    simp only [coordsE_apply, entry_mul, pos, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [add_assoc, low x 1 0 (by decide), low y 1 0 (by decide), low x 2 0 (by decide), low y 2 0 (by decide), low x 2 1 (by decide), low y 2 1 (by decide), low x 3 0 (by decide), low y 3 0 (by decide), low x 3 1 (by decide), low y 3 1 (by decide), low x 3 2 (by decide), low y 3 2 (by decide)]


/-- `∑ c_t • u_t` for 3 vectors as a linear map of `c`. -/
noncomputable def lin3 {V : Type*} [AddCommGroup V] [Module ℂ V] (u0 u1 u2 : V) :
    (Fin 3 → ℂ) →ₗ[ℂ] V :=
  (LinearMap.proj (0 : Fin 3) : (Fin 3 → ℂ) →ₗ[ℂ] ℂ).smulRight u0 +
    (LinearMap.proj (1 : Fin 3) : (Fin 3 → ℂ) →ₗ[ℂ] ℂ).smulRight u1 +
    (LinearMap.proj (2 : Fin 3) : (Fin 3 → ℂ) →ₗ[ℂ] ℂ).smulRight u2

theorem lin3_apply {V : Type*} [AddCommGroup V] [Module ℂ V] (u0 u1 u2 : V) (c : Fin 3 → ℂ) :
    lin3 u0 u1 u2 c = c 0 • u0 + c 1 • u1 + c 2 • u2 := rfl


/-- `∑ c_t • u_t` for 4 vectors as a linear map of `c`. -/
noncomputable def lin4 {V : Type*} [AddCommGroup V] [Module ℂ V] (u0 u1 u2 u3 : V) :
    (Fin 4 → ℂ) →ₗ[ℂ] V :=
  (LinearMap.proj (0 : Fin 4) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ).smulRight u0 +
    (LinearMap.proj (1 : Fin 4) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ).smulRight u1 +
    (LinearMap.proj (2 : Fin 4) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ).smulRight u2 +
    (LinearMap.proj (3 : Fin 4) : (Fin 4 → ℂ) →ₗ[ℂ] ℂ).smulRight u3

theorem lin4_apply {V : Type*} [AddCommGroup V] [Module ℂ V] (u0 u1 u2 u3 : V) (c : Fin 4 → ℂ) :
    lin4 u0 u1 u2 u3 c = c 0 • u0 + c 1 • u1 + c 2 • u2 + c 3 • u3 := rfl


/-- `∑ c_t • u_t` for 6 vectors as a linear map of `c`. -/
noncomputable def lin6 {V : Type*} [AddCommGroup V] [Module ℂ V] (u0 u1 u2 u3 u4 u5 : V) :
    (Fin 6 → ℂ) →ₗ[ℂ] V :=
  (LinearMap.proj (0 : Fin 6) : (Fin 6 → ℂ) →ₗ[ℂ] ℂ).smulRight u0 +
    (LinearMap.proj (1 : Fin 6) : (Fin 6 → ℂ) →ₗ[ℂ] ℂ).smulRight u1 +
    (LinearMap.proj (2 : Fin 6) : (Fin 6 → ℂ) →ₗ[ℂ] ℂ).smulRight u2 +
    (LinearMap.proj (3 : Fin 6) : (Fin 6 → ℂ) →ₗ[ℂ] ℂ).smulRight u3 +
    (LinearMap.proj (4 : Fin 6) : (Fin 6 → ℂ) →ₗ[ℂ] ℂ).smulRight u4 +
    (LinearMap.proj (5 : Fin 6) : (Fin 6 → ℂ) →ₗ[ℂ] ℂ).smulRight u5

theorem lin6_apply {V : Type*} [AddCommGroup V] [Module ℂ V] (u0 u1 u2 u3 u4 u5 : V) (c : Fin 6 → ℂ) :
    lin6 u0 u1 u2 u3 u4 u5 c = c 0 • u0 + c 1 • u1 + c 2 • u2 + c 3 • u3 + c 4 • u4 + c 5 • u5 := rfl


/-- `∑ c_t • u_t` for 7 vectors as a linear map of `c`. -/
noncomputable def lin7 {V : Type*} [AddCommGroup V] [Module ℂ V] (u0 u1 u2 u3 u4 u5 u6 : V) :
    (Fin 7 → ℂ) →ₗ[ℂ] V :=
  (LinearMap.proj (0 : Fin 7) : (Fin 7 → ℂ) →ₗ[ℂ] ℂ).smulRight u0 +
    (LinearMap.proj (1 : Fin 7) : (Fin 7 → ℂ) →ₗ[ℂ] ℂ).smulRight u1 +
    (LinearMap.proj (2 : Fin 7) : (Fin 7 → ℂ) →ₗ[ℂ] ℂ).smulRight u2 +
    (LinearMap.proj (3 : Fin 7) : (Fin 7 → ℂ) →ₗ[ℂ] ℂ).smulRight u3 +
    (LinearMap.proj (4 : Fin 7) : (Fin 7 → ℂ) →ₗ[ℂ] ℂ).smulRight u4 +
    (LinearMap.proj (5 : Fin 7) : (Fin 7 → ℂ) →ₗ[ℂ] ℂ).smulRight u5 +
    (LinearMap.proj (6 : Fin 7) : (Fin 7 → ℂ) →ₗ[ℂ] ℂ).smulRight u6

theorem lin7_apply {V : Type*} [AddCommGroup V] [Module ℂ V] (u0 u1 u2 u3 u4 u5 u6 : V) (c : Fin 7 → ℂ) :
    lin7 u0 u1 u2 u3 u4 u5 u6 c = c 0 • u0 + c 1 • u1 + c 2 • u2 + c 3 • u3 + c 4 • u4 + c 5 • u5 + c 6 • u6 := rfl


/-- The basis vector of index `P`. -/
def bv (P : Fin 10) : B := fun O => if P = O then 1 else 0

theorem bv_apply (P O : Fin 10) : bv P O = if P = O then 1 else 0 := rfl

theorem finrank_B : finrank ℂ B = 10 := finrank_eq_of_basis (StructAlg.basis : Basis (Fin 10) ℂ B)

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
theorem qbridge {r : ℕ} (h : QuadraticAlgorithmWithin (upperTriangularMatrixMultiplication 4 ℂ) r) :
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
theorem lowerB (r : ℕ) (hr : QuadraticAlgorithmWithin (LinearMap.mul ℂ B) r) : 17 ≤ r := by
  set f := LinearMap.mul ℂ B
  have hf : ∀ x y, f x y = x * y := fun _ _ => rfl
  let jW : (Fin 3 → ℂ) →ₗ[ℂ] B := lin3 (bv 3) (bv 6) (bv 8)
  have hjinj : Function.Injective jW := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have h0 := congrFun hv 3
    have h1 := congrFun hv 6
    have h2 := congrFun hv 8
    simp only [jW, lin3_apply, StructAlg.add_apply, StructAlg.smul_apply, bv_apply,
      StructAlg.zero_apply] at h0 h1 h2
    simp at h0 h1 h2
    funext i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
  have hWdim : finrank ℂ (LinearMap.range jW) = 3 := by
    rw [LinearMap.finrank_range_of_inj hjinj, Module.finrank_fin_fun]
  let j2 : (Fin 4 → ℂ) →ₗ[ℂ] B := lin4 (bv 1) (bv 2) (bv 3) (bv 5)
  have hj2inj : Function.Injective j2 := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro v hv
    rw [LinearMap.mem_ker] at hv
    have h0 := congrFun hv 1
    have h1 := congrFun hv 2
    have h2 := congrFun hv 3
    have h3 := congrFun hv 5
    simp only [j2, lin4_apply, StructAlg.add_apply, StructAlg.smul_apply, bv_apply,
      StructAlg.zero_apply] at h0 h1 h2 h3
    simp at h0 h1 h2 h3
    funext i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
  have hW2dim : finrank ℂ (LinearMap.range j2) = 4 := by
    rw [LinearMap.finrank_range_of_inj hj2inj, Module.finrank_fin_fun]
  have hWW : ∀ w ∈ LinearMap.range jW, ∀ w' ∈ LinearMap.range j2, f w w' = 0 := by
    rintro _ ⟨v, rfl⟩ _ ⟨v', rfl⟩
    rw [hf]
    refine StructAlg.ext fun O => ?_
    fin_cases O <;> simp [mul0, mul1, mul2, mul3, mul4, mul5, mul6, mul7, mul8, mul9, jW, j2, lin3_apply, lin4_apply, bv_apply]
  have hW : ∀ w ∈ LinearMap.range jW, (∀ y, f w y = 0) → w = 0 := by
    rintro _ ⟨v, rfl⟩ hv
    have g3 : jW v * bv 9 = 0 := hv (bv 9)
    have h0 := congrFun g3 3
    have h1 := congrFun g3 6
    have h2 := congrFun g3 8
    change _ = (0 : ℂ) at h0 h1 h2
    simp only [mul0, mul1, mul2, mul3, mul4, mul5, mul6, mul7, mul8, mul9, jW, lin3_apply, StructAlg.add_apply, StructAlg.smul_apply, bv_apply] at h0 h1 h2
    simp at h0 h1 h2
    have : v = 0 := by
      funext i
      fin_cases i
      · simpa using h0
      · simpa using h1
      · simpa using h2
    rw [this, map_zero]
  have hW' : ∀ w' ∈ LinearMap.range j2, (∀ x, f x w' = 0) → w' = 0 := by
    rintro _ ⟨v, rfl⟩ hv
    have g0 : bv 0 * j2 v = 0 := hv (bv 0)
    have g1 : bv 4 * j2 v = 0 := hv (bv 4)
    have h0 := congrFun g0 1
    have h1 := congrFun g0 2
    have h2 := congrFun g0 3
    have h3 := congrFun g1 5
    change _ = (0 : ℂ) at h0 h1 h2 h3
    simp only [mul0, mul1, mul2, mul3, mul4, mul5, mul6, mul7, mul8, mul9, j2, lin4_apply, StructAlg.add_apply, StructAlg.smul_apply, bv_apply] at h0 h1 h2 h3
    simp at h0 h1 h2 h3
    have : v = 0 := by
      funext i
      fin_cases i
      · simpa using h0
      · simpa using h1
      · simpa using h2
      · simpa using h3
    rw [this, map_zero]
  have key := quad_complement_prod f (LinearMap.range jW) (LinearMap.range j2) hWW hW hW' (s := 10)
    (fun α β hα hβ => by
    obtain ⟨a0, ha0⟩ := hα (bv 0)
    generalize hk0 : α (bv 0) = k0 at ha0
    have hs0 : k0 + jW a0 = bv 0 := by rw [ha0]; abel
    have ck0 : ∀ O, k0 O = bv 0 O - jW a0 O := fun O => by rw [← hs0]; simp
    have k0_0 : k0 0 = 1 := by rw [ck0]; simp [jW, lin3_apply, bv_apply]
    have k0_1 : k0 1 = 0 := by rw [ck0]; simp [jW, lin3_apply, bv_apply]
    have k0_2 : k0 2 = 0 := by rw [ck0]; simp [jW, lin3_apply, bv_apply]
    have k0_3 : k0 3 = -a0 0 := by rw [ck0]; simp [jW, lin3_apply, bv_apply]
    have k0_4 : k0 4 = 0 := by rw [ck0]; simp [jW, lin3_apply, bv_apply]
    have k0_5 : k0 5 = 0 := by rw [ck0]; simp [jW, lin3_apply, bv_apply]
    have k0_6 : k0 6 = -a0 1 := by rw [ck0]; simp [jW, lin3_apply, bv_apply]
    have k0_7 : k0 7 = 0 := by rw [ck0]; simp [jW, lin3_apply, bv_apply]
    have k0_8 : k0 8 = -a0 2 := by rw [ck0]; simp [jW, lin3_apply, bv_apply]
    have k0_9 : k0 9 = 0 := by rw [ck0]; simp [jW, lin3_apply, bv_apply]
    obtain ⟨a1, ha1⟩ := hα (bv 1)
    generalize hk1 : α (bv 1) = k1 at ha1
    have hs1 : k1 + jW a1 = bv 1 := by rw [ha1]; abel
    have ck1 : ∀ O, k1 O = bv 1 O - jW a1 O := fun O => by rw [← hs1]; simp
    have k1_0 : k1 0 = 0 := by rw [ck1]; simp [jW, lin3_apply, bv_apply]
    have k1_1 : k1 1 = 1 := by rw [ck1]; simp [jW, lin3_apply, bv_apply]
    have k1_2 : k1 2 = 0 := by rw [ck1]; simp [jW, lin3_apply, bv_apply]
    have k1_3 : k1 3 = -a1 0 := by rw [ck1]; simp [jW, lin3_apply, bv_apply]
    have k1_4 : k1 4 = 0 := by rw [ck1]; simp [jW, lin3_apply, bv_apply]
    have k1_5 : k1 5 = 0 := by rw [ck1]; simp [jW, lin3_apply, bv_apply]
    have k1_6 : k1 6 = -a1 1 := by rw [ck1]; simp [jW, lin3_apply, bv_apply]
    have k1_7 : k1 7 = 0 := by rw [ck1]; simp [jW, lin3_apply, bv_apply]
    have k1_8 : k1 8 = -a1 2 := by rw [ck1]; simp [jW, lin3_apply, bv_apply]
    have k1_9 : k1 9 = 0 := by rw [ck1]; simp [jW, lin3_apply, bv_apply]
    obtain ⟨a2, ha2⟩ := hα (bv 2)
    generalize hk2 : α (bv 2) = k2 at ha2
    have hs2 : k2 + jW a2 = bv 2 := by rw [ha2]; abel
    have ck2 : ∀ O, k2 O = bv 2 O - jW a2 O := fun O => by rw [← hs2]; simp
    have k2_0 : k2 0 = 0 := by rw [ck2]; simp [jW, lin3_apply, bv_apply]
    have k2_1 : k2 1 = 0 := by rw [ck2]; simp [jW, lin3_apply, bv_apply]
    have k2_2 : k2 2 = 1 := by rw [ck2]; simp [jW, lin3_apply, bv_apply]
    have k2_3 : k2 3 = -a2 0 := by rw [ck2]; simp [jW, lin3_apply, bv_apply]
    have k2_4 : k2 4 = 0 := by rw [ck2]; simp [jW, lin3_apply, bv_apply]
    have k2_5 : k2 5 = 0 := by rw [ck2]; simp [jW, lin3_apply, bv_apply]
    have k2_6 : k2 6 = -a2 1 := by rw [ck2]; simp [jW, lin3_apply, bv_apply]
    have k2_7 : k2 7 = 0 := by rw [ck2]; simp [jW, lin3_apply, bv_apply]
    have k2_8 : k2 8 = -a2 2 := by rw [ck2]; simp [jW, lin3_apply, bv_apply]
    have k2_9 : k2 9 = 0 := by rw [ck2]; simp [jW, lin3_apply, bv_apply]
    obtain ⟨a3, ha3⟩ := hα (bv 4)
    generalize hk3 : α (bv 4) = k3 at ha3
    have hs3 : k3 + jW a3 = bv 4 := by rw [ha3]; abel
    have ck3 : ∀ O, k3 O = bv 4 O - jW a3 O := fun O => by rw [← hs3]; simp
    have k3_0 : k3 0 = 0 := by rw [ck3]; simp [jW, lin3_apply, bv_apply]
    have k3_1 : k3 1 = 0 := by rw [ck3]; simp [jW, lin3_apply, bv_apply]
    have k3_2 : k3 2 = 0 := by rw [ck3]; simp [jW, lin3_apply, bv_apply]
    have k3_3 : k3 3 = -a3 0 := by rw [ck3]; simp [jW, lin3_apply, bv_apply]
    have k3_4 : k3 4 = 1 := by rw [ck3]; simp [jW, lin3_apply, bv_apply]
    have k3_5 : k3 5 = 0 := by rw [ck3]; simp [jW, lin3_apply, bv_apply]
    have k3_6 : k3 6 = -a3 1 := by rw [ck3]; simp [jW, lin3_apply, bv_apply]
    have k3_7 : k3 7 = 0 := by rw [ck3]; simp [jW, lin3_apply, bv_apply]
    have k3_8 : k3 8 = -a3 2 := by rw [ck3]; simp [jW, lin3_apply, bv_apply]
    have k3_9 : k3 9 = 0 := by rw [ck3]; simp [jW, lin3_apply, bv_apply]
    obtain ⟨a4, ha4⟩ := hα (bv 5)
    generalize hk4 : α (bv 5) = k4 at ha4
    have hs4 : k4 + jW a4 = bv 5 := by rw [ha4]; abel
    have ck4 : ∀ O, k4 O = bv 5 O - jW a4 O := fun O => by rw [← hs4]; simp
    have k4_0 : k4 0 = 0 := by rw [ck4]; simp [jW, lin3_apply, bv_apply]
    have k4_1 : k4 1 = 0 := by rw [ck4]; simp [jW, lin3_apply, bv_apply]
    have k4_2 : k4 2 = 0 := by rw [ck4]; simp [jW, lin3_apply, bv_apply]
    have k4_3 : k4 3 = -a4 0 := by rw [ck4]; simp [jW, lin3_apply, bv_apply]
    have k4_4 : k4 4 = 0 := by rw [ck4]; simp [jW, lin3_apply, bv_apply]
    have k4_5 : k4 5 = 1 := by rw [ck4]; simp [jW, lin3_apply, bv_apply]
    have k4_6 : k4 6 = -a4 1 := by rw [ck4]; simp [jW, lin3_apply, bv_apply]
    have k4_7 : k4 7 = 0 := by rw [ck4]; simp [jW, lin3_apply, bv_apply]
    have k4_8 : k4 8 = -a4 2 := by rw [ck4]; simp [jW, lin3_apply, bv_apply]
    have k4_9 : k4 9 = 0 := by rw [ck4]; simp [jW, lin3_apply, bv_apply]
    obtain ⟨a5, ha5⟩ := hα (bv 7)
    generalize hk5 : α (bv 7) = k5 at ha5
    have hs5 : k5 + jW a5 = bv 7 := by rw [ha5]; abel
    have ck5 : ∀ O, k5 O = bv 7 O - jW a5 O := fun O => by rw [← hs5]; simp
    have k5_0 : k5 0 = 0 := by rw [ck5]; simp [jW, lin3_apply, bv_apply]
    have k5_1 : k5 1 = 0 := by rw [ck5]; simp [jW, lin3_apply, bv_apply]
    have k5_2 : k5 2 = 0 := by rw [ck5]; simp [jW, lin3_apply, bv_apply]
    have k5_3 : k5 3 = -a5 0 := by rw [ck5]; simp [jW, lin3_apply, bv_apply]
    have k5_4 : k5 4 = 0 := by rw [ck5]; simp [jW, lin3_apply, bv_apply]
    have k5_5 : k5 5 = 0 := by rw [ck5]; simp [jW, lin3_apply, bv_apply]
    have k5_6 : k5 6 = -a5 1 := by rw [ck5]; simp [jW, lin3_apply, bv_apply]
    have k5_7 : k5 7 = 1 := by rw [ck5]; simp [jW, lin3_apply, bv_apply]
    have k5_8 : k5 8 = -a5 2 := by rw [ck5]; simp [jW, lin3_apply, bv_apply]
    have k5_9 : k5 9 = 0 := by rw [ck5]; simp [jW, lin3_apply, bv_apply]
    obtain ⟨a6, ha6⟩ := hα (bv 9)
    generalize hk6 : α (bv 9) = k6 at ha6
    have hs6 : k6 + jW a6 = bv 9 := by rw [ha6]; abel
    have ck6 : ∀ O, k6 O = bv 9 O - jW a6 O := fun O => by rw [← hs6]; simp
    have k6_0 : k6 0 = 0 := by rw [ck6]; simp [jW, lin3_apply, bv_apply]
    have k6_1 : k6 1 = 0 := by rw [ck6]; simp [jW, lin3_apply, bv_apply]
    have k6_2 : k6 2 = 0 := by rw [ck6]; simp [jW, lin3_apply, bv_apply]
    have k6_3 : k6 3 = -a6 0 := by rw [ck6]; simp [jW, lin3_apply, bv_apply]
    have k6_4 : k6 4 = 0 := by rw [ck6]; simp [jW, lin3_apply, bv_apply]
    have k6_5 : k6 5 = 0 := by rw [ck6]; simp [jW, lin3_apply, bv_apply]
    have k6_6 : k6 6 = -a6 1 := by rw [ck6]; simp [jW, lin3_apply, bv_apply]
    have k6_7 : k6 7 = 0 := by rw [ck6]; simp [jW, lin3_apply, bv_apply]
    have k6_8 : k6 8 = -a6 2 := by rw [ck6]; simp [jW, lin3_apply, bv_apply]
    have k6_9 : k6 9 = 1 := by rw [ck6]; simp [jW, lin3_apply, bv_apply]
    obtain ⟨b0, hb0⟩ := hβ (bv 0)
    generalize hn0 : β (bv 0) = n0 at hb0
    have ht0 : n0 + j2 b0 = bv 0 := by rw [hb0]; abel
    have cn0 : ∀ O, n0 O = bv 0 O - j2 b0 O := fun O => by rw [← ht0]; simp
    have n0_0 : n0 0 = 1 := by rw [cn0]; simp [j2, lin4_apply, bv_apply]
    have n0_1 : n0 1 = -b0 0 := by rw [cn0]; simp [j2, lin4_apply, bv_apply]
    have n0_2 : n0 2 = -b0 1 := by rw [cn0]; simp [j2, lin4_apply, bv_apply]
    have n0_3 : n0 3 = -b0 2 := by rw [cn0]; simp [j2, lin4_apply, bv_apply]
    have n0_4 : n0 4 = 0 := by rw [cn0]; simp [j2, lin4_apply, bv_apply]
    have n0_5 : n0 5 = -b0 3 := by rw [cn0]; simp [j2, lin4_apply, bv_apply]
    have n0_6 : n0 6 = 0 := by rw [cn0]; simp [j2, lin4_apply, bv_apply]
    have n0_7 : n0 7 = 0 := by rw [cn0]; simp [j2, lin4_apply, bv_apply]
    have n0_8 : n0 8 = 0 := by rw [cn0]; simp [j2, lin4_apply, bv_apply]
    have n0_9 : n0 9 = 0 := by rw [cn0]; simp [j2, lin4_apply, bv_apply]
    obtain ⟨b1, hb1⟩ := hβ (bv 4)
    generalize hn1 : β (bv 4) = n1 at hb1
    have ht1 : n1 + j2 b1 = bv 4 := by rw [hb1]; abel
    have cn1 : ∀ O, n1 O = bv 4 O - j2 b1 O := fun O => by rw [← ht1]; simp
    have n1_0 : n1 0 = 0 := by rw [cn1]; simp [j2, lin4_apply, bv_apply]
    have n1_1 : n1 1 = -b1 0 := by rw [cn1]; simp [j2, lin4_apply, bv_apply]
    have n1_2 : n1 2 = -b1 1 := by rw [cn1]; simp [j2, lin4_apply, bv_apply]
    have n1_3 : n1 3 = -b1 2 := by rw [cn1]; simp [j2, lin4_apply, bv_apply]
    have n1_4 : n1 4 = 1 := by rw [cn1]; simp [j2, lin4_apply, bv_apply]
    have n1_5 : n1 5 = -b1 3 := by rw [cn1]; simp [j2, lin4_apply, bv_apply]
    have n1_6 : n1 6 = 0 := by rw [cn1]; simp [j2, lin4_apply, bv_apply]
    have n1_7 : n1 7 = 0 := by rw [cn1]; simp [j2, lin4_apply, bv_apply]
    have n1_8 : n1 8 = 0 := by rw [cn1]; simp [j2, lin4_apply, bv_apply]
    have n1_9 : n1 9 = 0 := by rw [cn1]; simp [j2, lin4_apply, bv_apply]
    obtain ⟨b2, hb2⟩ := hβ (bv 6)
    generalize hn2 : β (bv 6) = n2 at hb2
    have ht2 : n2 + j2 b2 = bv 6 := by rw [hb2]; abel
    have cn2 : ∀ O, n2 O = bv 6 O - j2 b2 O := fun O => by rw [← ht2]; simp
    have n2_0 : n2 0 = 0 := by rw [cn2]; simp [j2, lin4_apply, bv_apply]
    have n2_1 : n2 1 = -b2 0 := by rw [cn2]; simp [j2, lin4_apply, bv_apply]
    have n2_2 : n2 2 = -b2 1 := by rw [cn2]; simp [j2, lin4_apply, bv_apply]
    have n2_3 : n2 3 = -b2 2 := by rw [cn2]; simp [j2, lin4_apply, bv_apply]
    have n2_4 : n2 4 = 0 := by rw [cn2]; simp [j2, lin4_apply, bv_apply]
    have n2_5 : n2 5 = -b2 3 := by rw [cn2]; simp [j2, lin4_apply, bv_apply]
    have n2_6 : n2 6 = 1 := by rw [cn2]; simp [j2, lin4_apply, bv_apply]
    have n2_7 : n2 7 = 0 := by rw [cn2]; simp [j2, lin4_apply, bv_apply]
    have n2_8 : n2 8 = 0 := by rw [cn2]; simp [j2, lin4_apply, bv_apply]
    have n2_9 : n2 9 = 0 := by rw [cn2]; simp [j2, lin4_apply, bv_apply]
    obtain ⟨b3, hb3⟩ := hβ (bv 7)
    generalize hn3 : β (bv 7) = n3 at hb3
    have ht3 : n3 + j2 b3 = bv 7 := by rw [hb3]; abel
    have cn3 : ∀ O, n3 O = bv 7 O - j2 b3 O := fun O => by rw [← ht3]; simp
    have n3_0 : n3 0 = 0 := by rw [cn3]; simp [j2, lin4_apply, bv_apply]
    have n3_1 : n3 1 = -b3 0 := by rw [cn3]; simp [j2, lin4_apply, bv_apply]
    have n3_2 : n3 2 = -b3 1 := by rw [cn3]; simp [j2, lin4_apply, bv_apply]
    have n3_3 : n3 3 = -b3 2 := by rw [cn3]; simp [j2, lin4_apply, bv_apply]
    have n3_4 : n3 4 = 0 := by rw [cn3]; simp [j2, lin4_apply, bv_apply]
    have n3_5 : n3 5 = -b3 3 := by rw [cn3]; simp [j2, lin4_apply, bv_apply]
    have n3_6 : n3 6 = 0 := by rw [cn3]; simp [j2, lin4_apply, bv_apply]
    have n3_7 : n3 7 = 1 := by rw [cn3]; simp [j2, lin4_apply, bv_apply]
    have n3_8 : n3 8 = 0 := by rw [cn3]; simp [j2, lin4_apply, bv_apply]
    have n3_9 : n3 9 = 0 := by rw [cn3]; simp [j2, lin4_apply, bv_apply]
    obtain ⟨b4, hb4⟩ := hβ (bv 8)
    generalize hn4 : β (bv 8) = n4 at hb4
    have ht4 : n4 + j2 b4 = bv 8 := by rw [hb4]; abel
    have cn4 : ∀ O, n4 O = bv 8 O - j2 b4 O := fun O => by rw [← ht4]; simp
    have n4_0 : n4 0 = 0 := by rw [cn4]; simp [j2, lin4_apply, bv_apply]
    have n4_1 : n4 1 = -b4 0 := by rw [cn4]; simp [j2, lin4_apply, bv_apply]
    have n4_2 : n4 2 = -b4 1 := by rw [cn4]; simp [j2, lin4_apply, bv_apply]
    have n4_3 : n4 3 = -b4 2 := by rw [cn4]; simp [j2, lin4_apply, bv_apply]
    have n4_4 : n4 4 = 0 := by rw [cn4]; simp [j2, lin4_apply, bv_apply]
    have n4_5 : n4 5 = -b4 3 := by rw [cn4]; simp [j2, lin4_apply, bv_apply]
    have n4_6 : n4 6 = 0 := by rw [cn4]; simp [j2, lin4_apply, bv_apply]
    have n4_7 : n4 7 = 0 := by rw [cn4]; simp [j2, lin4_apply, bv_apply]
    have n4_8 : n4 8 = 1 := by rw [cn4]; simp [j2, lin4_apply, bv_apply]
    have n4_9 : n4 9 = 0 := by rw [cn4]; simp [j2, lin4_apply, bv_apply]
    obtain ⟨b5, hb5⟩ := hβ (bv 9)
    generalize hn5 : β (bv 9) = n5 at hb5
    have ht5 : n5 + j2 b5 = bv 9 := by rw [hb5]; abel
    have cn5 : ∀ O, n5 O = bv 9 O - j2 b5 O := fun O => by rw [← ht5]; simp
    have n5_0 : n5 0 = 0 := by rw [cn5]; simp [j2, lin4_apply, bv_apply]
    have n5_1 : n5 1 = -b5 0 := by rw [cn5]; simp [j2, lin4_apply, bv_apply]
    have n5_2 : n5 2 = -b5 1 := by rw [cn5]; simp [j2, lin4_apply, bv_apply]
    have n5_3 : n5 3 = -b5 2 := by rw [cn5]; simp [j2, lin4_apply, bv_apply]
    have n5_4 : n5 4 = 0 := by rw [cn5]; simp [j2, lin4_apply, bv_apply]
    have n5_5 : n5 5 = -b5 3 := by rw [cn5]; simp [j2, lin4_apply, bv_apply]
    have n5_6 : n5 6 = 0 := by rw [cn5]; simp [j2, lin4_apply, bv_apply]
    have n5_7 : n5 7 = 0 := by rw [cn5]; simp [j2, lin4_apply, bv_apply]
    have n5_8 : n5 8 = 0 := by rw [cn5]; simp [j2, lin4_apply, bv_apply]
    have n5_9 : n5 9 = 1 := by rw [cn5]; simp [j2, lin4_apply, bv_apply]
    let V : Fin 10 → B := ![k0 * n0, k1 * n1, k2 * n3, k1 * n2, k3 * n1, k4 * n3, k3 * n2, k5 * n3, k5 * n4, k6 * n5]
    have hV : ∀ t, V t ∈ Set.range fun p : B × B => f (α p.1) (β p.2) := by
      intro t
      fin_cases t
      · exact ⟨(bv 0, bv 0), by simp only [hk0, hn0]; rfl⟩
      · exact ⟨(bv 1, bv 4), by simp only [hk1, hn1]; rfl⟩
      · exact ⟨(bv 2, bv 7), by simp only [hk2, hn3]; rfl⟩
      · exact ⟨(bv 1, bv 6), by simp only [hk1, hn2]; rfl⟩
      · exact ⟨(bv 4, bv 4), by simp only [hk3, hn1]; rfl⟩
      · exact ⟨(bv 5, bv 7), by simp only [hk4, hn3]; rfl⟩
      · exact ⟨(bv 4, bv 6), by simp only [hk3, hn2]; rfl⟩
      · exact ⟨(bv 7, bv 7), by simp only [hk5, hn3]; rfl⟩
      · exact ⟨(bv 7, bv 8), by simp only [hk5, hn4]; rfl⟩
      · exact ⟨(bv 9, bv 9), by simp only [hk6, hn5]; rfl⟩
    have hli : LinearIndependent ℂ V := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc' : c 0 • (k0 * n0) + c 1 • (k1 * n1) + c 2 • (k2 * n3) + c 3 • (k1 * n2) + c 4 • (k3 * n1) + c 5 • (k4 * n3) + c 6 • (k3 * n2) + c 7 • (k5 * n3) + c 8 • (k5 * n4) + c 9 • (k6 * n5) = 0 := by
        simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hc
        simpa [V, add_assoc] using hc
      have q0 := congrFun hc' 0
      have q1 := congrFun hc' 1
      have q2 := congrFun hc' 2
      have q3 := congrFun hc' 3
      have q4 := congrFun hc' 4
      have q5 := congrFun hc' 5
      have q6 := congrFun hc' 6
      have q7 := congrFun hc' 7
      have q8 := congrFun hc' 8
      have q9 := congrFun hc' 9
      simp only [StructAlg.add_apply, StructAlg.smul_apply, StructAlg.zero_apply, mul0, mul1, mul2, mul3, mul4, mul5, mul6, mul7, mul8, mul9] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9
      simp only [k0_0, k0_1, k0_2, k0_3, k0_4, k0_5, k0_6, k0_7, k0_8, k0_9, k1_0, k1_1, k1_2, k1_3, k1_4, k1_5, k1_6, k1_7, k1_8, k1_9, k2_0, k2_1, k2_2, k2_3, k2_4, k2_5, k2_6, k2_7, k2_8, k2_9, k3_0, k3_1, k3_2, k3_3, k3_4, k3_5, k3_6, k3_7, k3_8, k3_9, k4_0, k4_1, k4_2, k4_3, k4_4, k4_5, k4_6, k4_7, k4_8, k4_9, k5_0, k5_1, k5_2, k5_3, k5_4, k5_5, k5_6, k5_7, k5_8, k5_9, k6_0, k6_1, k6_2, k6_3, k6_4, k6_5, k6_6, k6_7, k6_8, k6_9, n0_0, n0_1, n0_2, n0_3, n0_4, n0_5, n0_6, n0_7, n0_8, n0_9, n1_0, n1_1, n1_2, n1_3, n1_4, n1_5, n1_6, n1_7, n1_8, n1_9, n2_0, n2_1, n2_2, n2_3, n2_4, n2_5, n2_6, n2_7, n2_8, n2_9, n3_0, n3_1, n3_2, n3_3, n3_4, n3_5, n3_6, n3_7, n3_8, n3_9, n4_0, n4_1, n4_2, n4_3, n4_4, n4_5, n4_6, n4_7, n4_8, n4_9, n5_0, n5_1, n5_2, n5_3, n5_4, n5_5, n5_6, n5_7, n5_8, n5_9] at q0 q1 q2 q3 q4 q5 q6 q7 q8 q9
      have c0 : c 0 = 0 := by linear_combination (1) * q0
      have c1 : c 1 = 0 := by linear_combination (b0 0) * q0 + (1) * q1
      have c2 : c 2 = 0 := by linear_combination (b0 0*b1 3 + b0 1 + b0 2*b2 3) * q0 + (b1 3) * q1 + (1) * q2 + (b2 3) * q3 + (a6 0*b2 3) * q9
      have c3 : c 3 = 0 := by linear_combination (b0 2) * q0 + (1) * q3 + (a6 0) * q9
      have c4 : c 4 = 0 := by linear_combination (1) * q4
      have c5 : c 5 = 0 := by linear_combination (b1 3) * q4 + (1) * q5 + (b2 3) * q6 + (a6 1*b2 3) * q9
      have c6 : c 6 = 0 := by linear_combination (1) * q6 + (a6 1) * q9
      have c7 : c 7 = 0 := by linear_combination (1) * q7
      have c8 : c 8 = 0 := by linear_combination (1) * q8 + (a6 2) * q9
      have c9 : c 9 = 0 := by linear_combination (1) * q9
      intro i
      fin_cases i
      · exact c0
      · exact c1
      · exact c2
      · exact c3
      · exact c4
      · exact c5
      · exact c6
      · exact c7
      · exact c8
      · exact c9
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

theorem main  :
    17 ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.upperTriangularMatrixMultiplication 4 ℂ)) := by
  exact le_multiplicativeComplexity_of_forall _ fun r hr => lowerB r (qbridge hr)

end UpperTriangularMatrixAlgebras.R003501