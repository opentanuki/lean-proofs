import Catalogue.So3LieAlgebra
import Catalogue.RankHelpers.FiniteInstances
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Catalogue.StructuredMatMul
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Over every field the bracket of `so(3)`, the cross product in coordinates, has tensor rank five.
Five products suffice: with `m_1 = x_0 y_2`, `m_2 = x_2 y_0`, `m_3 = x_1 (-y_0 + y_1 - y_2)`,
`m_4 = (-x_0 + x_1 - x_2) y_1`, and `m_5 = (x_0 - x_1)(y_1 - y_2)`, the cross product is
`(m_1 + m_4 + m_5, m_2 - m_1, m_1 + m_3 + m_5)`.

Four do not. Restrict the first argument to the plane `u^⊥` of a nonzero `u`, and let `T` be the
terms whose first factor vanishes on that plane. For `x` in the plane the slice `y ↦ x × y` has
kernel spanned by `x`, so the right factors of the remaining terms have no common zero, and if a
single one of them is left out the common zeros `y` of the others satisfy `⟨u, y⟩ = 0`. A dual
basis argument then shows that more than three terms remain, so the decomposition has at least
`|T| + 4` terms. Taking `u` along the first factor of one term gives five. -/

namespace So3LieAlgebra.R010484
open OpenTanuki Catalogue Finset SparseDecomposition

/-- The pairing `⟨x, y⟩ := ∑ i, x_i y_i`. -/
def pr {F : Type*} [Field F] {n : ℕ} (x y : Fin n → F) : F := ∑ i, x i * y i

/-- The standard basis vector `e_i`. -/
def ax {F : Type*} [Field F] {n : ℕ} (i : Fin n) : Fin n → F := fun j => if i = j then 1 else 0

/-- The cross product of two vectors of `F^3`. -/
def cr {F : Type*} [Field F] (x y : Fin 3 → F) : Fin 3 → F :=
  ![x 1 * y 2 - x 2 * y 1, x 2 * y 0 - x 0 * y 2, x 0 * y 1 - x 1 * y 0]

/-- The pairing with `u` as a linear form. -/
def innerLin {F : Type*} [Field F] {n : ℕ} (u : Fin n → F) : (Fin n → F) →ₗ[F] F where
  toFun := pr u
  map_add' x y := by simp [pr, mul_add, Finset.sum_add_distrib]
  map_smul' c x := by simp [pr, Finset.mul_sum, mul_left_comm]

theorem innerLin_apply {F : Type*} [Field F] {n : ℕ} (u x : Fin n → F) :
    innerLin u x = pr u x := rfl

theorem pr_ax {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) (i : Fin n) : pr x (ax i) = x i := by
  simp [pr, ax, mul_ite]

theorem ax_pr {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) (i : Fin n) : pr (ax i) x = x i := by
  simp [pr, ax, ite_mul]

theorem zero_pr {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) : pr 0 x = 0 := by simp [pr]

theorem pr_zero {F : Type*} [Field F] {n : ℕ} (x : Fin n → F) : pr x 0 = 0 := by simp [pr]

theorem pr_comm {F : Type*} [Field F] {n : ℕ} (x y : Fin n → F) : pr x y = pr y x := by
  simp [pr, mul_comm]

theorem pr_smul_left {F : Type*} [Field F] {n : ℕ} (a : F) (x y : Fin n → F) :
    pr (a • x) y = a * pr x y := by
  simp [pr, Finset.mul_sum, mul_assoc]

/-- Linear forms with no common zero on `F^n` number at least `n`. -/
theorem rank_of_pairings {F : Type*} [Field F] {n : ℕ} {ι : Type*} [Fintype ι] (u : ι → Fin n → F)
    (h : ∀ x, (∀ i, pr (u i) x = 0) → x = 0) : n ≤ Fintype.card ι := by
  let f : (Fin n → F) →ₗ[F] (ι → F) := LinearMap.pi fun i => innerLin (u i)
  have hinj : Function.Injective f := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr (fun x hx => h x (fun i => congrFun hx i)))
  simpa [Module.finrank_pi] using LinearMap.finrank_le_finrank_of_injective hinj

/-- Fewer than `n` linear forms on `F^n` have a common nonzero zero. -/
theorem exists_perp {F : Type*} [Field F] {n : ℕ} {ι : Type*} [Fintype ι] (u : ι → Fin n → F)
    (h : Fintype.card ι < n) : ∃ x : Fin n → F, x ≠ 0 ∧ ∀ i, pr (u i) x = 0 := by
  by_contra! he
  exact h.not_ge (rank_of_pairings u (fun x hx => by
    by_contra hn
    obtain ⟨i, hi⟩ := he x hn
    exact hi (hx i)))

/-- Let `b_t` be linear forms on `F^n` with no common zero, and `u ≠ 0` such that the common zeros
of all but one of them are zeros of `u`. Then there are more than `n` of them. -/
theorem excess_of_single {F : Type*} [Field F] {n : ℕ} {ι : Type*} [Fintype ι]
    (b : ι → Fin n → F) (u : Fin n → F)
    (ker : ∀ y, (∀ t, pr (b t) y = 0) → y = 0)
    (single : ∀ i : ι, ∀ y, (∀ j, j ≠ i → pr (b j) y = 0) → pr u y = 0)
    (hu : u ≠ 0) : n < Fintype.card ι := by
  classical
  by_contra! hle
  have he := le_antisymm (rank_of_pairings b ker) hle
  let L := LinearMap.pi (fun i => innerLin (b i))
  have inj : Function.Injective L := LinearMap.ker_eq_bot.mp
    (LinearMap.ker_eq_bot'.mpr (fun y hy => ker y (fun i => congrFun hy i)))
  have hs : Function.Surjective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp [he])).mp inj
  choose v hv using fun i : ι => hs (fun j => if i = j then 1 else 0)
  have hz (i) : innerLin u (v i) = 0 :=
    single i (v i) (fun j h => by
      change L (v i) j = 0
      simp [hv, Ne.symm h])
  apply hu
  funext k
  have rep : (ax k : Fin n → F) = ∑ i, L (ax k) i • v i := by
    apply inj
    rw [map_sum]
    funext j
    simp [Finset.sum_apply, hv, mul_ite]
  change u k = 0
  rw [← pr_ax u k, ← innerLin_apply, rep, map_sum]
  simp [hz]

/-- A bilinear algorithm for the cross product vanishes where every term has a vanishing factor. -/
theorem vanish {F : Type*} [Field F] {r : ℕ} (a b c : Fin r → Fin 3 → F)
    (heval : ∀ x y k, ∑ t, pr (a t) x * pr (b t) y * c t k = cr x y k) (x y : Fin 3 → F)
    (h : ∀ t, pr (a t) x = 0 ∨ pr (b t) y = 0) : cr x y = 0 := by
  funext k
  rw [← heval]
  exact sum_eq_zero (fun t _ => by rcases h t with h | h <;> simp [h])

/-- If `x × y = 0` then the `2 × 2` minors of `x` and `y` vanish. -/
theorem minor {F : Type*} [Field F] (x y : Fin 3 → F) (h : cr x y = 0) (i j : Fin 3) :
    x i * y j = x j * y i := by
  have h₀ := congrFun h 0
  have h₁ := congrFun h 1
  have h₂ := congrFun h 2
  simp [cr, sub_eq_zero] at h₀ h₁ h₂
  fin_cases i <;> fin_cases j <;>
    first | rfl | exact h₀ | exact h₁ | exact h₂ | exact h₀.symm | exact h₁.symm | exact h₂.symm

theorem perp₂ {F : Type*} [Field F] (u v : Fin 3 → F) :
    ∃ x : Fin 3 → F, x ≠ 0 ∧ pr u x = 0 ∧ pr v x = 0 := by
  obtain ⟨x, hx, h⟩ := exists_perp ![u, v] (by simp)
  exact ⟨x, hx, h 0, h 1⟩

/-- If `x × y = 0` for every `x` in the plane `u^⊥`, then `y = 0`. -/
theorem ker {F : Type*} [Field F] (u y : Fin 3 → F) (h : ∀ x, pr u x = 0 → cr x y = 0) :
    y = 0 := by
  funext j
  obtain ⟨x, hx, hu, hj⟩ := perp₂ u (ax j)
  rw [ax_pr] at hj
  by_contra hn
  apply hx
  funext i
  exact (mul_eq_zero.mp ((minor x y (h x hu) i j).trans (by rw [hj, zero_mul]))).resolve_right hn

/-- If `x × y = 0` for every `x` in the line `u^⊥ ∩ v^⊥`, then `⟨u, y⟩ = 0`. -/
theorem single {F : Type*} [Field F] (u v y : Fin 3 → F)
    (h : ∀ x, pr u x = 0 → pr v x = 0 → cr x y = 0) : pr u y = 0 := by
  obtain ⟨x, hx, hu, hv⟩ := perp₂ u v
  by_contra hn
  apply hx
  funext i
  have he : x i * pr u y = y i * pr u x := by
    unfold pr
    rw [mul_sum, mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_left_comm, mul_left_comm (y i)]
    rw [minor x y (h x hu hv) i j, mul_comm (x j)]
  rw [hu, mul_zero] at he
  exact (mul_eq_zero.mp he).resolve_right hn

/-- The terms whose first factor vanishes on the plane `u^⊥` leave at least four others. -/
theorem plane {F : Type*} [Field F] {r : ℕ} (a b c : Fin r → Fin 3 → F)
    (heval : ∀ x y k, ∑ t, pr (a t) x * pr (b t) y * c t k = cr x y k)
    (u : Fin 3 → F) (hu : u ≠ 0) (T : Finset (Fin r))
    (hT : ∀ t ∈ T, ∀ x, pr u x = 0 → pr (a t) x = 0) : T.card + 4 ≤ r := by
  classical
  let R := univ \ T
  have h : 3 < Fintype.card R := by
    apply excess_of_single (fun t : R => b t.val) u _ _ hu
    · intro y hy
      apply ker u y
      intro x hx
      apply vanish a b c heval
      intro t
      by_cases ht : t ∈ T
      · exact .inl (hT t ht x hx)
      exact .inr (hy ⟨t, mem_sdiff.mpr ⟨mem_univ _, ht⟩⟩)
    · intro i y hy
      apply single u (a i.val) y
      intro x hx hi
      apply vanish a b c heval
      intro t
      by_cases ht : t ∈ T
      · exact .inl (hT t ht x hx)
      by_cases he : t = i.val
      · exact .inl (he.symm ▸ hi)
      exact .inr (hy ⟨t, mem_sdiff.mpr ⟨mem_univ _, ht⟩⟩ (fun hh => he (congrArg Subtype.val hh)))
  simp [R] at h
  omega

theorem ray {F : Type*} [Field F] {r : ℕ} (a b c : Fin r → Fin 3 → F)
    (heval : ∀ x y k, ∑ t, pr (a t) x * pr (b t) y * c t k = cr x y k)
    (v : Fin 3 → F) (T : Finset (Fin r)) (hT : ∀ t ∈ T, ∃ e : F, a t = e • v) :
    T.card + 4 ≤ r := by
  by_cases hv : v = 0
  · refine plane a b c heval (ax 0) (fun h => ?_) T ?_
    · have := congrFun h 0
      simp [ax] at this
    intro t ht x _
    obtain ⟨e, he⟩ := hT t ht
    simp [he, hv, zero_pr]
  apply plane a b c heval v hv T
  intro t ht x hx
  obtain ⟨e, he⟩ := hT t ht
  simp [he, hx, pr_smul_left]

/-- Every bilinear algorithm for the cross product over a field has at least five terms. -/
theorem five_le {F : Type*} [Field F] {r : ℕ} (a b c : Fin r → Fin 3 → F)
    (heval : ∀ x y k, ∑ t, pr (a t) x * pr (b t) y * c t k = cr x y k) : 5 ≤ r := by
  have hn := ray a b c heval 0 ∅ (by simp)
  simp at hn
  let i : Fin r := ⟨0, by omega⟩
  have := ray a b c heval (a i) {i} (by simp; exact ⟨1, by simp⟩)
  simpa using this

/-- A decomposition of the Levi-Civita symbol is a bilinear algorithm for the cross product. -/
theorem eval_of_decomposition {F : Type*} [Field F] {r : ℕ}
    (d : Decomposition (So3LieAlgebra.tensor F) r) (x y : Fin 3 → F) (k : Fin 3) :
    ∑ t, pr (d.a t) x * pr (d.b t) y * d.c t k = cr x y k := by
  have h1 : ∑ t, pr (d.a t) x * pr (d.b t) y * d.c t k =
      ∑ i, ∑ j, x i * y j * So3LieAlgebra.tensor F i j k := by
    simp only [d.coefficients, pr, Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  rw [h1]
  fin_cases k <;> simp [Fin.sum_univ_three, So3LieAlgebra.tensor, cr] <;> ring

/-- The Levi-Civita symbol over a commutative ring is the cast of the integer one. -/
theorem tensor_cast (R : Type) [CommRing R] :
    So3LieAlgebra.tensor R = fun a b c => ((So3LieAlgebra.tensor ℤ a b c : ℤ) : R) := by
  funext a b c
  simp only [So3LieAlgebra.tensor]
  split_ifs <;> simp

/-- Five terms of an integer decomposition of the Levi-Civita symbol. -/
def terms : List (Term 3 3 3 ℤ) := [
  ⟨[(0, 1)], [(2, 1)], [(0, 1), (1, -1), (2, 1)]⟩,
  ⟨[(2, 1)], [(0, 1)], [(1, 1)]⟩,
  ⟨[(1, 1)], [(0, -1), (1, 1), (2, -1)], [(2, 1)]⟩,
  ⟨[(0, -1), (1, 1), (2, -1)], [(1, 1)], [(0, 1)]⟩,
  ⟨[(0, 1), (1, -1)], [(1, 1), (2, -1)], [(0, 1), (2, 1)]⟩]

/-- The sparse checker accepts the terms. -/
theorem checked : check terms (StructuredMatMul.denseSlices fun i j o =>
    1 * So3LieAlgebra.tensor ℤ i j o) = true := by
  decide +kernel

theorem main (R : Type) [Field R] :
    OpenTanuki.bilinearRank (Catalogue.so3LieBracket R) = 5 := by
  change algebraRank R (StructAlg R (So3LieAlgebra.tensor R)) = 5
  rw [OpenTanuki.Phase1.algebraRank_structAlg]
  apply le_antisymm
  · rw [tensor_cast]
    exact StructuredMatMul.tensorRank_le_of_check _ 1 terms checked R (by simp)
  · obtain ⟨d⟩ := hasDecomposition_tensorRank (So3LieAlgebra.tensor R)
    exact five_le d.a d.b d.c (eval_of_decomposition d)

end So3LieAlgebra.R010484