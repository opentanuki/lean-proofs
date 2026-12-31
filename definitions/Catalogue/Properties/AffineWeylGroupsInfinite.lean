import Catalogue.AffineWeylGroups
import Catalogue.Properties.CoxeterGroups

/-! The affine Weyl groups are infinite (record O000881).

* `infinite_of_radical`: a Coxeter group `W_M` is infinite when its geometric representation has a
  vector `δ ≠ 0` with `B(e_s, δ) = 0` for every generator `s`. Such a `δ` is fixed by `W_M`, so if
  `W_M` were finite, averaging a linear form `λ` with `λ(δ) ≠ 0` over `W_M` would give an invariant
  form `ψ` with `ψ(δ) ≠ 0`; but `σ_s e_s = -e_s` forces `ψ(e_s) = 0` for every `s`, so `ψ = 0`.
* `coxeterForm_nullVector`: for every irreducible reduced root system `Φ`, the vector whose
  coordinates are the marks of the extended Dynkin diagram times the root lengths lies in the
  radical of the form `B` of the affine Coxeter matrix.
* `infinite`: the affine Weyl group of `Φ` is infinite. -/

namespace Catalogue.Properties.AffineWeylGroupsInfinite

open Catalogue Catalogue.CoxeterGroups SplitSimpleLieAlgebras Real Finset

section General

variable {B : Type*} (M : CoxeterMatrix B)

/-- The geometric representation of the Coxeter group `W_M`. -/
noncomputable abbrev geomRep : M.Group →* (Module.End ℝ (B →₀ ℝ))ˣ :=
  M.toCoxeterSystem.lift ⟨reflectionUnit M, isLiftable_reflectionUnit M⟩

/-- The geometric representation sends the generator `s_i` to the reflection `σ_i`. -/
theorem geomRep_simple (i : B) :
    ((geomRep M (M.toCoxeterSystem.simple i) : (Module.End ℝ (B →₀ ℝ))ˣ) :
      Module.End ℝ (B →₀ ℝ)) = coxeterReflection M i :=
  congrArg Units.val (M.toCoxeterSystem.lift_apply_simple (isLiftable_reflectionUnit M) i)

/-- Let `δ` be a vector with `B(e_i, δ) = 0` for every `i`. Then every element of `W_M` fixes `δ`
in the geometric representation. -/
theorem geomRep_apply_of_radical (δ : B →₀ ℝ) (hδ : ∀ i, coxeterForm M i δ = 0) (w : M.Group) :
    ((geomRep M w : (Module.End ℝ (B →₀ ℝ))ˣ) : Module.End ℝ (B →₀ ℝ)) δ = δ := by
  induction w using M.toCoxeterSystem.simple_induction with
  | simple i => rw [geomRep_simple, coxeterReflection_apply, hδ i, mul_zero, zero_smul, sub_zero]
  | one => simp
  | mul w w' hw hw' => rw [map_mul, Units.val_mul, Module.End.mul_apply, hw', hw]

/-- The reflection `σ_i` sends `e_i` to `-e_i`. -/
theorem coxeterReflection_single_self (i : B) :
    coxeterReflection M i (Finsupp.single i 1) = -Finsupp.single i 1 := by
  rw [coxeterReflection_apply, coxeterForm_single, coxeterCos_self]
  module

/-- Let `M` be a Coxeter matrix on a set `S`, and let `δ ≠ 0` be a vector of the geometric
representation with `B(e_s, δ) = 0` for every `s ∈ S`. Then the Coxeter group `W_M` is infinite. -/
theorem infinite_of_radical (δ : B →₀ ℝ) (hδ0 : δ ≠ 0) (hδ : ∀ i, coxeterForm M i δ = 0) :
    Infinite (CoxeterGroups M) := by
  rw [← not_finite_iff_infinite]
  intro hfin
  have := Fintype.ofFinite (CoxeterGroups M)
  obtain ⟨j, hj⟩ : ∃ j, δ j ≠ 0 := by
    by_contra h
    exact hδ0 (Finsupp.ext fun j => not_not.mp fun hj => h ⟨j, hj⟩)
  let ρ : M.Group → Module.End ℝ (B →₀ ℝ) := fun w => ((geomRep M w : (Module.End ℝ (B →₀ ℝ))ˣ) :
    Module.End ℝ (B →₀ ℝ))
  let ψ : (B →₀ ℝ) →ₗ[ℝ] ℝ := ∑ w : M.Group, (Finsupp.lapply j).comp (ρ w)
  have hψ : ∀ v, ψ v = ∑ w : M.Group, ρ w v j := fun v => by
    simp only [ψ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply, Finsupp.lapply_apply]
  have hinv : ∀ u v, ψ (ρ u v) = ψ v := by
    intro u v
    rw [hψ, hψ]
    refine Fintype.sum_equiv (Equiv.mulRight u) _ _ fun w => ?_
    simp [ρ, map_mul, Units.val_mul, Module.End.mul_apply]
  have he : ∀ i, ψ (Finsupp.single i 1) = 0 := by
    intro i
    have h := hinv (M.toCoxeterSystem.simple i) (Finsupp.single i 1)
    rw [show ρ (M.toCoxeterSystem.simple i) = coxeterReflection M i from geomRep_simple M i,
      coxeterReflection_single_self, map_neg] at h
    linarith
  have hψ0 : ψ = 0 := Finsupp.lhom_ext fun i a => by
    rw [show Finsupp.single i a = a • Finsupp.single i 1 by simp, map_smul, he, smul_zero,
      LinearMap.zero_apply]
  have hδψ : ψ δ = Fintype.card M.Group * δ j := by
    rw [hψ]
    simp [ρ, geomRep_apply_of_radical M δ hδ]
  rw [hψ0, LinearMap.zero_apply] at hδψ
  exact hj ((mul_eq_zero.mp hδψ.symm).resolve_left (by exact_mod_cast Fintype.card_ne_zero))

/-- Let `S` be finite, and let `δ` be the vector with coordinates `f`. Then
`B(e_i, δ) = -∑_j f(j) c_{ij}`. -/
theorem coxeterForm_equivFunOnFinite [Fintype B] (i : B) (f : B → ℝ) :
    coxeterForm M i (Finsupp.equivFunOnFinite.symm f) =
      -∑ j, f j * coxeterCos M i j := by
  rw [coxeterForm, Finsupp.linearCombination_apply, Finsupp.sum_fintype _ _ (fun j => by simp)]
  simp [Finset.sum_neg_distrib]

end General

/-! ### Edge cosines -/

/-- The cosine `c(m) ≔ cos(π / m)` of an entry `m` of a Coxeter matrix, with `c(0) ≔ 1`. -/
noncomputable def edgeCos (m : ℕ) : ℝ := if m = 0 then 1 else Real.cos (π / m)

/-- The cosine `c_{ij}` of a Coxeter matrix is the edge cosine of the entry `M_{ij}`. -/
theorem coxeterCos_eq_edgeCos {B : Type*} (M : CoxeterMatrix B) (i j : B) :
    coxeterCos M i j = edgeCos (M i j) := rfl

/-- The edge cosines of the entries `0` (infinite), `1`, `2`, `3`, `4`, and `6`. -/
theorem edgeCos_zero : edgeCos 0 = 1 := by simp [edgeCos]

theorem edgeCos_one : edgeCos 1 = -1 := by simp [edgeCos]

theorem edgeCos_two : edgeCos 2 = 0 := by simp [edgeCos]

theorem edgeCos_three : edgeCos 3 = 1 / 2 := by simp [edgeCos]

theorem edgeCos_four : edgeCos 4 = √2 / 2 := by simp [edgeCos]

theorem edgeCos_six : edgeCos 6 = √3 / 2 := by simp [edgeCos]

/-! ### The entries of the affine Coxeter matrices -/

/-- The entry `(a, b)` of the Coxeter matrix of the extended Dynkin diagram of `Φ`, for nodes
given as natural numbers. -/
def entry (Φ : CartanType) (a b : ℕ) : ℕ :=
  if a = b then 1 else LieGroups.affineEdge Φ (min a b) (max a b)

/-- The entry of the affine Coxeter matrix of `Φ` at two nodes is `entry Φ` at their indices. -/
theorem affineCoxeterMatrix_apply (Φ : CartanType) (i j : Fin (Φ.rank + 1)) :
    LieGroups.affineCoxeterMatrix Φ i j = entry Φ i j := by
  simp only [LieGroups.affineCoxeterMatrix, entry, Fin.val_inj]
  rfl

/-- Let `g` be a function on the nodes. Then `-B(e_i, δ)` for the vector `δ` with coordinates `g`
is the sum of `g(b) c(m_{ib})` over the nodes `b`. -/
theorem coxeterForm_affine (Φ : CartanType) (g : ℕ → ℝ) (i : Fin (Φ.rank + 1)) :
    coxeterForm (LieGroups.affineCoxeterMatrix Φ) i
        (Finsupp.equivFunOnFinite.symm fun j => g j) =
      -∑ b ∈ range (Φ.rank + 1), g b * edgeCos (entry Φ i b) := by
  rw [coxeterForm_equivFunOnFinite]
  congr 1
  simp only [coxeterCos_eq_edgeCos, affineCoxeterMatrix_apply]
  exact Fin.sum_univ_eq_sum_range (fun b => g b * edgeCos (entry Φ i b)) _

/-- A sum over `0, …, n - 1` of a function that vanishes outside `S ⊆ {0, …, n - 1}` is its sum
over `S`. -/
theorem sum_range_eq_sum_of_vanish {G : ℕ → ℝ} {n : ℕ} (S : Finset ℕ) (hS : ∀ b ∈ S, b < n)
    (h : ∀ b < n, b ∉ S → G b = 0) : ∑ b ∈ range n, G b = ∑ b ∈ S, G b :=
  (Finset.sum_subset (fun b hb => mem_range.mpr (hS b hb))
    fun b hb hbS => h b (mem_range.mp hb) hbS).symm

/-- Closes membership goals for small finite sets of natural numbers. -/
macro "set_tac" : tactic =>
  `(tactic| first | (simp; done) | (simp <;> omega))

/-- Evaluates a function defined by cases on natural numbers. -/
macro "val_tac" : tactic =>
  `(tactic| (split_ifs <;> first | rfl | contradiction | (exfalso; omega) |
    (simp only [false_or, or_false, false_and, and_false, true_or, or_true, true_and, and_true,
      not_or, not_true_eq_false, not_false_eq_true] at * <;> omega)))

/-- Evaluates an entry of an affine Coxeter matrix from linear conditions on the nodes. -/
macro "entry_tac" : tactic =>
  `(tactic| (simp only [entry, LieGroups.affineEdge, Nat.min_def, Nat.max_def] <;> split_ifs <;>
    first | omega | contradiction | (simp only [false_or, or_false, false_and, and_false, true_or, or_true, true_and, and_true,
      not_or, not_true_eq_false, not_false_eq_true] at * <;> omega)))

/-! ### The classical types -/

/-- Let the entries `m_{ab}` be `2` for the nodes `b` outside `S`. Then the row sum of
`g(b) c(m_{ab})` over all nodes is its sum over `S`. -/
theorem rowSum_eq (Φ : CartanType) (g : ℕ → ℝ) {n a : ℕ} (S : Finset ℕ) (hS : ∀ b ∈ S, b < n)
    (h : ∀ b < n, b ∉ S → entry Φ a b = 2) :
    ∑ b ∈ range n, g b * edgeCos (entry Φ a b) = ∑ b ∈ S, g b * edgeCos (entry Φ a b) :=
  sum_range_eq_sum_of_vanish S hS fun b hb hbS => by rw [h b hb hbS, edgeCos_two, mul_zero]

/-- `√2 · √2 = 2`. -/
theorem sqrt_two_mul_self : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)

/-- `√3 · √3 = 3`. -/
theorem sqrt_three_mul_self : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)

/-- Type `Ã_l`: the vector `(1, …, 1)` is in the radical. -/
theorem rowSum_A (l : ℕ) (hl : 1 ≤ l) (a : ℕ) (ha : a < l + 1) :
    ∑ b ∈ range (l + 1), (fun _ => (1 : ℝ)) b * edgeCos (entry (.A l hl) a b) = 0 := by
  rcases Nat.lt_or_ge l 2 with h1 | h2
  · obtain rfl : l = 1 := by omega
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · rw [show entry (.A 1 hl) 0 0 = 1 by entry_tac, show entry (.A 1 hl) 0 1 = 0 by entry_tac,
        edgeCos_one, edgeCos_zero]
      norm_num
    · rw [show entry (.A 1 hl) 1 0 = 0 by entry_tac, show entry (.A 1 hl) 1 1 = 1 by entry_tac,
        edgeCos_one, edgeCos_zero]
      norm_num
  · rcases (show a = 0 ∨ a = l ∨ (0 < a ∧ a < l) by omega) with rfl | hal | ⟨h0, hal⟩
    · rw [rowSum_eq _ _ {0, 1, l} (by set_tac) (fun b hb hbS => by
          simp only [mem_insert, mem_singleton, not_or] at hbS
          entry_tac),
        sum_insert (by set_tac), sum_insert (by set_tac), sum_singleton,
        show entry (.A l hl) 0 0 = 1 by entry_tac, show entry (.A l hl) 0 1 = 3 by entry_tac,
        show entry (.A l hl) 0 l = 3 by entry_tac, edgeCos_one, edgeCos_three]
      norm_num
    · subst a
      rw [rowSum_eq _ _ {0, l - 1, l} (by set_tac) (fun b hb hbS => by
          simp only [mem_insert, mem_singleton, not_or] at hbS
          entry_tac),
        sum_insert (by set_tac), sum_insert (by set_tac), sum_singleton,
        show entry (.A l hl) l 0 = 3 by entry_tac, show entry (.A l hl) l (l - 1) = 3 by entry_tac,
        show entry (.A l hl) l l = 1 by entry_tac, edgeCos_one, edgeCos_three]
      norm_num
    · rw [rowSum_eq _ _ {a - 1, a, a + 1} (by set_tac) (fun b hb hbS => by
          simp only [mem_insert, mem_singleton, not_or] at hbS
          entry_tac),
        sum_insert (by set_tac), sum_insert (by set_tac), sum_singleton,
        show entry (.A l hl) a (a - 1) = 3 by entry_tac, show entry (.A l hl) a a = 1 by entry_tac,
        show entry (.A l hl) a (a + 1) = 3 by entry_tac, edgeCos_one, edgeCos_three]
      norm_num

/-- The coordinates of the null vector for `B̃_l`: `1, √2, 1` for `l = 2`, and
`1, 1, 2, …, 2, √2` for `l ≥ 3`. -/
noncomputable def gB (l b : ℕ) : ℝ :=
  if l = 2 then (if b = 1 then √2 else 1) else if b ≤ 1 then 1 else if b < l then 2 else √2

/-- Type `B̃_l`: the vector `gB l` is in the radical. -/
theorem rowSum_B (l : ℕ) (hl : 2 ≤ l) (a : ℕ) (ha : a < l + 1) :
    ∑ b ∈ range (l + 1), gB l b * edgeCos (entry (.B l hl) a b) = 0 := by
  rcases Nat.lt_or_ge l 3 with h1 | h3
  · obtain rfl : l = 2 := by omega
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 by omega) with rfl | rfl | rfl
    · rw [rowSum_eq _ _ {0, 1} (by set_tac) (fun b hb hbS => by
          simp only [mem_insert, mem_singleton, not_or] at hbS
          entry_tac),
        sum_insert (by set_tac), sum_singleton,
        show entry (.B 2 hl) 0 0 = 1 by entry_tac, show entry (.B 2 hl) 0 1 = 4 by entry_tac,
        edgeCos_one, edgeCos_four]
      simp only [gB]
      norm_num
      linear_combination sqrt_two_mul_self / 2
    · rw [rowSum_eq _ _ {0, 1, 2} (by set_tac) (fun b hb hbS => by
          simp only [mem_insert, mem_singleton, not_or] at hbS
          entry_tac),
        sum_insert (by set_tac), sum_insert (by set_tac), sum_singleton,
        show entry (.B 2 hl) 1 0 = 4 by entry_tac, show entry (.B 2 hl) 1 1 = 1 by entry_tac,
        show entry (.B 2 hl) 1 2 = 4 by entry_tac, edgeCos_one, edgeCos_four]
      simp only [gB]
      norm_num
      ring
    · rw [rowSum_eq _ _ {1, 2} (by set_tac) (fun b hb hbS => by
          simp only [mem_insert, mem_singleton, not_or] at hbS
          entry_tac),
        sum_insert (by set_tac), sum_singleton,
        show entry (.B 2 hl) 2 1 = 4 by entry_tac, show entry (.B 2 hl) 2 2 = 1 by entry_tac,
        edgeCos_one, edgeCos_four]
      simp only [gB]
      norm_num
      linear_combination sqrt_two_mul_self / 2
  · have hl2 : l ≠ 2 := by omega
    have g0 : gB l 0 = 1 := by simp only [gB]; val_tac
    have g1 : gB l 1 = 1 := by simp only [gB]; val_tac
    have gl : gB l l = √2 := by simp only [gB]; val_tac
    have gmid : ∀ b, 2 ≤ b → b < l → gB l b = 2 := fun b hb2 hbl => by simp only [gB]; val_tac
    rcases (show a = 0 ∨ a = 1 ∨ a = 2 ∨ a = l ∨ (3 ≤ a ∧ a + 1 = l) ∨ (3 ≤ a ∧ a + 2 ≤ l) by omega)
      with rfl | rfl | rfl | hal | ⟨h3a, hal⟩ | ⟨h3a, hal⟩
    · rw [rowSum_eq _ _ {0, 2} (by set_tac) (fun b hb hbS => by
          simp only [mem_insert, mem_singleton, not_or] at hbS
          entry_tac),
        sum_insert (by set_tac), sum_singleton,
        show entry (.B l hl) 0 0 = 1 by entry_tac, show entry (.B l hl) 0 2 = 3 by entry_tac,
        edgeCos_one, edgeCos_three, g0, gmid 2 le_rfl (by omega)]
      norm_num
    · rw [rowSum_eq _ _ {1, 2} (by set_tac) (fun b hb hbS => by
          simp only [mem_insert, mem_singleton, not_or] at hbS
          entry_tac),
        sum_insert (by set_tac), sum_singleton,
        show entry (.B l hl) 1 1 = 1 by entry_tac, show entry (.B l hl) 1 2 = 3 by entry_tac,
        edgeCos_one, edgeCos_three, g1, gmid 2 le_rfl (by omega)]
      norm_num
    · rw [rowSum_eq _ _ {0, 1, 2, 3} (by set_tac) (fun b hb hbS => by
          simp only [mem_insert, mem_singleton, not_or] at hbS
          entry_tac),
        sum_insert (by set_tac), sum_insert (by set_tac), sum_insert (by set_tac), sum_singleton,
        show entry (.B l hl) 2 0 = 3 by entry_tac, show entry (.B l hl) 2 1 = 3 by entry_tac,
        show entry (.B l hl) 2 2 = 1 by entry_tac, edgeCos_one, edgeCos_three, g0, g1,
        gmid 2 le_rfl (by omega)]
      rcases Nat.lt_or_ge l 4 with h4 | h4
      · obtain rfl : l = 3 := by omega
        rw [show entry (.B 3 hl) 2 3 = 4 by entry_tac, edgeCos_four, gl]
        linear_combination sqrt_two_mul_self / 2
      · rw [show entry (.B l hl) 2 3 = 3 by entry_tac, edgeCos_three, gmid 3 (by omega) (by omega)]
        norm_num
    · subst a
      rw [rowSum_eq _ _ {l - 1, l} (by set_tac) (fun b hb hbS => by
          simp only [mem_insert, mem_singleton, not_or] at hbS
          entry_tac),
        sum_insert (by set_tac), sum_singleton,
        show entry (.B l hl) l (l - 1) = 4 by entry_tac, show entry (.B l hl) l l = 1 by entry_tac,
        edgeCos_one, edgeCos_four, gl, gmid (l - 1) (by omega) (by omega)]
      ring
    · rw [rowSum_eq _ _ {a - 1, a, a + 1} (by set_tac) (fun b hb hbS => by
          simp only [mem_insert, mem_singleton, not_or] at hbS
          entry_tac),
        sum_insert (by set_tac), sum_insert (by set_tac), sum_singleton,
        show entry (.B l hl) a (a - 1) = 3 by entry_tac, show entry (.B l hl) a a = 1 by entry_tac,
        show entry (.B l hl) a (a + 1) = 4 by entry_tac, edgeCos_one, edgeCos_three, edgeCos_four,
        gmid (a - 1) (by omega) (by omega), gmid a (by omega) (by omega),
        show a + 1 = l by omega, gl]
      linear_combination sqrt_two_mul_self / 2
    · rw [rowSum_eq _ _ {a - 1, a, a + 1} (by set_tac) (fun b hb hbS => by
          simp only [mem_insert, mem_singleton, not_or] at hbS
          entry_tac),
        sum_insert (by set_tac), sum_insert (by set_tac), sum_singleton,
        show entry (.B l hl) a (a - 1) = 3 by entry_tac, show entry (.B l hl) a a = 1 by entry_tac,
        show entry (.B l hl) a (a + 1) = 3 by entry_tac, edgeCos_one, edgeCos_three,
        gmid (a - 1) (by omega) (by omega), gmid a (by omega) (by omega),
        gmid (a + 1) (by omega) (by omega)]
      norm_num

/-- The coordinates of the null vector for `C̃_l`: `1, √2, …, √2, 1`. -/
noncomputable def gC (l b : ℕ) : ℝ := if b = 0 ∨ b = l then 1 else √2

/-- Type `C̃_l`: the vector `gC l` is in the radical. -/
theorem rowSum_C (l : ℕ) (hl : 3 ≤ l) (a : ℕ) (ha : a < l + 1) :
    ∑ b ∈ range (l + 1), gC l b * edgeCos (entry (.C l hl) a b) = 0 := by
  have g0 : gC l 0 = 1 := by simp only [gC]; val_tac
  have gl : gC l l = 1 := by simp only [gC]; val_tac
  have gmid : ∀ b, 1 ≤ b → b < l → gC l b = √2 := fun b hb1 hbl => by simp only [gC]; val_tac
  rcases (show a = 0 ∨ a = l ∨ a = 1 ∨ (2 ≤ a ∧ a + 1 = l) ∨ (2 ≤ a ∧ a + 2 ≤ l) by omega)
    with rfl | hal | rfl | ⟨h2a, hal⟩ | ⟨h2a, hal⟩
  · rw [rowSum_eq _ _ {0, 1} (by set_tac) (fun b hb hbS => by
        simp only [mem_insert, mem_singleton, not_or] at hbS
        entry_tac),
      sum_insert (by set_tac), sum_singleton,
      show entry (.C l hl) 0 0 = 1 by entry_tac, show entry (.C l hl) 0 1 = 4 by entry_tac,
      edgeCos_one, edgeCos_four, g0, gmid 1 le_rfl (by omega)]
    linear_combination sqrt_two_mul_self / 2
  · subst a
    rw [rowSum_eq _ _ {l - 1, l} (by set_tac) (fun b hb hbS => by
        simp only [mem_insert, mem_singleton, not_or] at hbS
        entry_tac),
      sum_insert (by set_tac), sum_singleton,
      show entry (.C l hl) l (l - 1) = 4 by entry_tac, show entry (.C l hl) l l = 1 by entry_tac,
      edgeCos_one, edgeCos_four, gl, gmid (l - 1) (by omega) (by omega)]
    linear_combination sqrt_two_mul_self / 2
  · rw [rowSum_eq _ _ {0, 1, 2} (by set_tac) (fun b hb hbS => by
        simp only [mem_insert, mem_singleton, not_or] at hbS
        entry_tac),
      sum_insert (by set_tac), sum_insert (by set_tac), sum_singleton,
      show entry (.C l hl) 1 0 = 4 by entry_tac, show entry (.C l hl) 1 1 = 1 by entry_tac,
      show entry (.C l hl) 1 2 = 3 by entry_tac, edgeCos_one, edgeCos_three, edgeCos_four, g0,
      gmid 1 le_rfl (by omega), gmid 2 (by omega) (by omega)]
    ring
  · rw [rowSum_eq _ _ {a - 1, a, a + 1} (by set_tac) (fun b hb hbS => by
        simp only [mem_insert, mem_singleton, not_or] at hbS
        entry_tac),
      sum_insert (by set_tac), sum_insert (by set_tac), sum_singleton,
      show entry (.C l hl) a (a - 1) = 3 by entry_tac, show entry (.C l hl) a a = 1 by entry_tac,
      show entry (.C l hl) a (a + 1) = 4 by entry_tac, edgeCos_one, edgeCos_three, edgeCos_four,
      gmid (a - 1) (by omega) (by omega), gmid a (by omega) (by omega),
      show a + 1 = l by omega, gl]
    ring
  · rw [rowSum_eq _ _ {a - 1, a, a + 1} (by set_tac) (fun b hb hbS => by
        simp only [mem_insert, mem_singleton, not_or] at hbS
        entry_tac),
      sum_insert (by set_tac), sum_insert (by set_tac), sum_singleton,
      show entry (.C l hl) a (a - 1) = 3 by entry_tac, show entry (.C l hl) a a = 1 by entry_tac,
      show entry (.C l hl) a (a + 1) = 3 by entry_tac, edgeCos_one, edgeCos_three,
      gmid (a - 1) (by omega) (by omega), gmid a (by omega) (by omega),
      gmid (a + 1) (by omega) (by omega)]
    ring

/-- The coordinates of the null vector for `D̃_l`: `1` at the four end nodes `0, 1, l - 1, l`
and `2` at the others. -/
noncomputable def gD (l b : ℕ) : ℝ := if b ≤ 1 ∨ l ≤ b + 1 then 1 else 2

/-- Type `D̃_l`: the vector `gD l` is in the radical. -/
theorem rowSum_D (l : ℕ) (hl : 4 ≤ l) (a : ℕ) (ha : a < l + 1) :
    ∑ b ∈ range (l + 1), gD l b * edgeCos (entry (.D l hl) a b) = 0 := by
  have gend : ∀ b, (b ≤ 1 ∨ l ≤ b + 1) → gD l b = 1 := fun b hb => by simp only [gD]; val_tac
  have gmid : ∀ b, 2 ≤ b → b + 2 ≤ l → gD l b = 2 := fun b hb2 hbl => by simp only [gD]; val_tac
  rcases (show a = 0 ∨ a = 1 ∨ a = l ∨ a + 1 = l ∨ a = 2 ∨ (3 ≤ a ∧ a + 2 = l) ∨
      (3 ≤ a ∧ a + 3 ≤ l) by omega)
    with rfl | rfl | hal | hal | rfl | ⟨h3a, hal⟩ | ⟨h3a, hal⟩
  · rw [rowSum_eq _ _ {0, 2} (by set_tac) (fun b hb hbS => by
        simp only [mem_insert, mem_singleton, not_or] at hbS
        entry_tac),
      sum_insert (by set_tac), sum_singleton,
      show entry (.D l hl) 0 0 = 1 by entry_tac, show entry (.D l hl) 0 2 = 3 by entry_tac,
      edgeCos_one, edgeCos_three, gend 0 (by omega), gmid 2 le_rfl (by omega)]
    norm_num
  · rw [rowSum_eq _ _ {1, 2} (by set_tac) (fun b hb hbS => by
        simp only [mem_insert, mem_singleton, not_or] at hbS
        entry_tac),
      sum_insert (by set_tac), sum_singleton,
      show entry (.D l hl) 1 1 = 1 by entry_tac, show entry (.D l hl) 1 2 = 3 by entry_tac,
      edgeCos_one, edgeCos_three, gend 1 (by omega), gmid 2 le_rfl (by omega)]
    norm_num
  · subst a
    rw [rowSum_eq _ _ {l - 2, l} (by set_tac) (fun b hb hbS => by
        simp only [mem_insert, mem_singleton, not_or] at hbS
        entry_tac),
      sum_insert (by set_tac), sum_singleton,
      show entry (.D l hl) l (l - 2) = 3 by entry_tac, show entry (.D l hl) l l = 1 by entry_tac,
      edgeCos_one, edgeCos_three, gend l (by omega), gmid (l - 2) (by omega) (by omega)]
    norm_num
  · rw [rowSum_eq _ _ {a - 1, a} (by set_tac) (fun b hb hbS => by
        simp only [mem_insert, mem_singleton, not_or] at hbS
        entry_tac),
      sum_insert (by set_tac), sum_singleton,
      show entry (.D l hl) a (a - 1) = 3 by entry_tac, show entry (.D l hl) a a = 1 by entry_tac,
      edgeCos_one, edgeCos_three, gend a (by omega), gmid (a - 1) (by omega) (by omega)]
    norm_num
  · rw [rowSum_eq _ _ {0, 1, 2, 3, 4} (by set_tac) (fun b hb hbS => by
        simp only [mem_insert, mem_singleton, not_or] at hbS
        entry_tac),
      sum_insert (by set_tac), sum_insert (by set_tac), sum_insert (by set_tac),
      sum_insert (by set_tac), sum_singleton,
      show entry (.D l hl) 2 0 = 3 by entry_tac, show entry (.D l hl) 2 1 = 3 by entry_tac,
      show entry (.D l hl) 2 2 = 1 by entry_tac, show entry (.D l hl) 2 3 = 3 by entry_tac,
      edgeCos_one, edgeCos_three, gend 0 (by omega), gend 1 (by omega),
      gmid 2 le_rfl (by omega)]
    rcases Nat.lt_or_ge l 5 with h5 | h5
    · obtain rfl : l = 4 := by omega
      rw [show entry (.D 4 hl) 2 4 = 3 by entry_tac, edgeCos_three, gend 3 (by omega),
        gend 4 (by omega)]
      norm_num
    · rw [show entry (.D l hl) 2 4 = 2 by entry_tac, edgeCos_two, gmid 3 (by omega) (by omega)]
      norm_num
  · rw [rowSum_eq _ _ {a - 1, a, a + 1, a + 2} (by set_tac) (fun b hb hbS => by
        simp only [mem_insert, mem_singleton, not_or] at hbS
        entry_tac),
      sum_insert (by set_tac), sum_insert (by set_tac), sum_insert (by set_tac), sum_singleton,
      show entry (.D l hl) a (a - 1) = 3 by entry_tac, show entry (.D l hl) a a = 1 by entry_tac,
      show entry (.D l hl) a (a + 1) = 3 by entry_tac,
      show entry (.D l hl) a (a + 2) = 3 by entry_tac, edgeCos_one, edgeCos_three,
      gmid (a - 1) (by omega) (by omega), gmid a (by omega) (by omega),
      gend (a + 1) (by omega), gend (a + 2) (by omega)]
    norm_num
  · rw [rowSum_eq _ _ {a - 1, a, a + 1} (by set_tac) (fun b hb hbS => by
        simp only [mem_insert, mem_singleton, not_or] at hbS
        entry_tac),
      sum_insert (by set_tac), sum_insert (by set_tac), sum_singleton,
      show entry (.D l hl) a (a - 1) = 3 by entry_tac, show entry (.D l hl) a a = 1 by entry_tac,
      show entry (.D l hl) a (a + 1) = 3 by entry_tac, edgeCos_one, edgeCos_three,
      gmid (a - 1) (by omega) (by omega), gmid a (by omega) (by omega),
      gmid (a + 1) (by omega) (by omega)]
    norm_num

/-! ### The exceptional types -/

/-- The coordinates of the null vector for `Ẽ_6`. -/
noncomputable def gE6 (b : ℕ) : ℝ := ([1, 1, 2, 2, 3, 2, 1] : List ℝ).getD b 0

/-- The coordinates of the null vector for `Ẽ_7`. -/
noncomputable def gE7 (b : ℕ) : ℝ := ([1, 2, 2, 3, 4, 3, 2, 1] : List ℝ).getD b 0

/-- The coordinates of the null vector for `Ẽ_8`. -/
noncomputable def gE8 (b : ℕ) : ℝ := ([1, 2, 3, 4, 6, 5, 4, 3, 2] : List ℝ).getD b 0

/-- The coordinates of the null vector for `F̃_4`. -/
noncomputable def gF4 (b : ℕ) : ℝ := ([1, 2, 3, 2 * √2, √2] : List ℝ).getD b 0

/-- The coordinates of the null vector for `G̃_2`. -/
noncomputable def gG2 (b : ℕ) : ℝ := ([1, 2, √3] : List ℝ).getD b 0

/-- The null vector of the extended Dynkin diagram of type `E_6` is in the radical. -/
theorem rowSum_E6 (a : ℕ) (ha : a < 7) :
    ∑ b ∈ range 7, gE6 b * edgeCos (entry .E6 a b) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  interval_cases a <;>
    simp (config := {decide := true}) only [entry, LieGroups.affineEdge, gE6, List.getD_cons_zero,
      List.getD_cons_succ] <;>
    norm_num [edgeCos, Real.cos_pi_div_three]

/-- The null vector of the extended Dynkin diagram of type `E_7` is in the radical. -/
theorem rowSum_E7 (a : ℕ) (ha : a < 8) :
    ∑ b ∈ range 8, gE7 b * edgeCos (entry .E7 a b) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  interval_cases a <;>
    simp (config := {decide := true}) only [entry, LieGroups.affineEdge, gE7, List.getD_cons_zero,
      List.getD_cons_succ] <;>
    norm_num [edgeCos, Real.cos_pi_div_three]

/-- The null vector of the extended Dynkin diagram of type `E_8` is in the radical. -/
theorem rowSum_E8 (a : ℕ) (ha : a < 9) :
    ∑ b ∈ range 9, gE8 b * edgeCos (entry .E8 a b) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  interval_cases a <;>
    simp (config := {decide := true}) only [entry, LieGroups.affineEdge, gE8, List.getD_cons_zero,
      List.getD_cons_succ] <;>
    norm_num [edgeCos, Real.cos_pi_div_three]

/-- The null vector of the extended Dynkin diagram of type `F_4` is in the radical. -/
theorem rowSum_F4 (a : ℕ) (ha : a < 5) :
    ∑ b ∈ range 5, gF4 b * edgeCos (entry .F4 a b) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  interval_cases a <;>
    simp (config := {decide := true}) only [entry, LieGroups.affineEdge, gF4, List.getD_cons_zero,
      List.getD_cons_succ] <;>
    norm_num [edgeCos, Real.cos_pi_div_three, Real.cos_pi_div_four] <;>
    nlinarith [sqrt_two_mul_self]

/-- The null vector of the extended Dynkin diagram of type `G_2` is in the radical. -/
theorem rowSum_G2 (a : ℕ) (ha : a < 3) :
    ∑ b ∈ range 3, gG2 b * edgeCos (entry .G2 a b) = 0 := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  interval_cases a <;>
    simp (config := {decide := true}) only [entry, LieGroups.affineEdge, gG2, List.getD_cons_zero,
      List.getD_cons_succ] <;>
    norm_num [edgeCos, Real.cos_pi_div_three, Real.cos_pi_div_six] <;>
    nlinarith [sqrt_three_mul_self]

/-! ### The claim -/

/-- The coordinates `δ_b` of the null vector of the extended Dynkin diagram of `Φ` in the basis
`e_0, …, e_l` of the geometric representation: the marks of the diagram times the root lengths,
with the long roots of length `√2` and the short roots of length `1`, scaled so that `δ_0 = 1`. -/
noncomputable def nullVector : CartanType → ℕ → ℝ
  | .A _ _ => fun _ => 1
  | .B l _ => gB l
  | .C l _ => gC l
  | .D l _ => gD l
  | .E6 => gE6
  | .E7 => gE7
  | .E8 => gE8
  | .F4 => gF4
  | .G2 => gG2

/-- The coordinate `δ_0` of the null vector is `1`. -/
theorem nullVector_zero (Φ : CartanType) : nullVector Φ 0 = 1 := by
  cases Φ <;> simp [nullVector, gB, gC, gD, gE6, gE7, gE8, gF4, gG2]

/-- The null vector of the extended Dynkin diagram of `Φ` is in the radical of `B`. -/
theorem rowSum (Φ : CartanType) (a : ℕ) (ha : a < Φ.rank + 1) :
    ∑ b ∈ range (Φ.rank + 1), nullVector Φ b * edgeCos (entry Φ a b) = 0 := by
  cases Φ with
  | A l hl => exact rowSum_A l hl a ha
  | B l hl => exact rowSum_B l hl a ha
  | C l hl => exact rowSum_C l hl a ha
  | D l hl => exact rowSum_D l hl a ha
  | E6 => exact rowSum_E6 a ha
  | E7 => exact rowSum_E7 a ha
  | E8 => exact rowSum_E8 a ha
  | F4 => exact rowSum_F4 a ha
  | G2 => exact rowSum_G2 a ha

/-- Let `Φ` be an irreducible reduced root system, and let `δ` be the vector of the geometric
representation of the affine Weyl group of `Φ` whose coordinates are the marks of the extended
Dynkin diagram times the root lengths. Then `B(e_i, δ) = 0` for every node `i`. -/
theorem coxeterForm_nullVector (Φ : CartanType) (i : Fin (Φ.rank + 1)) :
    coxeterForm (LieGroups.affineCoxeterMatrix Φ) i
      (Finsupp.equivFunOnFinite.symm fun j => nullVector Φ j) = 0 := by
  rw [coxeterForm_affine, rowSum Φ i i.isLt, neg_zero]

/-- Let `Φ` be an irreducible reduced root system. Then the affine Weyl group of `Φ` is infinite:
the null vector `δ ≠ 0` of the extended Dynkin diagram satisfies `B(e_i, δ) = 0` for every node
`i`, so it is fixed by the group in the geometric representation while every `e_i` is reversed by
`σ_i`, which no finite group allows. -/
theorem infinite (Φ : CartanType) : Infinite (AffineWeylGroups Φ) :=
  infinite_of_radical _ _ (fun h => by
      have := congrArg (fun v => v 0) h
      simp [nullVector_zero] at this)
    (coxeterForm_nullVector Φ)

end Catalogue.Properties.AffineWeylGroupsInfinite
