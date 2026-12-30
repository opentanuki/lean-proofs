import Catalogue.IncidenceAlgebrasPreorders
import Catalogue.RankHelpers.IncidenceAlgebrasPreorders
import OpenTanuki.Algebra.RadicalRank
import OpenTanuki.Algebra.NaiveBounds
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Basic.Complex.Basic

/-! Over the complex numbers, multiplication in the incidence algebra of the Boolean lattice of
subsets of `{1, …, n}` has tensor rank at least `2 · 3^n - 2^n`. The algebra consists of the
matrices supported on the pairs `S ⊆ T`, all upper triangular in the numbering of the subsets, and
it contains the diagonal matrices. The matrices with zero diagonal form a nilpotent two-sided ideal
with quotient `ℂ^(2^n)`, and passing to the quotient by a nilpotent ideal lowers the rank by at
least twice the dimension of the ideal, so the rank is at least `2^n + 2(3^n - 2^n)`. -/

namespace IncidenceAlgebrasPreorders.R004346
open OpenTanuki Catalogue Module

section

variable {N : ℕ} {F : Type*} [Field F] (S : Subalgebra F (Matrix (Fin N) (Fin N) F))
  (hupper : ∀ x ∈ S, ∀ i j : Fin N, j < i → x i j = 0)

include hupper in
/-- The diagonal of a subalgebra of upper triangular matrices is multiplicative. -/
theorem diag_mul (x y : S) (i : Fin N) : (x.1 * y.1) i i = x.1 i i * y.1 i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro l _ hl
    rcases lt_or_gt_of_ne hl with h | h
    · rw [hupper x.1 x.2 i l h, zero_mul]
    · rw [hupper y.1 y.2 l i h, mul_zero]
  · simp

/-- The diagonal `x ↦ (x_11, …, x_NN)` of a subalgebra of upper triangular matrices. -/
noncomputable def diagHom : S →ₐ[F] (Fin N → F) where
  toFun x i := x.1 i i
  map_one' := by ext i; simp
  map_mul' x y := by
    ext i
    exact diag_mul S hupper x y i
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp
  commutes' c := by ext i; simp [Algebra.algebraMap_eq_smul_one]

/-- Products of `k` elements of the kernel of the diagonal vanish on the first `k`
superdiagonals. -/
theorem ker_pow_apply (k : ℕ) :
    ∀ x ∈ (RingHom.ker (diagHom S hupper)) ^ k, ∀ i j : Fin N, (j : ℕ) < i + k → x.1 i j = 0 := by
  induction k with
  | zero =>
    intro x _ i j h
    exact hupper x.1 x.2 i j (Fin.lt_def.mpr (by simpa using h))
  | succ k ih =>
    intro x hx
    rw [Submodule.pow_succ] at hx
    refine Submodule.mul_induction_on hx ?_ ?_
    · intro r hr s hs i j h
      change (r.1 * s.1) i j = 0
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : (l : ℕ) < i + k
      · rw [ih r hr i l hl, zero_mul]
      · have hjl : (j : ℕ) ≤ l := by omega
        rcases Nat.lt_or_eq_of_le hjl with h' | h'
        · rw [hupper s.1 s.2 l j (Fin.lt_def.mpr h'), mul_zero]
        · have hs' : diagHom S hupper s = 0 := hs
          have := congrFun hs' l
          rw [show j = l from Fin.ext h']
          change r.1 i l * s.1 l l = 0
          rw [show s.1 l l = 0 from this, mul_zero]
    · intro x y hx hy i j h
      change (x.1 + y.1) i j = 0
      rw [Matrix.add_apply, hx i j h, hy i j h, add_zero]

theorem ker_isNilpotent : IsNilpotent (RingHom.ker (diagHom S hupper)) := by
  refine ⟨N, ?_⟩
  rw [Submodule.zero_eq_bot, eq_bot_iff]
  intro x hx
  rw [Submodule.mem_bot]
  apply Subtype.ext
  ext i j
  exact ker_pow_apply S hupper N x hx i j (by omega)

include hupper in
/-- A subalgebra of upper triangular `N × N` matrices that contains the diagonal matrices has
multiplication rank at least twice its dimension minus `N`. -/
theorem two_finrank_sub_le (hdiag : ∀ v : Fin N → F, Matrix.diagonal v ∈ S) :
    2 * finrank F S - N ≤ algebraRank F S := by
  let I := RingHom.ker (diagHom S hupper)
  have h := algebraRank_quotient_add_two_finrank_le F I (ker_isNilpotent S hupper)
  have hsurj : Function.Surjective (diagHom S hupper) := fun v =>
    ⟨⟨Matrix.diagonal v, hdiag v⟩, by ext i; simp [diagHom]⟩
  have e := Ideal.quotientKerAlgEquivOfSurjective hsurj
  have hdimQ : finrank F (S ⧸ I) = N := by
    rw [e.toLinearEquiv.finrank_eq]; simp
  have hdim := (I.restrictScalars F).finrank_quotient_add_finrank
  change finrank F (S ⧸ I) + finrank F (I.restrictScalars F) = finrank F S at hdim
  have hQ := finrank_le_algebraRank F (S ⧸ I)
  omega

end

theorem main (n : ℕ) (h_n : 2 ≤ n) :
    (2 * 3 ^ n - 2 ^ n) ≤ OpenTanuki.bilinearRank (Catalogue.booleanLatticeIncidenceMultiplication n ℂ) := by
  have _ := h_n
  have hupper : ∀ x ∈ IncidenceAlgebrasPreorders.subalgebra (2 ^ n)
      (IncidenceAlgebrasPreorders.subsetRel n) (IncidenceAlgebrasPreorders.subsetRel_refl n)
      (IncidenceAlgebrasPreorders.subsetRel_trans n) ℂ, ∀ i j : Fin (2 ^ n), j < i → x i j = 0 := by
    intro x hx i j hji
    refine hx i j fun hij => ?_
    have h1 : (i : ℕ) ≤ j := by
      have := Nat.left_le_or (n := (i : ℕ)) (m := (j : ℕ))
      unfold IncidenceAlgebrasPreorders.subsetRel at hij
      omega
    exact absurd hji (not_lt.mpr (Fin.le_def.mpr h1))
  have hdiag : ∀ v : Fin (2 ^ n) → ℂ, Matrix.diagonal v ∈ IncidenceAlgebrasPreorders.subalgebra
      (2 ^ n) (IncidenceAlgebrasPreorders.subsetRel n) (IncidenceAlgebrasPreorders.subsetRel_refl n)
      (IncidenceAlgebrasPreorders.subsetRel_trans n) ℂ := by
    intro v i j hij
    have : i ≠ j := fun h => hij (h ▸ IncidenceAlgebrasPreorders.subsetRel_refl n i)
    exact Matrix.diagonal_apply_ne _ this
  have h := two_finrank_sub_le _ hupper hdiag
  rw [finrank_eq_of_basis (IncidenceAlgebrasPreorders.basis _ _ _ _ ℂ),
    OpenTanuki.Phase1.IncidenceAlgebrasPreorders.length_pairs_subsetRel n] at h
  exact h

end IncidenceAlgebrasPreorders.R004346