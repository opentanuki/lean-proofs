import Catalogue.StrictlyUpperTriangularMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import Catalogue.RankHelpers.MatrixCoordinates
import OpenTanuki.Catalogue.Schoolbook
import OpenTanuki.Algebra.Structure

/-! The entry `z_ik = ∑_{i<j<k} x_ij y_jk` of a product of strictly upper triangular matrices has
`k - i - 1` terms and takes `2(k - i - 1) - 1` operations when it has a term. Summing over the
entries gives `∑_{k<n} (k - 1)^2 = (n - 1)(n - 2)(2n - 3)/6 = 2 binom(n, 3) - binom(n - 1, 2)`. -/

namespace StrictlyUpperTriangularMatrixAlgebras.R003744
open OpenTanuki Catalogue Finset

/-- The positions `(i, j)`, `i < j`, of an `n × n` matrix. -/
abbrev Pos (n : ℕ) := {x : Fin n × Fin n // x.1 < x.2}

/-- The position of each coordinate of a strictly upper triangular matrix. -/
noncomputable def pos (n : ℕ) : Fin (n * (n - 1) / 2) ≃ Pos n :=
  (Equiv.ofBijective (fun x : Pos n => strictCoord n x.1.1 x.1.2 x.2)
    ⟨fun x y h => by
      obtain ⟨h1, h2⟩ := OpenTanuki.Phase1.strictCoord_inj h
      exact Subtype.ext (Prod.ext h1 h2),
     fun a => by
      obtain ⟨i, j, h, e⟩ := OpenTanuki.Phase1.exists_strictCoord a
      exact ⟨⟨(i, j), h⟩, e⟩⟩).symm

theorem pos_symm_apply (n : ℕ) (x : Pos n) :
    (pos n).symm x = strictCoord n x.1.1 x.1.2 x.2 := rfl

/-- The integer structure constants of `N_n` in the basis of matrix units:
`E_ij E_kl = δ_jk E_il`. -/
noncomputable def Tz (n : ℕ) : Tensor (n * (n - 1) / 2) (n * (n - 1) / 2) (n * (n - 1) / 2) ℤ :=
  fun a b c => if (pos n a).1.2 = (pos n b).1.1 ∧ (pos n c).1.1 = (pos n a).1.1 ∧
    (pos n c).1.2 = (pos n b).1.2 then 1 else 0

theorem Tz_01 (n : ℕ) (a b c : Fin (n * (n - 1) / 2)) : Tz n a b c = 0 ∨ Tz n a b c = 1 := by
  unfold Tz
  split_ifs <;> simp

theorem T_eq (n : ℕ) (a b c : Fin (n * (n - 1) / 2)) :
    structureTensor (StrictlyUpperTriangularMatrixAlgebras.basis n ℂ) a b c =
      ((Tz n a b c : ℤ) : ℂ) := by
  rw [structureTensor_apply]
  obtain ⟨⟨⟨i, j⟩, hij⟩, rfl⟩ := (pos n).symm.surjective a
  obtain ⟨⟨⟨k, l⟩, hkl⟩, rfl⟩ := (pos n).symm.surjective b
  obtain ⟨⟨⟨u, v⟩, huv⟩, rfl⟩ := (pos n).symm.surjective c
  have hT : Tz n ((pos n).symm ⟨(i, j), hij⟩) ((pos n).symm ⟨(k, l), hkl⟩)
      ((pos n).symm ⟨(u, v), huv⟩) = if j = k ∧ u = i ∧ v = l then 1 else 0 := by
    simp only [Tz, Equiv.apply_symm_apply]
  rw [hT, pos_symm_apply, pos_symm_apply, pos_symm_apply]
  dsimp only at hij hkl huv ⊢
  rw [StrictlyUpperTriangularMatrixAlgebras.basis_mul_basis]
  by_cases hjk : j = k
  · subst hjk
    rw [dite_eq_left rfl, Module.Basis.repr_self, Finsupp.single_apply]
    split_ifs with h1 h2 h2
    · simp
    · obtain ⟨e1, e2⟩ := OpenTanuki.Phase1.strictCoord_inj h1
      exact absurd ⟨rfl, e1.symm, e2.symm⟩ h2
    · obtain ⟨-, e1, e2⟩ := h2
      exact absurd (OpenTanuki.Phase1.strictCoord_congr e1.symm e2.symm _ _) h1
    · simp
  · rw [dite_eq_right hjk, map_zero, Finsupp.zero_apply, ite_eq_right (fun h' => hjk h'.1)]
    simp

/-- The entry at position `(i, k)` has `k - i - 1` terms. -/
theorem card_filter (n : ℕ) (c : Fin (n * (n - 1) / 2)) :
    (univ.filter fun ab : Fin (n * (n - 1) / 2) × Fin (n * (n - 1) / 2) =>
      Tz n ab.1 ab.2 c = 1).card = (pos n c).1.2 - (pos n c).1.1 - 1 := by
  rw [← Fin.card_Ioo]
  refine Finset.card_bij' (fun ab _ => (pos n ab.1).1.2)
    (fun j hj => ((pos n).symm ⟨((pos n c).1.1, j), (Finset.mem_Ioo.mp hj).1⟩,
      (pos n).symm ⟨(j, (pos n c).1.2), (Finset.mem_Ioo.mp hj).2⟩)) ?_ ?_ ?_ ?_
  · intro ab hab
    have h : (pos n ab.1).1.2 = (pos n ab.2).1.1 ∧ (pos n c).1.1 = (pos n ab.1).1.1 ∧
        (pos n c).1.2 = (pos n ab.2).1.2 := by
      by_contra hn
      simp [Tz, hn] at hab
    · obtain ⟨h1, h2, h3⟩ := h
      rw [Finset.mem_Ioo]
      constructor
      · rw [h2]
        exact (pos n ab.1).2
      · rw [h1, h3]
        exact (pos n ab.2).2
  · intro j hj
    simp [Tz]
  · intro ab hab
    have h : (pos n ab.1).1.2 = (pos n ab.2).1.1 ∧ (pos n c).1.1 = (pos n ab.1).1.1 ∧
        (pos n c).1.2 = (pos n ab.2).1.2 := by
      by_contra hn
      simp [Tz, hn] at hab
    · obtain ⟨h1, h2, h3⟩ := h
      refine Prod.ext ?_ ?_
      · apply (pos n).injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext (Prod.ext h2 rfl)
      · apply (pos n).injective
        rw [Equiv.apply_symm_apply]
        exact Subtype.ext (Prod.ext h1 h3)
  · intro j hj
    simp

theorem sum_range_ite (n l : ℕ) (hl : l ≤ n) (f : ℕ → ℕ) :
    ∑ i ∈ range n, (if i < l then f i else 0) = ∑ i ∈ range l, f i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hl
  rw [Finset.sum_range_add, Finset.sum_congr rfl (fun i hi => ite_eq_left (Finset.mem_range.mp hi)),
    Finset.sum_eq_zero (fun i _ => ite_eq_right (by omega)), add_zero]

theorem sum_odd (l : ℕ) : ∑ j ∈ range l, (2 * j - 1) = (l - 1) ^ 2 := by
  induction l with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    rcases k with _ | k
    · simp
    · rw [show k + 1 + 1 - 1 = k + 1 by omega, show k + 1 - 1 = k by omega,
        show 2 * (k + 1) - 1 = 2 * k + 1 by omega]
      ring

theorem sum_inner (l : ℕ) : ∑ i ∈ range l, (2 * (l - i - 1) - 1) = (l - 1) ^ 2 := by
  rw [← sum_odd l, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 2
  omega

theorem sum_eq (n : ℕ) :
    ∑ c : Fin (n * (n - 1) / 2), (2 * ((pos n c).1.2 - (pos n c).1.1 - 1 : ℕ) - 1) =
      ∑ l ∈ range n, (l - 1) ^ 2 := by
  rw [Equiv.sum_comp (pos n) (fun x : Pos n => 2 * ((x.1.2 : ℕ) - x.1.1 - 1) - 1)]
  rw [← Finset.sum_subtype (univ.filter fun x : Fin n × Fin n => x.1 < x.2) (by simp)
    (fun x : Fin n × Fin n => 2 * ((x.2 : ℕ) - x.1 - 1) - 1)]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [Fin.lt_def]
  rw [Fin.sum_univ_eq_sum_range (fun l => ∑ i : Fin n,
    if (i : ℕ) < l then 2 * (l - i - 1) - 1 else 0) n]
  refine Finset.sum_congr rfl fun l hl => ?_
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < l then 2 * (l - i - 1) - 1 else 0) n,
    sum_range_ite n l (Finset.mem_range.mp hl).le, sum_inner]

theorem sum_sq (n : ℕ) (hn : 1 ≤ n) :
    ((∑ l ∈ range n, (l - 1) ^ 2 : ℕ) : ℚ) = ((n : ℚ) - 1) * ((n : ℚ) - 2) * (2 * n - 3) / 6 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, ih, Nat.cast_pow, Nat.cast_sub hk]
    push_cast
    ring

theorem main (n : ℕ) (h_n : 1 ≤ n) :
    ((OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.StrictlyUpperTriangularMatrixAlgebras.basis n ℂ) (Catalogue.StrictlyUpperTriangularMatrixAlgebras.basis n ℂ) (Catalogue.StrictlyUpperTriangularMatrixAlgebras.basis n ℂ) (Catalogue.strictlyUpperTriangularMatrixMultiplication n ℂ)) : ℕ) : ℚ) ≤ (((((n : ℚ) * ((n : ℚ) - (1 : ℚ))) * ((n : ℚ) - (2 : ℚ))) / (3 : ℚ)) - ((((n : ℚ) - (1 : ℚ)) * ((n : ℚ) - (2 : ℚ))) / (2 : ℚ))) := by
  have h1 : OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.StrictlyUpperTriangularMatrixAlgebras.basis n ℂ) (Catalogue.StrictlyUpperTriangularMatrixAlgebras.basis n ℂ) (Catalogue.StrictlyUpperTriangularMatrixAlgebras.basis n ℂ) (Catalogue.strictlyUpperTriangularMatrixMultiplication n ℂ)) ≤ _ :=
    Tensor.totalComplexity_le_schoolbook (Tz n)
      (structureTensor (StrictlyUpperTriangularMatrixAlgebras.basis n ℂ)) (T_eq n) (Tz_01 n)
  simp only [card_filter] at h1
  rw [sum_eq] at h1
  have h2 := sum_sq n h_n
  have h3 : ((OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.StrictlyUpperTriangularMatrixAlgebras.basis n ℂ) (Catalogue.StrictlyUpperTriangularMatrixAlgebras.basis n ℂ) (Catalogue.StrictlyUpperTriangularMatrixAlgebras.basis n ℂ) (Catalogue.strictlyUpperTriangularMatrixMultiplication n ℂ)) : ℕ) : ℚ) ≤ ((∑ l ∈ range n, (l - 1) ^ 2 : ℕ) : ℚ) := by
    exact_mod_cast h1
  rw [h2] at h3
  linarith

end StrictlyUpperTriangularMatrixAlgebras.R003744