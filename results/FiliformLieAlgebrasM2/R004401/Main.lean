import Mathlib.Basic.Complex.Basic
import Catalogue.FiliformLieAlgebrasM2
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.SignedPattern

namespace FiliformLieAlgebrasM2.R004401
open OpenTanuki Catalogue

/-- A tensor that is the image of an integer tensor with entries `0`, `1`, `-1` is a sign
pattern tensor. -/
theorem eq_ofSigns_of_int {F : Type} [CommRing F] {m n k : ℕ} (T : Tensor m n k F)
    (Tz : Tensor m n k ℤ) (hT : ∀ i j o, T i j o = (Tz i j o : F))
    (h : ∀ i j o, Tz i j o = 0 ∨ Tz i j o = 1 ∨ Tz i j o = -1) :
    T = Tensor.ofSigns (fun i j o => if Tz i j o = 1 then some false
      else if Tz i j o = -1 then some true else none) := by
  funext i j o
  rw [hT]
  rcases h i j o with h0 | h1 | h2
  · simp [Tensor.ofSigns, h0]
  · simp [Tensor.ofSigns, h1]
  · simp [Tensor.ofSigns, h2]


/-- The number of terms of output `o`: none for `e_1, e_2`, two for `e_3, e_4`, four after. -/
def fbound (o : ℕ) : ℕ := if o < 2 then 0 else if o < 4 then 2 else 4

theorem fsum (k : ℕ) : ∑ o ∈ Finset.range (k + 4), (2 * fbound o - 1) = 7 * k + 6 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show k + 1 + 4 = (k + 4) + 1 by ring, Finset.sum_range_succ, ih]
    simp [fbound]
    omega

theorem m2_cast (n : ℕ) (a b c : Fin n) :
    FiliformLieAlgebrasM2.tensor n ℂ a b c = (FiliformLieAlgebrasM2.tensor n ℤ a b c : ℂ) := by
  simp only [FiliformLieAlgebrasM2.tensor, FiliformLieAlgebrasM2.listed]
  split_ifs <;> first | omega | simp

theorem m2_vals (n : ℕ) (a b c : Fin n) : FiliformLieAlgebrasM2.tensor n ℤ a b c = 0 ∨
    FiliformLieAlgebrasM2.tensor n ℤ a b c = 1 ∨ FiliformLieAlgebrasM2.tensor n ℤ a b c = -1 := by
  simp only [FiliformLieAlgebrasM2.tensor, FiliformLieAlgebrasM2.listed]
  split_ifs <;> omega

/-- A nonzero coefficient sits at `(e_1, e_{o-1})`, `(e_{o-1}, e_1)`, `(e_2, e_{o-2})`, or
`(e_{o-2}, e_2)`. -/
theorem m2_nz (n : ℕ) (a b c : Fin n) (h : FiliformLieAlgebrasM2.tensor n ℤ a b c ≠ 0) :
    ((a : ℕ) = 0 ∧ 1 ≤ (b : ℕ) ∧ (c : ℕ) = b + 1) ∨ ((b : ℕ) = 0 ∧ 1 ≤ (a : ℕ) ∧ (c : ℕ) = a + 1) ∨
    ((a : ℕ) = 1 ∧ 2 ≤ (b : ℕ) ∧ (c : ℕ) = b + 2) ∨ ((b : ℕ) = 1 ∧ 2 ≤ (a : ℕ) ∧ (c : ℕ) = a + 2) := by
  simp only [FiliformLieAlgebrasM2.tensor, FiliformLieAlgebrasM2.listed] at h
  split_ifs at h <;> omega

theorem main (n : ℕ) (h_n : 6 ≤ n) :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.FiliformLieAlgebrasM2.basis n ℂ) (Catalogue.FiliformLieAlgebrasM2.basis n ℂ) (Catalogue.FiliformLieAlgebrasM2.basis n ℂ) (Catalogue.filiformLieBracketM2 n ℂ)) ≤ (7 * (n - 3) - 1) := by
  rw [Catalogue.filiformLieBracketM2, FiliformLieAlgebrasM2.basis,
    coordinatePolynomialsIn_mul, StructAlg.structureTensor_basis,
    eq_ofSigns_of_int (FiliformLieAlgebrasM2.tensor n ℂ) (FiliformLieAlgebrasM2.tensor n ℤ)
      (m2_cast n) (m2_vals n)]
  have hsupp : ∀ (o : Fin n) (q : Fin n × Fin n), q ∈ signSupport (fun a b c =>
      if FiliformLieAlgebrasM2.tensor n ℤ a b c = 1 then some false
      else if FiliformLieAlgebrasM2.tensor n ℤ a b c = -1 then some true else none) o →
      FiliformLieAlgebrasM2.tensor n ℤ q.1 q.2 o ≠ 0 := by
    intro o q hq h0
    unfold signSupport at hq
    rw [Finset.mem_filter] at hq
    simp [h0] at hq
  refine totalComplexity_ofSigns_le _ (fun o ho => ?_) _ ?_
  · obtain ⟨q, hq⟩ := ho
    have h2 := m2_nz n _ _ _ (hsupp o q hq)
    have hq2 := q.2.isLt
    have hq1 := q.1.isLt
    refine ⟨(⟨0, by omega⟩, ⟨(o : ℕ) - 1, by omega⟩), ?_⟩
    have hv : FiliformLieAlgebrasM2.tensor n ℤ ⟨0, by omega⟩ ⟨(o : ℕ) - 1, by omega⟩ o = 1 := by
      have := o.isLt
      simp only [FiliformLieAlgebrasM2.tensor, FiliformLieAlgebrasM2.listed, true_and]
      split_ifs <;> omega
    simp [hv]
  · unfold signCost
    have hc : ∀ o : Fin n, (signSupport (fun a b c =>
        if FiliformLieAlgebrasM2.tensor n ℤ a b c = 1 then some false
        else if FiliformLieAlgebrasM2.tensor n ℤ a b c = -1 then some true else none) o).card ≤
        fbound o := by
      intro o
      let code : Fin n × Fin n → ℕ := fun q =>
        if (q.1 : ℕ) = 0 then 0 else if (q.2 : ℕ) = 0 then 1 else if (q.1 : ℕ) = 1 then 2 else 3
      calc _ ≤ (Finset.range (fbound o)).card := by
            refine Finset.card_le_card_of_injOn code (fun q hq => ?_) (fun q hq q' hq' h => ?_)
            · have h2 := m2_nz n _ _ _ (hsupp o q hq)
              simp only [Finset.coe_range, Set.mem_Iio, code, fbound]
              split_ifs <;> omega
            · have h2 := m2_nz n _ _ _ (hsupp o q hq)
              have h3 := m2_nz n _ _ _ (hsupp o q' hq')
              simp only [code] at h
              refine Prod.ext (Fin.ext ?_) (Fin.ext ?_) <;> split_ifs at h <;> omega
        _ = fbound o := Finset.card_range _
    calc _ ≤ ∑ o : Fin n, (2 * fbound o - 1) :=
          Finset.sum_le_sum fun o _ => by have := hc o; omega
      _ = ∑ o ∈ Finset.range n, (2 * fbound o - 1) :=
          Fin.sum_univ_eq_sum_range (fun o => 2 * fbound o - 1) n
      _ ≤ 7 * (n - 3) - 1 := by
          obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
          rw [fsum]
          omega

end FiliformLieAlgebrasM2.R004401