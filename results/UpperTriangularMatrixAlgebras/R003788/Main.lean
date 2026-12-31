import Catalogue.UpperTriangularMatrixAlgebras
import Catalogue.RankHelpers.FiniteInstances
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Rat.Floor
import OpenTanuki.Bilinear.NaiveBounds

/-! The schoolbook algorithm computes the product of upper triangular matrices with one product x_ij y_jl for each triple i ≤ j ≤ l, and there are n(n+1)(n+2)/6 such triples. -/

namespace UpperTriangularMatrixAlgebras.R003788
open OpenTanuki Catalogue Finset

/-- `∑_{j < n} (j + 1)(n - j) = n (n + 1) (n + 2) / 6`, the number of triples `i ≤ j ≤ l`. -/
theorem six_mul_sum (n : ℕ) : 6 * ∑ j ∈ range n, (j + 1) * (n - j) = n * (n + 1) * (n + 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : ∑ j ∈ range n, (j + 1) * (n + 1 - j) =
        ∑ j ∈ range n, (j + 1) * (n - j) + ∑ j ∈ range n, (j + 1) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : j < n := Finset.mem_range.mp hj
      rw [show n + 1 - j = (n - j) + 1 by omega]
      ring
    have e : ∑ j ∈ range (n + 1), (j + 1) * (n + 1 - j) =
        ∑ j ∈ range n, (j + 1) * (n - j) + ∑ j ∈ range (n + 1), (j + 1) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ (fun j => j + 1), e1,
        Nat.add_sub_cancel_left]
      ring
    have h4 : 2 * ∑ j ∈ range (n + 1), (j + 1) = (n + 1) * (n + 2) := by
      have := Finset.sum_range_id_mul_two (n + 2)
      rw [Finset.sum_range_succ', show n + 2 - 1 = n + 1 by omega] at this
      linarith
    rw [e, mul_add, ih]
    nlinarith [h4]

/-- The triples `i ≤ j ≤ l`, indexed by the middle index. -/
abbrev Triples (n : ℕ) := Σ j : Fin n, (Iic j) × (Ici j)

theorem card_triples (n : ℕ) : Fintype.card (Triples n) = n * (n + 1) * (n + 2) / 6 := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe, Fin.card_Iic, Fin.card_Ici]
  rw [Fin.sum_univ_eq_sum_range (fun j => (j + 1) * (n - j)), ← six_mul_sum,
    Nat.mul_div_cancel_left _ (by norm_num)]

theorem sum_sel {R : Type*} [CommRing R] (n : ℕ) (j a b : Fin n) (f : Fin n → Fin n → R) :
    (∑ i : Iic j, ∑ l : Ici j, f i l * if (i : Fin n) = a ∧ (l : Fin n) = b then 1 else 0) =
      if a ≤ j ∧ j ≤ b then f a b else 0 := by
  simp only [Finset.univ_eq_attach, Finset.sum_attach (Iic j)
    (fun i => ∑ l ∈ (Ici j).attach, f i l * if i = a ∧ (l : Fin n) = b then 1 else 0)]
  have e : ∀ x : Fin n, (∑ l ∈ (Ici j).attach, f x ↑l * if x = a ∧ (l : Fin n) = b then 1 else 0) =
      ∑ l ∈ Ici j, f x l * if x = a ∧ l = b then 1 else 0 := fun x =>
    Finset.sum_attach (Ici j) (fun l => f x l * if x = a ∧ l = b then 1 else 0)
  simp only [e]
  simp only [ite_and, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_Iic]
  by_cases haj : a ≤ j <;> by_cases hjb : j ≤ b <;> simp [haj, hjb]

/-- The entry `(i, j)` of an upper triangular matrix as a linear form. -/
def entry (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n) :
    UpperTriangularMatrixAlgebras n R →ₗ[R] R where
  toFun x := (x : Matrix (Fin n) (Fin n) R) i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem entry_apply (n : ℕ) (R : Type*) [CommRing R] (i j : Fin n)
    (x : UpperTriangularMatrixAlgebras n R) :
    entry n R i j x = (x : Matrix (Fin n) (Fin n) R) i j := rfl

theorem rank_le (n : ℕ) (R : Type) [Field R] :
    bilinearRank (upperTriangularMatrixMultiplication n R) ≤ n * (n + 1) * (n + 2) / 6 := by
  classical
  rw [← card_triples, ← Finset.card_univ]
  refine bilinearRank_le_card_of_eq_sum (Finset.univ : Finset (Triples n))
    (fun t => entry n R t.2.1.1 t.1) (fun t => entry n R t.1 t.2.2.1)
    (fun t => UpperTriangularMatrixAlgebras.basis n R (upperCoord n t.2.1.1 t.2.2.1
      ((mem_Iic.mp t.2.1.2).trans (mem_Ici.mp t.2.2.2)))) (fun x y => ?_)
  apply Subtype.ext
  funext a b
  have hx : ∀ j, j < a → (x : Matrix (Fin n) (Fin n) R) a j = 0 := fun j hj => x.2 hj
  have hy : ∀ j, b < j → (y : Matrix (Fin n) (Fin n) R) j b = 0 := fun j hj => y.2 hj
  simp only [upperTriangularMatrixMultiplication, LinearMap.mul_apply', Subalgebra.coe_mul,
    Matrix.mul_apply, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Matrix.sum_apply,
    Matrix.smul_apply, UpperTriangularMatrixAlgebras.basis_apply, Matrix.single_apply,
    smul_eq_mul, entry_apply]
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  rw [sum_sel n j a b (fun i l => (x : Matrix (Fin n) (Fin n) R) i j *
    (y : Matrix (Fin n) (Fin n) R) j l)]
  by_cases haj : a ≤ j
  · by_cases hjb : j ≤ b
    · simp [haj, hjb]
    · simp [hjb, hy j (lt_of_not_ge hjb)]
  · simp [haj, hx j (lt_of_not_ge haj)]

theorem main (n : ℕ) (h_n : 6 ≤ n) :
    ((OpenTanuki.bilinearRank (Catalogue.upperTriangularMatrixMultiplication n ℂ) : ℕ) : ℚ) ≤ ((((n : ℚ) * ((n : ℚ) + (1 : ℚ))) * ((n : ℚ) + (2 : ℚ))) / (6 : ℚ)) := by
  have _ := h_n
  have hd : 6 ∣ n * (n + 1) * (n + 2) := ⟨_, (six_mul_sum n).symm⟩
  have e : (((n * (n + 1) * (n + 2) / 6 : ℕ)) : ℚ) = (n : ℚ) * ((n : ℚ) + 1) * ((n : ℚ) + 2) / 6 := by
    rw [Nat.cast_div hd (by norm_num)]
    push_cast
    ring
  rw [← e, Nat.cast_le]
  exact rank_le n ℂ

end UpperTriangularMatrixAlgebras.R003788