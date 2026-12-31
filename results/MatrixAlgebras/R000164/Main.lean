import Catalogue.Maps.SparseMatrixVectorProduct
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import Mathlib.Data.Rat.Floor
import OpenTanuki.Catalogue.IntTables

namespace MatrixAlgebras.R000164
open OpenTanuki Catalogue

/-! Every program for `w = Av` with `N` entries of `A` reads all `N` entries, so with `b` used
columns and `c` used rows it performs at least `N + b - c` operations; the outputs of the `c` used
rows are linearly independent, so it also performs at least `c` operations. Together these give
at least `N/2` operations. -/

theorem rows_le_totalComplexity (R : Type) [Field R] [DecidableEq R] (m n N : ℕ)
    (S : Fin N → Fin m × Fin n) :
    (Finset.univ.filter fun o : Fin m => ∃ a j, (sparseMatVecTensor R S) a j o ≠ 0).card ≤
      StraightLine.totalComplexity (sparseMatVecTensor R S).bilinearPolynomial := by
  classical
  set rows := Finset.univ.filter fun o : Fin m => ∃ a j, (sparseMatVecTensor R S) a j o ≠ 0
  let s : Fin rows.card → Fin m := fun k => rows.orderEmbOfFin rfl k
  have hs : ∀ k, s k ∈ rows := fun k => rows.orderEmbOfFin_mem rfl k
  have hex : ∀ k, ∃ a : Fin N, (S a).1 = s k := by
    intro k
    obtain ⟨a, j, h⟩ := (Finset.mem_filter.mp (hs k)).2
    refine ⟨a, ?_⟩
    simp only [sparseMatVecTensor, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at h
    rw [h]
  let a : Fin rows.card → Fin N := fun k => (hex k).choose
  have ha : ∀ k, (S (a k)).1 = s k := fun k => (hex k).choose_spec
  have hsinj : Function.Injective s := (rows.orderEmbOfFin rfl).injective
  refine Tensor.le_totalComplexity_of_intWitnesses R (sparseMatVecTensor ℤ S) _ ?_
    (fun k => (s k : ℕ)) (fun k => (a k : ℕ)) (fun k => ((S (a k)).2 : ℕ)) ?_ ?_
  · intro i j o
    simp only [sparseMatVecTensor]
    split_ifs <;> simp
  · intro k k' hkk'
    rw [Tensor.entryNat_eq (sparseMatVecTensor ℤ S) (a k) (S (a k)).2 (s k')]
    simp only [sparseMatVecTensor, ite_eq_right_iff, one_ne_zero, imp_false]
    intro h
    have := congrArg Prod.fst h
    simp only at this
    exact hkk' (hsinj ((ha k).symm.trans this))
  · intro k
    left
    rw [Tensor.entryNat_eq (sparseMatVecTensor ℤ S) (a k) (S (a k)).2 (s k)]
    simp only [sparseMatVecTensor, ite_eq_left_iff, zero_ne_one, imp_false, not_not]
    exact Prod.ext (ha k) rfl

theorem two_mul_totalComplexity (R : Type) [Field R] (m n N : ℕ) (S : Fin N → Fin m × Fin n) :
    N ≤ 2 * StraightLine.totalComplexity (sparseMatVecTensor R S).bilinearPolynomial := by
  classical
  have h1 := (sparseMatVecTensor R S).card_add_card_le_card_add_totalComplexity
  have h2 := rows_le_totalComplexity R m n N S
  have hA : (Finset.univ.filter fun a : Fin N => ∃ j o, (sparseMatVecTensor R S) a j o ≠ 0) =
      Finset.univ := by
    apply Finset.filter_true_of_mem
    intro a _
    exact ⟨(S a).2, (S a).1, by simp [sparseMatVecTensor]⟩
  rw [hA, Finset.card_univ, Fintype.card_fin] at h1
  omega

theorem main (R : Type) [Field R] (m n N : ℕ) (S : Fin N → Fin m × Fin n) (h_S : Function.Injective S) :
    ((⌈((N : ℚ) / (2 : ℚ))⌉ : ℤ) : ℚ) ≤ ((OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials (Catalogue.sparseMatrixVectorProduct R m n N S)) : ℕ) : ℚ) := by
  have _ := h_S
  rw [show sparseMatrixVectorProduct R m n N S = tensorBilin (sparseMatVecTensor R S) from rfl,
    totalComplexity_coordinatePolynomials_of_eval (sparseMatVecTensor R S) _
    (fun x y => tensorBilin_apply _ x y)]
  have h := two_mul_totalComplexity R m n N S
  have h' : ⌈(N : ℚ) / 2⌉ ≤ (StraightLine.totalComplexity
      (sparseMatVecTensor R S).bilinearPolynomial : ℤ) := by
    rw [Int.ceil_le]
    have : (N : ℚ) ≤ 2 * (StraightLine.totalComplexity
        (sparseMatVecTensor R S).bilinearPolynomial : ℚ) := by exact_mod_cast h
    push_cast
    linarith
  exact_mod_cast h'

end MatrixAlgebras.R000164