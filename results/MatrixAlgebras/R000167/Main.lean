import Catalogue.Maps.SymmetricMatrixVectorProduct
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import Mathlib.Data.Rat.Floor
import Catalogue.RankHelpers.MatrixCoordinates
import OpenTanuki.Bilinear.Quantities
import OpenTanuki.Catalogue.SelectionFlattening

/-! Every program for the symmetric matrix-vector product reads all n(n+1)/2 + n inputs and returns n outputs, so it performs at least n(n+1)/2 operations. -/

namespace MatrixAlgebras.R000167
open OpenTanuki OpenTanuki.Phase1 Catalogue Finset

theorem sym_sum {R : Type*} [CommRing R] {n : ℕ} (A : Fin n → Fin n → R)
    (hA : ∀ i j, A i j = A j i) (v : Fin n → R) (k : Fin n) :
    (A k k - ∑ l ∈ univ.erase k, A k l) * v k +
      ∑ p : {p : Fin n × Fin n // p.1 < p.2},
        A p.1.1 p.1.2 * (v p.1.1 + v p.1.2) * ((Pi.single p.1.1 (1 : R) : Fin n → R) k +
          (Pi.single p.1.2 (1 : R) : Fin n → R) k) = ∑ j, A k j * v j := by
  rw [← Finset.sum_subtype (univ.filter fun p : Fin n × Fin n => p.1 < p.2) (by simp)
    (fun p => A p.1 p.2 * (v p.1 + v p.2) * ((Pi.single p.1 (1 : R) : Fin n → R) k +
          (Pi.single p.2 (1 : R) : Fin n → R) k))]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have h1 : ∀ i : Fin n, (∑ j : Fin n, if i < j then A i j * (v i + v j) *
      ((Pi.single i (1 : R) : Fin n → R) k + (Pi.single j (1 : R) : Fin n → R) k) else 0) =
      (if k = i then ∑ j, (if k < j then A k j * (v k + v j) else 0) else 0) +
        (if i < k then A k i * (v k + v i) else 0) := by
    intro i
    have e : ∀ j, (if i < j then A i j * (v i + v j) *
        ((Pi.single i (1 : R) : Fin n → R) k + (Pi.single j (1 : R) : Fin n → R) k) else 0) =
        (if k = i then (if k < j then A k j * (v k + v j) else 0) else 0) +
          (if j = k then (if i < k then A k i * (v k + v i) else 0) else 0) := by
      intro j
      by_cases hij : i < j
      · by_cases hki : k = i
        · subst hki
          have hjk : j ≠ k := (ne_of_lt hij).symm
          simp [hij, hjk]
        · by_cases hjk : j = k
          · subst hjk
            simp [hij, hki, hA i j, add_comm]
          · simp [hij, hki, hjk, Ne.symm hjk]
      · by_cases hki : k = i
        · subst hki; simp [hij]
        · by_cases hjk : j = k
          · subst hjk; simp [hij]
          · simp [hij, hki, hjk]
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_add_distrib, Finset.sum_ite_eq']
    by_cases hki : k = i
    · simp [hki]
    · simp [hki]
  rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]
  have h2 : (∑ j, (if k < j then A k j * (v k + v j) else 0)) +
      (∑ i, (if i < k then A k i * (v k + v i) else 0)) =
      ∑ j ∈ univ.erase k, A k j * (v k + v j) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_erase_add _ _ (mem_univ k)]
    simp only [lt_irrefl, ite_false, add_zero]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hjk : j ≠ k := Finset.ne_of_mem_erase hj
    rcases lt_or_gt_of_ne hjk with h | h
    · simp [h, not_lt.mpr h.le]
    · simp [h, not_lt.mpr h.le]
  rw [h2, ← Finset.add_sum_erase _ _ (mem_univ k)]
  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

/-- The entry `(k, l)` of the symmetric matrix as a linear form in its coordinates. -/
noncomputable def entry (R : Type*) [CommRing R] (n : ℕ) (k l : Fin n) :
    (Fin (n * (n + 1) / 2) → R) →ₗ[R] R :=
  LinearMap.proj (upperCoord n (min k l) (max k l) min_le_max)

theorem entry_comm (R : Type*) [CommRing R] (n : ℕ) (k l : Fin n) : entry R n k l = entry R n l k := by
  unfold entry
  rw [upperCoord_congr (min_comm k l) (max_comm k l) _ min_le_max]

theorem card_half (n : ℕ) : n + n * (n - 1) / 2 = n * (n + 1) / 2 := by
  rcases n with _ | m
  · rfl
  · have e : (m + 1) * (m + 1 + 1) = (m + 1) * (m + 1 - 1) + 2 * (m + 1) := by
      rw [Nat.add_sub_cancel]; ring
    rw [e, Nat.add_mul_div_left _ _ (by norm_num)]
    ring

theorem rank_le (R : Type) [Field R] (n : ℕ) :
    bilinearRank (symmetricMatrixVectorProduct R n) ≤ n * (n + 1) / 2 := by
  classical
  let ι := Fin n ⊕ {p : Fin n × Fin n // p.1 < p.2}
  have hc : (Finset.univ : Finset ι).card = n * (n + 1) / 2 := by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype, card_lt_pairs,
      card_half]
  refine le_of_le_of_eq (bilinearRank_le_card_of_eq_sum (Finset.univ : Finset ι)
    (Sum.elim (fun i => entry R n i i - ∑ l ∈ univ.erase i, entry R n i l)
      (fun p => entry R n p.1.1 p.1.2))
    (Sum.elim (fun i => (LinearMap.proj i : (Fin n → R) →ₗ[R] R))
      (fun p => (LinearMap.proj p.1.1 : (Fin n → R) →ₗ[R] R) + LinearMap.proj p.1.2))
    (Sum.elim (fun i => (Pi.single i 1 : Fin n → R))
      (fun p => (Pi.single p.1.1 1 : Fin n → R) + Pi.single p.1.2 1))
    (fun x y => ?_)) hc
  funext k
  rw [Fintype.sum_sum_type]
  have := sym_sum (fun i j => entry R n i j x) (fun i j => by rw [entry_comm]) y k
  simp only [Sum.elim_inl, Sum.elim_inr, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    LinearMap.sub_apply, LinearMap.sum_apply, LinearMap.add_apply,
    LinearMap.coe_proj, Function.eval] at this ⊢
  have hf : symmetricMatrixVectorProduct R n x y k = ∑ j, entry R n k j x * y j := by
    simp [symmetricMatrixVectorProduct, entry]
  rw [hf, ← this, Finset.sum_eq_single_of_mem k (mem_univ k)
    (fun i _ hik => by simp [Ne.symm hik])]
  simp

theorem key (F : Type) [Field F] (n : ℕ) (a : Fin (n * (n + 1) / 2)) (i j : Fin n) (h : i ≤ j) :
    symmetricMatrixVectorProduct F n (Pi.single a 1) (Pi.single j 1) i =
      if upperCoord n i j h = a then 1 else 0 := by
  simp only [symmetricMatrixVectorProduct, LinearMap.mk₂_apply]
  rw [Finset.sum_eq_single j]
  · rw [upperCoord_congr (min_eq_left h) (max_eq_right h) _ h]
    simp [Pi.single_apply, eq_comm]
  · intro j' _ hj'
    simp [Pi.single_eq_of_ne hj']
  · simp

theorem le_borderRank (F : Type) [Field F] (n : ℕ) :
    n * (n + 1) / 2 ≤ bilinearBorderRank (symmetricMatrixVectorProduct F n) := by
  rw [bilinearBorderRank_eq (Pi.basisFun F _) (Pi.basisFun F _) (Pi.basisFun F _)]
  choose ui uj uh hu using exists_upperCoord (n := n)
  refine le_borderRank_of_selection_first _ (fun a => (uj a, ui a)) fun a a' => ?_
  simp only [bilinearTensor, Pi.basisFun_apply, Pi.basisFun_repr]
  rw [key F n a (ui a') (uj a') (uh a'), hu a']
  simp [eq_comm]

theorem cast_tri (n : ℕ) : (((n * (n + 1) / 2 : ℕ)) : ℚ) = (n : ℚ) * ((n : ℚ) + 1) / 2 := by
  rw [Nat.cast_div (Nat.even_mul_succ_self n).two_dvd (by norm_num)]
  push_cast
  ring

theorem main (R : Type) [Field R] (n : ℕ) :
    (((n : ℚ) * ((n : ℚ) + (1 : ℚ))) / (2 : ℚ)) ≤ ((OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials (Catalogue.symmetricMatrixVectorProduct R n)) : ℕ) : ℚ) := by
  rw [← cast_tri, Nat.cast_le]
  have h := add_le_totalComplexity_coordinatePolynomials (symmetricMatrixVectorProduct R n)
    (fun a => ?_) (fun j => ?_)
  · omega
  · obtain ⟨i, j, h, rfl⟩ := exists_upperCoord a
    exact ⟨j, i, by simp [key R n _ i j h]⟩
  · exact ⟨upperCoord n j j le_rfl, j, by simp [key R n _ j j le_rfl]⟩

end MatrixAlgebras.R000167