import Catalogue.RankHelpers.FiniteInstances
import Catalogue.MendelianGameticAlgebras
import Catalogue.TotalDegreeTruncatedPolynomialAlgebras
import Catalogue.Properties.TotalDegreeTruncatedPolynomialAlgebras
import Catalogue.RankHelpers.TotalDegreeTruncatedPolynomialAlgebras
import Catalogue.RankHelpers.NonassociativeBounds
import OpenTanuki.Tensor.Transform
import OpenTanuki.Catalogue.Gametic
import OpenTanuki.Algebra.NaiveBounds
import OpenTanuki.Algebra.LocalRank
import Mathlib.Basic.Real.Basic

/-! Over the real numbers, multiplication in the Mendelian gametic algebra with `n ≥ 2` alleles,
`e_i e_j = (e_i + e_j)/2`, has tensor rank `2n - 1`. In the basis `e_1, e_k - e_1` the products
become `e_1^2 = e_1`, `e_1 f_k = f_k e_1 = f_k/2`, and `f_k f_l = 0`, so after doubling the
coordinates of the `f_k` the structure constants are those of `ℝ[x_1, …, x_{n-1}]/𝔪^2`, a local
algebra of dimension `n`. Its rank is at least `2n - 1` by the Alder-Strassen bound, and only the
`2n - 1` products in which one factor is `1` are nonzero. -/

namespace MendelianGameticAlgebras.R004571
open OpenTanuki OpenTanuki.Phase1 Catalogue Module

section
variable {F : Type*} [Field F]

/-- The structure constants of `F ⊕ F^(n-1)` with `(F^(n-1))^2 = 0`, index `0` the identity. -/
def rsz (n : ℕ) : Tensor n n n F := fun a b c =>
  (if (a : ℕ) = 0 ∧ c = b then 1 else 0) + (if (b : ℕ) = 0 ∧ c = a then 1 else 0) -
    (if (a : ℕ) = 0 ∧ (b : ℕ) = 0 ∧ (c : ℕ) = 0 then 1 else 0)

theorem sum_ind_zero {n : ℕ} (f : Fin n → F) (z : Fin n) (hz : (z : ℕ) = 0) :
    ∑ j : Fin n, (if (j : ℕ) = 0 then (1 : F) else 0) * f j = f z := by
  rw [Fintype.sum_eq_single z]
  · simp [hz]
  · intro j hj
    have : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext (by omega))
    simp [this]

theorem sum_ind_eq {n : ℕ} (f : Fin n → F) (b : Fin n) :
    ∑ j : Fin n, (if (j : ℕ) = b then (1 : F) else 0) * f j = f b := by
  rw [Fintype.sum_eq_single b]
  · simp
  · intro j hj
    have : (j : ℕ) ≠ b := fun h => hj (Fin.ext h)
    simp [this]

/-- The change from the basis of alleles `e_i` to `e_0, e_k - e_0`. -/
def Pm (n : ℕ) : Matrix (Fin n) (Fin n) F := fun a i =>
  if (a : ℕ) = 0 then (if (i : ℕ) = 0 then 1 else 0)
  else (if (i : ℕ) = a then 1 else 0) - (if (i : ℕ) = 0 then 1 else 0)

def Sm (n : ℕ) : Matrix (Fin n) (Fin n) F := fun c o =>
  if (c : ℕ) = 0 then 1 else (if o = c then 2 else 0)

theorem inner_gametic (h2 : (2 : F) ≠ 0) {n : ℕ} (c i j : Fin n) :
    ∑ o, Sm n c o * Tensor.gametic (R := F) n i j o =
      if (c : ℕ) = 0 then 1 else ((if c = i then 1 else 0) + (if c = j then 1 else 0)) := by
  simp only [Sm, Tensor.gametic, div_eq_mul_inv]
  by_cases hc : (c : ℕ) = 0
  · simp only [hc, ite_true, one_mul, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ]
    rw [one_add_one_eq_two, mul_inv_cancel₀ h2]
  · simp only [hc, ite_false]
    rw [Fintype.sum_eq_single c]
    · simp only [ite_true, eq_comm (a := c)]
      rw [← mul_assoc, mul_comm (2 : F), mul_assoc, mul_inv_cancel₀ h2, mul_one]
    · intro o ho
      simp [ho]

theorem sum_Pm {n : ℕ} (f : Fin n → F) (b z : Fin n) (hz : (z : ℕ) = 0) :
    ∑ j, Pm n b j * f j = if (b : ℕ) = 0 then f z else f b - f z := by
  unfold Pm
  by_cases hb : (b : ℕ) = 0
  · simp only [hb, ite_true]
    exact sum_ind_zero f z hz
  · simp only [hb, ite_false, sub_mul, Finset.sum_sub_distrib]
    rw [sum_ind_eq f b, sum_ind_zero f z hz]

theorem rsz_eq_transform (h2 : (2 : F) ≠ 0) (n : ℕ) :
    (rsz n : Tensor n n n F) = Tensor.transform (Tensor.gametic n) (Pm n) (Pm n) (Sm n) := by
  funext a b c
  have z : Fin n := ⟨0, by have := a.isLt; omega⟩
  have hz : ∃ z : Fin n, (z : ℕ) = 0 := ⟨⟨0, by have := a.isLt; omega⟩, rfl⟩
  obtain ⟨z, hz⟩ := hz
  rw [Tensor.transform_apply]
  simp only [inner_gametic h2]
  rw [sum_Pm _ a z hz]
  simp only [sum_Pm _ b z hz]
  unfold rsz
  have hzE : ∀ x : Fin n, x = z ↔ (x : ℕ) = 0 := fun x => by rw [Fin.ext_iff, hz]
  by_cases ha : (a : ℕ) = 0 <;> by_cases hb : (b : ℕ) = 0 <;> by_cases hc : (c : ℕ) = 0 <;>
    simp only [ha, hb, hc, ite_true, ite_false, true_and, false_and, and_true, and_false] <;>
    by_cases hca : c = a <;> by_cases hcb : c = b <;> simp_all [Fin.ext_iff]

/-- The change back from `e_0, e_k - e_0` to the basis of alleles. -/
def Pm' (n : ℕ) : Matrix (Fin n) (Fin n) F := fun a i =>
  if (a : ℕ) = 0 then (if (i : ℕ) = 0 then 1 else 0)
  else (if (i : ℕ) = a then 1 else 0) + (if (i : ℕ) = 0 then 1 else 0)

def Sm' (n : ℕ) : Matrix (Fin n) (Fin n) F := fun c o =>
  if (c : ℕ) = 0 then (if (o : ℕ) = 0 then 1 else -(2 : F)⁻¹) else (if (o : ℕ) = c then (2 : F)⁻¹ else 0)

theorem sum_Pm' {n : ℕ} (f : Fin n → F) (b z : Fin n) (hz : (z : ℕ) = 0) :
    ∑ j, Pm' n b j * f j = if (b : ℕ) = 0 then f z else f b + f z := by
  unfold Pm'
  by_cases hb : (b : ℕ) = 0
  · simp only [hb, ite_true]
    exact sum_ind_zero f z hz
  · simp only [hb, ite_false, add_mul, Finset.sum_add_distrib]
    rw [sum_ind_eq f b, sum_ind_zero f z hz]

theorem sum_rsz {n : ℕ} (w : Fin n → F) (i j z : Fin n) (hz : (z : ℕ) = 0) :
    ∑ o, w o * rsz n i j o = (if (i : ℕ) = 0 then w j else 0) + (if (j : ℕ) = 0 then w i else 0) -
      (if (i : ℕ) = 0 ∧ (j : ℕ) = 0 then w z else 0) := by
  unfold rsz
  simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  congr 1
  congr 1
  · by_cases hi : (i : ℕ) = 0 <;> simp [hi]
  · by_cases hj : (j : ℕ) = 0 <;> simp [hj]
  · by_cases hi : (i : ℕ) = 0 <;> by_cases hj : (j : ℕ) = 0 <;> simp only [hi, hj, true_and,
      false_and, ite_false, ite_true, mul_zero, Finset.sum_const_zero]
    rw [Fintype.sum_eq_single z]
    · simp [hz]
    · intro o ho
      have : (o : ℕ) ≠ 0 := fun h => ho (Fin.ext (by omega))
      simp [this]

set_option maxHeartbeats 1000000 in
theorem gametic_eq_transform (h2 : (2 : F) ≠ 0) (n : ℕ) :
    (Tensor.gametic n : Tensor n n n F) = Tensor.transform (rsz n) (Pm' n) (Pm' n) (Sm' n) := by
  funext a b c
  obtain ⟨z, hz⟩ : ∃ z : Fin n, (z : ℕ) = 0 := ⟨⟨0, by have := a.isLt; omega⟩, rfl⟩
  rw [Tensor.transform_apply]
  simp only [sum_rsz _ _ _ z hz]
  rw [sum_Pm' _ a z hz]
  simp only [sum_Pm' _ b z hz]
  unfold Tensor.gametic Sm'
  simp only [Fin.ext_iff, hz]
  by_cases ha : (a : ℕ) = 0 <;> by_cases hb : (b : ℕ) = 0 <;> by_cases hc : (c : ℕ) = 0 <;>
    simp only [ha, hb, hc, ite_true, ite_false, and_true, and_false] <;>
    (try split_ifs) <;> first | (exfalso; omega) | ring1 | (field_simp; ring1)

end

/-- Reindexing all three modes along an equality of sizes keeps the tensor rank. -/
theorem tensorRank_cast {F : Type} [Field F] {m m' : ℕ} (h : m = m') (T : Tensor m m m F) :
    tensorRank (fun a b c => T (Fin.cast h.symm a) (Fin.cast h.symm b) (Fin.cast h.symm c) :
      Tensor m' m' m' F) = tensorRank T := by
  subst h
  rfl

/-- Every exponent vector with sum `t` has entries summing to `t`. -/
theorem sum_of_mem_vecsOfSum : ∀ (r t : ℕ) (v : Fin r → ℕ), v ∈ vecsOfSum r t → ∑ i, v i = t
  | 0, t, v, hv => by
    rw [vecsOfSum] at hv
    split_ifs at hv with ht
    · simp [ht]
    · simp at hv
  | r + 1, t, v, hv => by
    rw [vecsOfSum, List.mem_flatMap] at hv
    obtain ⟨a, ha, hv⟩ := hv
    rw [List.mem_map] at hv
    obtain ⟨w, hw, rfl⟩ := hv
    rw [List.mem_range] at ha
    rw [Fin.sum_univ_succ, Fin.cons_zero]
    simp only [Fin.cons_succ]
    rw [sum_of_mem_vecsOfSum r (t - a) w hw]
    omega

theorem totalDegreeMonomials_one (r : ℕ) :
    totalDegreeMonomials r 1 = vecsOfSum r 0 ++ vecsOfSum r 1 := by
  simp [totalDegreeMonomials, List.range_succ]

theorem length_vecsOfSum_zero' (r : ℕ) : (vecsOfSum r 0).length = 1 := by
  cases r with
  | zero => rfl
  | succ r => rw [length_vecsOfSum_succ]; simp

/-- A basis monomial of `ℂ[x_1, …, x_r]/𝔪^2` has degree at most one, and degree one unless it is
the first. -/
theorem sum_getElem (r : ℕ) (a : ℕ) (ha : a < (totalDegreeMonomials r 1).length) :
    ∑ i, (totalDegreeMonomials r 1)[a] i = if a = 0 then 0 else 1 := by
  have h0 := length_vecsOfSum_zero' r
  have key : ∀ (L : List (Fin r → ℕ)) (_ : L = vecsOfSum r 0 ++ vecsOfSum r 1) (a : ℕ)
      (ha : a < L.length), ∑ i, L[a] i = if a = 0 then 0 else 1 := by
    intro L hL a ha
    subst hL
    split_ifs with h
    · subst h
      rw [List.getElem_append_left (by omega)]
      exact sum_of_mem_vecsOfSum r 0 _ (List.getElem_mem _)
    · rw [List.getElem_append_right (by omega)]
      exact sum_of_mem_vecsOfSum r 1 _ (List.getElem_mem _)
  exact key _ (totalDegreeMonomials_one r) a ha


theorem length_td (n : ℕ) (hn : 1 ≤ n) : (totalDegreeMonomials (n - 1) 1).length = n := by
  rw [length_totalDegreeMonomials_choose]; simp; omega

/-- The total-degree algebra `F[x_1, …, x_{n-1}]/𝔪^2` has the structure constants `rsz`. -/
theorem td_eq_rsz (F : Type) [Field F] (n : ℕ) (hn : 1 ≤ n) (a b c : Fin n) :
    TotalDegreeTruncatedPolynomialAlgebras.tensor (n - 1) 1 F (Fin.cast (length_td n hn).symm a)
      (Fin.cast (length_td n hn).symm b) (Fin.cast (length_td n hn).symm c) = rsz n a b c := by
  set L := totalDegreeMonomials (n - 1) 1 with hL
  have hnd : L.Nodup := Catalogue.nodup_totalDegreeMonomials _ _
  have hs : ∀ (x : ℕ) (hx : x < L.length), ∑ i, L[x] i = if x = 0 then 0 else 1 :=
    fun x hx => sum_getElem (n - 1) x hx
  have hzero : ∀ (hx : 0 < L.length), L[0] = 0 := by
    intro hx
    have := hs 0 hx
    simp only [ite_true] at this
    funext i
    exact (Finset.sum_eq_zero_iff.mp this) i (Finset.mem_univ i)
  have key : (L[(a : ℕ)]'(by rw [length_td n hn]; exact a.isLt) +
      L[(b : ℕ)]'(by rw [length_td n hn]; exact b.isLt) =
      L[(c : ℕ)]'(by rw [length_td n hn]; exact c.isLt)) ↔
      (((a : ℕ) = 0 ∧ c = b) ∨ ((b : ℕ) = 0 ∧ c = a)) := by
    constructor
    · intro e
      have he := congrArg (fun v : Fin (n - 1) → ℕ => ∑ k, v k) e
      simp only [Pi.add_apply, Finset.sum_add_distrib] at he
      rw [hs, hs, hs] at he
      by_cases ha : (a : ℕ) = 0
      · left
        refine ⟨ha, ?_⟩
        have h0 : L[(a : ℕ)]'(by rw [length_td n hn]; exact a.isLt) = 0 := by
          simp only [ha]; exact hzero _
        rw [h0, zero_add] at e
        exact Fin.ext ((hnd.getElem_inj_iff).mp e.symm)
      · have hb : (b : ℕ) = 0 := by
          by_contra hb
          simp only [ha, hb, ite_false] at he
          split_ifs at he; omega
        right
        refine ⟨hb, ?_⟩
        have h0 : L[(b : ℕ)]'(by rw [length_td n hn]; exact b.isLt) = 0 := by
          simp only [hb]; exact hzero _
        rw [h0, add_zero] at e
        exact Fin.ext ((hnd.getElem_inj_iff).mp e.symm)
    · rintro (⟨ha, rfl⟩ | ⟨hb, rfl⟩)
      · have h0 : L[(a : ℕ)]'(by rw [length_td n hn]; exact a.isLt) = 0 := by
          simp only [ha]; exact hzero _
        rw [h0, zero_add]
      · have h0 : L[(b : ℕ)]'(by rw [length_td n hn]; exact b.isLt) = 0 := by
          simp only [hb]; exact hzero _
        rw [h0, add_zero]
  unfold TotalDegreeTruncatedPolynomialAlgebras.tensor rsz
  simp only [Fin.getElem_fin, Fin.val_cast]
  rw [if_congr key rfl rfl]
  by_cases ha : (a : ℕ) = 0 <;> by_cases hb : (b : ℕ) = 0 <;> by_cases hc : (c : ℕ) = 0 <;>
    by_cases hca : c = a <;> by_cases hcb : c = b <;> simp_all [Fin.ext_iff]

theorem rsz_upper (F : Type) [Field F] (n : ℕ) (hn : 1 ≤ n) : tensorRank (rsz n : Tensor n n n F) ≤ 2 * n - 1 := by
  classical
  let z : Fin n := ⟨0, by omega⟩
  let A : Finset (Fin n × Fin n) := {z} ×ˢ Finset.univ
  let B : Finset (Fin n × Fin n) := Finset.univ ×ˢ {z}
  have hAB : A ∩ B = {(z, z)} := by
    ext ⟨a, b⟩
    simp only [A, B, Finset.mem_inter, Finset.mem_product, Finset.mem_singleton, Finset.mem_univ,
      and_true, true_and, Prod.mk.injEq]
  have hcard : (A ∪ B).card = 2 * n - 1 := by
    have h := Finset.card_union_add_card_inter A B
    rw [hAB] at h
    have hA : A.card = n := by simp [A]
    have hB : B.card = n := by simp [B]
    rw [hA, hB, Finset.card_singleton] at h
    omega
  refine (tensorRank_le_card_support_pairs _ (A ∪ B) fun i j hij o => ?_).trans hcard.le
  have hi : (i : ℕ) ≠ 0 := fun h => hij (Finset.mem_union_left _ (by simp [A, z, Fin.ext_iff, h]))
  have hj : (j : ℕ) ≠ 0 := fun h => hij (Finset.mem_union_right _ (by simp [B, z, Fin.ext_iff, h]))
  simp [rsz, hi, hj]

theorem rsz_lower (F : Type) [Field F] (n : ℕ) (hn : 1 ≤ n) : 2 * n - 1 ≤ tensorRank (rsz n : Tensor n n n F) := by
  let := Algebra.ofModule (R := F) (A := TotalDegreeTruncatedPolynomialAlgebras (n - 1) 1 F)
    smul_mul_assoc mul_smul_comm
  have : IsLocalRing (TotalDegreeTruncatedPolynomialAlgebras (n - 1) 1 F) :=
    TotalDegreeTruncatedPolynomialAlgebras.isLocal (n - 1) 1 F
  have h := algebraRank_alderStrassen_local F (TotalDegreeTruncatedPolynomialAlgebras (n - 1) 1 F)
  rw [finrank_eq_of_basis (TotalDegreeTruncatedPolynomialAlgebras.basis (n - 1) 1 F)] at h
  have h5 : 2 * n - 1 = 2 * (totalDegreeMonomials (n - 1) 1).length - 1 := by rw [length_td n hn]
  have h' : 2 * n - 1 ≤ tensorRank (TotalDegreeTruncatedPolynomialAlgebras.tensor (n - 1) 1 F) :=
    le_of_le_of_eq (h5 ▸ h) (algebraRank_structAlg _)
  rw [← tensorRank_cast (length_td n hn)] at h'
  have hT : (fun a b c => TotalDegreeTruncatedPolynomialAlgebras.tensor (n - 1) 1 F
      (Fin.cast (length_td n hn).symm a) (Fin.cast (length_td n hn).symm b)
      (Fin.cast (length_td n hn).symm c) : Tensor n n n F) = rsz n := by
    funext a b c; exact td_eq_rsz F n hn a b c
  rwa [hT] at h'

/-- Over every field in which `2 ≠ 0`, the gametic algebra with `n ≥ 1` alleles has tensor rank
`2n - 1`. -/
theorem gametic_rank (F : Type) [Field F] (h2 : (2 : F) ≠ 0) (n : ℕ) (hn : 1 ≤ n) :
    tensorRank (Tensor.gametic n : Tensor n n n F) = 2 * n - 1 := by
  apply le_antisymm
  · rw [gametic_eq_transform h2 n]
    exact (tensorRank_transform_le _ _ _ _).trans (rsz_upper F n hn)
  · refine (rsz_lower F n hn).trans ?_
    rw [rsz_eq_transform h2 n]
    exact tensorRank_transform_le _ _ _ _

theorem main (n : ℕ) [Invertible (2 : ℝ)] (h_n : 2 ≤ n) :
    OpenTanuki.bilinearRank (Catalogue.mendelianGameticMultiplication n ℝ) = (2 * n - 1) := by
  rw [show OpenTanuki.bilinearRank (Catalogue.mendelianGameticMultiplication n ℝ) =
    tensorRank (Tensor.gametic n : Tensor n n n ℝ) from algebraRank_structAlg _]
  exact gametic_rank ℝ two_ne_zero n (by omega)

end MendelianGameticAlgebras.R004571