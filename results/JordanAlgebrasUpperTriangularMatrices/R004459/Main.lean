import Catalogue.JordanAlgebrasUpperTriangularMatrices
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Rat.Floor
import Catalogue.Properties.JordanAlgebrasUpperTriangularMatrices
import OpenTanuki.Bilinear.NaiveBounds

/-! In the Jordan product (XY + YX)/2 of upper triangular matrices, each diagonal entry costs one product x_ii y_ii, each entry (i, l) with i < l costs the two products (x_ii + x_ll) y_il and x_il (y_ii + y_ll) for its boundary terms, and each triple i < j < l the two products x_ij y_jl and x_jl y_ij: n + n(n-1) + n(n-1)(n-2)/3 products. (Border rank is at most rank.) -/

namespace JordanAlgebrasUpperTriangularMatrices.R004459
open OpenTanuki Catalogue Finset

/-- A sum over `j` of a function vanishing outside `p ≤ j ≤ q`. -/
theorem sum_window {F : Type*} [CommRing F] {n : ℕ} (p q : Fin n) (f : Fin n → F)
    (h1 : ∀ j, j < p → f j = 0) (h2 : ∀ j, q < j → f j = 0) :
    ∑ j, f j = (if p = q then f p else 0) + (if p < q then f p + f q else 0) +
      ∑ j, (if p < j ∧ j < q then f j else 0) := by
  have e : ∀ j, f j = (if j = p then (if p = q then f p else 0) else 0) +
      (if j = p then (if p < q then f p else 0) else 0) +
      (if j = q then (if p < q then f q else 0) else 0) +
      (if p < j ∧ j < q then f j else 0) := by
    intro j
    by_cases hjp : j < p
    · have hq : ¬ (j = q ∧ p < q) := fun h => absurd (h.1 ▸ h.2) (not_lt.mpr hjp.le)
      rw [h1 j hjp]
      simp only [ne_of_lt hjp, ite_false, not_and_of_not_left _ (not_lt.mpr hjp.le), add_zero]
      by_cases hjq : j = q
      · subst hjq
        simp [not_lt.mpr hjp.le]
      · simp [hjq]
    by_cases hqj : q < j
    · rw [h2 j hqj]
      have hjq : j ≠ q := (ne_of_lt hqj).symm
      simp only [hjq, ite_false, not_and_of_not_right _ (not_lt.mpr hqj.le), add_zero]
      by_cases hjp' : j = p
      · subst hjp'
        simp [(ne_of_lt hqj).symm, not_lt.mpr hqj.le]
      · simp [hjp']
    push Not at hjp hqj
    by_cases hjp' : j = p
    · subst hjp'
      by_cases hjq : j = q
      · subst hjq; simp
      · have hlt : j < q := lt_of_le_of_ne hqj hjq
        simp [hjq, hlt]
    · have hpj : p < j := lt_of_le_of_ne hjp (Ne.symm hjp')
      by_cases hjq : j = q
      · subst hjq; simp [hjp', hpj]
      · have hlt : j < q := lt_of_le_of_ne hqj hjq
        simp [hjp', hjq, hpj, hlt]
  rw [Finset.sum_congr rfl fun j _ => e j]
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  by_cases hpq : p = q
  · subst hpq; simp
  · simp only [hpq, ite_false, zero_add]
    split_ifs <;> simp

theorem sel_pairs {F : Type*} [CommRing F] {n : ℕ} (p q : Fin n) (w : F) (g : Fin n × Fin n → F) :
    ∑ x : {x : Fin n × Fin n // x.1 < x.2}, g x.1 * (if x.1.1 = p ∧ x.1.2 = q then w else 0) =
      if p < q then g (p, q) * w else 0 := by
  rw [← Finset.sum_subtype (univ.filter fun x : Fin n × Fin n => x.1 < x.2) (by simp)
    (fun x => g x * if x.1 = p ∧ x.2 = q then w else 0)]
  rw [Finset.sum_filter, Fintype.sum_prod_type]
  have e : ∀ a b : Fin n, (if a < b then g (a, b) * (if a = p ∧ b = q then w else 0) else 0) =
      if a = p then (if b = q then (if p < q then g (p, q) * w else 0) else 0) else 0 := by
    intro a b
    by_cases ha : a = p
    · subst ha
      by_cases hb : b = q
      · subst hb; simp
      · simp [hb]
    · simp [ha]
  rw [Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => e a b]
  simp

theorem sel_triples {F : Type*} [CommRing F] {n : ℕ} (p q : Fin n) (w : F)
    (g : Fin n → Fin n → Fin n → F) :
    ∑ t : (Σ j : Fin n, (Iio j) × (Ioi j)),
        g t.1 t.2.1 t.2.2 * (if (t.2.1 : Fin n) = p ∧ (t.2.2 : Fin n) = q then w else 0) =
      ∑ j, if p < j ∧ j < q then g j p q * w else 0 := by
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  have e1 : ∀ i : Fin n, (∑ l ∈ (Ioi j).attach, g j i ↑l * if i = p ∧ (l : Fin n) = q then w else 0) =
      ∑ l ∈ Ioi j, g j i l * if i = p ∧ l = q then w else 0 := fun i =>
    Finset.sum_attach (Ioi j) (fun l => g j i l * if i = p ∧ l = q then w else 0)
  simp only [Finset.univ_eq_attach, e1]
  rw [Finset.sum_attach (Iio j) (fun i => ∑ l ∈ Ioi j, g j i l * if i = p ∧ l = q then w else 0)]
  simp only [ite_and, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_Iio]
  by_cases hpj : p < j <;> by_cases hjq : j < q <;> simp [hpj, hjq]

/-- The entries of the symmetrized product of two upper triangular matrices. -/
theorem jordan_entry {F : Type*} [Field F] [Invertible (2 : F)] {n : ℕ}
    (X Y : Matrix (Fin n) (Fin n) F) (hX : ∀ p q : Fin n, q < p → X p q = 0)
    (hY : ∀ p q : Fin n, q < p → Y p q = 0) (p q : Fin n) :
    (⅟(2 : F) • (X * Y + Y * X)) p q =
      (if p = q then X p p * Y p p else 0) +
      (if p < q then (X p p + X q q) * Y p q * ⅟2 else 0) +
      (if p < q then X p q * (Y p p + Y q q) * ⅟2 else 0) +
      (∑ j, if p < j ∧ j < q then X p j * Y j q * ⅟2 else 0) +
      (∑ j, if p < j ∧ j < q then X j q * Y p j * ⅟2 else 0) := by
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.mul_apply, smul_eq_mul]
  rw [sum_window p q (fun j => X p j * Y j q) (fun j hj => by simp [hX p j hj])
      (fun j hj => by simp [hY j q hj]),
    sum_window p q (fun j => Y p j * X j q) (fun j hj => by simp [hY p j hj])
      (fun j hj => by simp [hX j q hj])]
  have h2 : (⅟2 : F) * 2 = 1 := invOf_mul_self 2
  have s1 : (∑ j, if p < j ∧ j < q then X p j * Y j q * ⅟2 else 0) =
      ⅟2 * ∑ j, (if p < j ∧ j < q then X p j * Y j q else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> ring
  have s2 : (∑ j, if p < j ∧ j < q then X j q * Y p j * ⅟2 else 0) =
      ⅟2 * ∑ j, (if p < j ∧ j < q then Y p j * X j q else 0) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; split_ifs <;> ring
  rw [s1, s2]
  by_cases hpq : p = q
  · subst hpq
    simp only [lt_irrefl, ite_true, ite_false, add_zero]
    linear_combination (X p p * Y p p) * h2
  · simp only [hpq, ite_false, zero_add]
    split_ifs <;> ring

theorem six_mul_sum3 (n : ℕ) : 6 * ∑ j ∈ range n, j * (n - 1 - j) = n * (n - 1) * (n - 2) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : ∑ j ∈ range n, j * (n + 1 - 1 - j) =
        ∑ j ∈ range n, j * (n - 1 - j) + ∑ j ∈ range n, j := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : j < n := Finset.mem_range.mp hj
      rw [show n + 1 - 1 - j = (n - 1 - j) + 1 by omega]
      ring
    rw [Finset.sum_range_succ, e1, show n + 1 - 1 - n = 0 by omega, mul_zero, add_zero, mul_add, ih]
    have h2 := Finset.sum_range_id_mul_two n
    rcases n with _ | _ | n
    · simp
    · simp
    · simp only [Nat.add_sub_cancel] at h2 ⊢
      rw [show n + 1 + 1 - 2 = n by omega, show n + 1 + 1 + 1 - 2 = n + 1 by omega]
      nlinarith [h2]

/-- The triples `i < j < l`, indexed by the middle index. -/
abbrev Trip (n : ℕ) := Σ j : Fin n, (Iio j) × (Ioi j)

theorem card_trip (n : ℕ) : 6 * Fintype.card (Trip n) = n * (n - 1) * (n - 2) := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Fintype.card_coe, Fin.card_Iio, Fin.card_Ioi]
  rw [Fin.sum_univ_eq_sum_range (fun j => j * (n - 1 - j)), six_mul_sum3]

/-- The products of the decomposition: one per diagonal entry, two per pair `i < l`, and two
per triple `i < j < l`. -/
abbrev Idx (n : ℕ) := Fin n ⊕ {x : Fin n × Fin n // x.1 < x.2} ⊕ {x : Fin n × Fin n // x.1 < x.2} ⊕
  Trip n ⊕ Trip n

/-- The entry `(i, j)` of a matrix as a linear form. -/
def ent {F : Type*} [CommRing F] {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) F →ₗ[F] F where
  toFun M := M i j
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem ent_apply {F : Type*} [CommRing F] {n : ℕ} (i j : Fin n) (M : Matrix (Fin n) (Fin n) F) :
    ent i j M = M i j := rfl

open JordanAlgebrasUpperTriangularMatrices Catalogue.Properties.JordanAlgebras in
/-- The map `x ↦ ∑ a, x_a E_a` into the matrices, as a linear map. -/
def embL (n : ℕ) (F : Type*) [Field F] [Invertible (2 : F)] :
    JordanAlgebrasUpperTriangularMatrices n F →ₗ[F] Matrix (Fin n) (Fin n) F where
  toFun x := embed (fun a => basisMatrix n F a) x
  map_add' x y := by
    simp only [embed, StructAlg.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [embed, StructAlg.smul_apply, mul_smul, Finset.smul_sum, RingHom.id_apply]

theorem sel_diag {F : Type*} [CommRing F] {n : ℕ} (p q : Fin n) (g : Fin n → F) :
    ∑ i, g i * (if i = p ∧ i = q then (1 : F) else 0) = if p = q then g p else 0 := by
  by_cases hpq : p = q
  · subst hpq; simp
  · simp only [hpq, ite_false]
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases hip : i = p
    · subst hip; simp [hpq]
    · simp [hip]

theorem sel_diag' {F : Type*} [CommRing F] {n : ℕ} (p q : Fin n) (g : Fin n → F) :
    ∑ i, (if i = p ∧ i = q then g i else 0) = if p = q then g p else 0 := by
  have := sel_diag p q g
  simp only [mul_ite, mul_one, mul_zero] at this
  exact this

theorem sel_pairs' {F : Type*} [CommRing F] {n : ℕ} (p q : Fin n) (w : F) (g : Fin n → Fin n → F) :
    ∑ x : {x : Fin n × Fin n // x.1 < x.2},
        (if x.1.1 = p ∧ x.1.2 = q then g x.1.1 x.1.2 * w else 0) =
      if p < q then g p q * w else 0 := by
  have := sel_pairs p q w (fun z => g z.1 z.2)
  simp only [mul_ite, mul_zero] at this
  exact this

theorem sel_triples' {F : Type*} [CommRing F] {n : ℕ} (p q : Fin n) (w : F)
    (g : Fin n → Fin n → Fin n → F) :
    ∑ t : Trip n, (if (t.2.1 : Fin n) = p ∧ (t.2.2 : Fin n) = q then g t.1 t.2.1 t.2.2 * w else 0) =
      ∑ j, if p < j ∧ j < q then g j p q * w else 0 := by
  have := sel_triples p q w g
  simp only [mul_ite, mul_zero] at this
  exact this

open JordanAlgebrasUpperTriangularMatrices Catalogue.Properties.JordanAlgebras in
theorem rank_le (n : ℕ) (F : Type) [Field F] [Invertible (2 : F)] :
    bilinearRank (triangularJordanProduct n F) ≤ Fintype.card (Idx n) := by
  classical
  let liftM : Matrix (Fin n) (Fin n) F → JordanAlgebrasUpperTriangularMatrices n F :=
    fun M => StructAlg.equivFun.symm (fun a => coord n F a M)
  have hlift : ∀ M : Matrix (Fin n) (Fin n) F, (∀ p q : Fin n, (q : ℕ) < p → M p q = 0) →
      embL n F (liftM M) = M := fun M hM => by
    show embed (fun a => basisMatrix n F a) (StructAlg.equivFun.symm _) = M
    unfold embed
    simp only [StructAlg.equivFun_symm_apply]
    exact reconstruct n F M hM
  have hup : ∀ x : JordanAlgebrasUpperTriangularMatrices n F, ∀ p q : Fin n, q < p →
      embL n F x p q = 0 := fun x p q hqp => by
    show embed (fun a => basisMatrix n F a) x p q = 0
    simp only [embed, Matrix.sum_apply, Matrix.smul_apply, basisMatrix, smul_eq_mul]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [ite_eq_right fun e => by
      have := pos_lt n a; rw [← e] at this; exact absurd hqp (not_lt.mpr (Fin.le_def.mpr this.1))]
    simp
  let A : Idx n → Matrix (Fin n) (Fin n) F →ₗ[F] F :=
    Sum.elim (fun i => ent i i) (Sum.elim (fun x => ent x.1.1 x.1.1 + ent x.1.2 x.1.2)
      (Sum.elim (fun x => ent x.1.1 x.1.2) (Sum.elim (fun t => ent (t.2.1 : Fin n) t.1)
        (fun t => ent t.1 (t.2.2 : Fin n)))))
  let B : Idx n → Matrix (Fin n) (Fin n) F →ₗ[F] F :=
    Sum.elim (fun i => ent i i) (Sum.elim (fun x => ent x.1.1 x.1.2)
      (Sum.elim (fun x => ent x.1.1 x.1.1 + ent x.1.2 x.1.2) (Sum.elim (fun t => ent t.1 (t.2.2 : Fin n))
        (fun t => ent (t.2.1 : Fin n) t.1))))
  let M : Idx n → Matrix (Fin n) (Fin n) F :=
    Sum.elim (fun i => Matrix.single i i 1) (Sum.elim (fun x => ⅟(2 : F) • Matrix.single x.1.1 x.1.2 1)
      (Sum.elim (fun x => ⅟(2 : F) • Matrix.single x.1.1 x.1.2 1)
        (Sum.elim (fun t => ⅟(2 : F) • Matrix.single (t.2.1 : Fin n) (t.2.2 : Fin n) 1)
          (fun t => ⅟(2 : F) • Matrix.single (t.2.1 : Fin n) (t.2.2 : Fin n) 1))))
  have hM : ∀ t, ∀ p q : Fin n, (q : ℕ) < p → M t p q = 0 := by
    rintro (i | x | x | t | t) p q hqp <;>
      simp only [M, Sum.elim_inl, Sum.elim_inr, Matrix.smul_apply, Matrix.single_apply, smul_eq_mul]
    · split_ifs with h
      · exfalso; obtain ⟨rfl, rfl⟩ := h; omega
      · rfl
    all_goals split_ifs with h
    all_goals first
      | (exfalso; obtain ⟨rfl, rfl⟩ := h; have := x.2; rw [Fin.lt_def] at this; omega)
      | (exfalso; obtain ⟨h1, h2⟩ := h
         have a1 := t.2.1.2; have a2 := t.2.2.2
         rw [Finset.mem_Iio, Fin.lt_def] at a1; rw [Finset.mem_Ioi, Fin.lt_def] at a2
         rw [← h1, ← h2] at hqp; omega)
      | simp
  refine (bilinearRank_le_card_of_eq_sum (Finset.univ : Finset (Idx n))
    (fun t => (A t).comp (embL n F)) (fun t => (B t).comp (embL n F)) (fun t => liftM (M t))
    (fun x y => ?_)).trans (by rw [Finset.card_univ])
  apply (embed_mul n F).1
  change embL n F (x * y) = embL n F (∑ t, _)
  rw [map_sum]
  simp only [map_smul, hlift _ (hM _)]
  have hxy : embL n F (x * y) = ⅟(2 : F) • (embL n F x * embL n F y + embL n F y * embL n F x) :=
    (embed_mul n F).2 x y
  rw [hxy]
  ext p q
  rw [jordan_entry _ _ (hup x) (hup y) p q]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    A, B, M, LinearMap.comp_apply, LinearMap.add_apply, ent_apply, Matrix.single_apply, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  have g1 := sel_diag' p q (fun i => embL n F x i i * embL n F y i i)
  have g2 := sel_pairs' p q ⅟(2 : F) (fun a b => (embL n F x a a + embL n F x b b) * embL n F y a b)
  have g3 := sel_pairs' p q ⅟(2 : F) (fun a b => embL n F x a b * (embL n F y a a + embL n F y b b))
  have g4 := sel_triples' p q ⅟(2 : F) (fun j i l => embL n F x i j * embL n F y j l)
  have g5 := sel_triples' p q ⅟(2 : F) (fun j i l => embL n F x j l * embL n F y i j)
  rw [g1, g2, g3, g4, g5]
  ring

theorem card_bound (n : ℕ) (h_n : 2 ≤ n) :
    ((Fintype.card (Idx n) : ℕ) : ℚ) = (n : ℚ) ^ 2 + (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) / 3 := by
  have hc := card_trip n
  have hcard : Fintype.card (Idx n) = n + (n * (n - 1) / 2 + (n * (n - 1) / 2 +
      (Fintype.card (Trip n) + Fintype.card (Trip n)))) := by
    simp only [Idx, Fintype.card_sum, Fintype.card_fin, Fintype.card_subtype, card_lt_pairs]
  have h1 : ((n * (n - 1) / 2 : ℕ) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) / 2 := by
    rw [Nat.cast_div (Nat.even_mul_pred_self n).two_dvd (by norm_num), Nat.cast_mul,
      Nat.cast_sub (by omega)]
    simp
  have h2 : (6 : ℚ) * (Fintype.card (Trip n) : ℚ) = (n : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2) := by
    have := congrArg (Nat.cast : ℕ → ℚ) hc
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ n),
      Nat.cast_sub h_n] at this
    simpa using this
  rw [hcard]
  push_cast [h1]
  linarith

theorem main (n : ℕ) (F : Type) [Field F] [CharZero F] [Invertible (2 : F)] (h_n : 2 ≤ n) :
    ((OpenTanuki.bilinearBorderRank (Catalogue.triangularJordanProduct n F) : ℕ) : ℚ) ≤ (((n : ℚ) ^ 2) + ((((n : ℚ) * ((n : ℚ) - (1 : ℚ))) * ((n : ℚ) - (2 : ℚ))) / (3 : ℚ))) := by
  rw [← card_bound n h_n, Nat.cast_le]
  exact (bilinearBorderRank_le_bilinearRank _).trans (rank_le n F)

end JordanAlgebrasUpperTriangularMatrices.R004459