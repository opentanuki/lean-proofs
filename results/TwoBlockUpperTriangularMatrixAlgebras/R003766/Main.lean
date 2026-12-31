import Catalogue.TwoBlockUpperTriangularMatrixAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import OpenTanuki.Catalogue.Schoolbook

namespace TwoBlockUpperTriangularMatrixAlgebras.R003766
open OpenTanuki Catalogue

theorem tb_repr (a b : ℕ) (R : Type) [CommRing R] (x : TwoBlockUpperTriangularMatrixAlgebras a b R)
    (i j : Fin (a + b)) (h : (i : ℕ) < a ∨ a ≤ (j : ℕ)) :
    (TwoBlockUpperTriangularMatrixAlgebras.basis a b R).repr x (twoBlockCoord a b i j h) =
      x.1 i j := by
  rw [TwoBlockUpperTriangularMatrixAlgebras.basis, Module.Basis.repr_reindex_apply,
    Module.Basis.ofEquivFun_repr_apply]
  exact congrArg (fun q : Fin (a + b) × Fin (a + b) => x.1 q.1 q.2) (get_positionEquiv_symm _ _)

theorem tb_apply (a b : ℕ) (R : Type) [CommRing R] (i j : Fin (a + b))
    (h : (i : ℕ) < a ∨ a ≤ (j : ℕ)) :
    (TwoBlockUpperTriangularMatrixAlgebras.basis a b R (twoBlockCoord a b i j h) :
      Matrix (Fin (a + b)) (Fin (a + b)) R) = Matrix.single i j 1 := by
  rw [TwoBlockUpperTriangularMatrixAlgebras.basis, Module.Basis.reindex_apply,
    Module.Basis.coe_ofEquivFun]
  exact patternMatrix_single (R := R) (twoBlockPattern a b) (i, j)
    (by simpa [twoBlockPattern] using h)

/-- The positions of the basis indices. -/
def tbE (a b : ℕ) : Fin (a ^ 2 + a * b + b ^ 2) ≃
    {x : Fin (a + b) × Fin (a + b) // twoBlockPattern a b x = true} :=
  (finCongr (length_twoBlockPositions a b).symm).trans (positionEquiv (twoBlockPattern a b))

theorem tbE_symm (a b : ℕ) (i j : Fin (a + b)) (h : twoBlockPattern a b (i, j) = true) :
    (tbE a b).symm ⟨(i, j), h⟩ = twoBlockCoord a b i j (by simpa [twoBlockPattern] using h) := rfl

theorem tb_entry (a b : ℕ) (R : Type) [Field R] (x y o : Fin (a ^ 2 + a * b + b ^ 2)) :
    structureTensor (TwoBlockUpperTriangularMatrixAlgebras.basis a b R) x y o =
      if ((tbE a b x).1.2 = (tbE a b y).1.1 ∧ (tbE a b o).1.1 = (tbE a b x).1.1 ∧
        (tbE a b o).1.2 = (tbE a b y).1.2) then 1 else 0 := by
  obtain ⟨⟨⟨i, j⟩, hx⟩, rfl⟩ := (tbE a b).symm.surjective x
  obtain ⟨⟨⟨k, l⟩, hy⟩, rfl⟩ := (tbE a b).symm.surjective y
  obtain ⟨⟨⟨p, q⟩, ho⟩, rfl⟩ := (tbE a b).symm.surjective o
  simp only [Equiv.apply_symm_apply]
  rw [tbE_symm, tbE_symm, tbE_symm, structureTensor_apply, tb_repr, Subalgebra.coe_mul, tb_apply,
    tb_apply]
  by_cases hjk : j = k
  · subst hjk
    rw [Matrix.single_mul_single_same, Matrix.single_apply]
    by_cases h2 : i = p ∧ l = q
    · obtain ⟨rfl, rfl⟩ := h2
      simp
    · have h3 : ¬ (j = j ∧ p = i ∧ q = l) := fun h => h2 ⟨h.2.1.symm, h.2.2.symm⟩
      rw [ite_eq_right h2, ite_eq_right h3]
  · have h0 : (Matrix.single i j (1 : R) * Matrix.single k l 1 :
        Matrix (Fin (a + b)) (Fin (a + b)) R) p q = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun z _ => ?_
      by_cases hz : j = z
      · subst hz
        simp [Matrix.single_apply, Ne.symm hjk]
      · simp [Matrix.single_apply, hz]
    rw [h0, ite_eq_right (fun h => hjk h.1)]

/-- The integer structure constants of `T_{a,b}`. -/
def tbZ (a b : ℕ) : Tensor (a ^ 2 + a * b + b ^ 2) (a ^ 2 + a * b + b ^ 2) (a ^ 2 + a * b + b ^ 2) ℤ :=
  fun x y o => if ((tbE a b x).1.2 = (tbE a b y).1.1 ∧ (tbE a b o).1.1 = (tbE a b x).1.1 ∧
    (tbE a b o).1.2 = (tbE a b y).1.2) then 1 else 0

theorem tb_pat (a b : ℕ) {i j l : Fin (a + b)} (h1 : twoBlockPattern a b (i, j) = true)
    (h2 : twoBlockPattern a b (j, l) = true) : twoBlockPattern a b (i, l) = true := by
  simp only [twoBlockPattern, decide_eq_true_eq] at h1 h2 ⊢
  omega

theorem tb_fiber (a b : ℕ) (t : Fin (a + b) × Fin (a + b)) :
    (Finset.univ.filter fun o : Fin (a ^ 2 + a * b + b ^ 2) => (tbE a b o).1 = t).card =
      if twoBlockPattern a b t = true then 1 else 0 := by
  split_ifs with h
  · rw [Finset.card_eq_one]
    refine ⟨(tbE a b).symm ⟨t, h⟩, ?_⟩
    ext o
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro ho
      rw [Equiv.eq_symm_apply]
      exact Subtype.ext ho
    · rintro rfl
      simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro o _ ho
    exact h (ho ▸ (tbE a b o).2)

/-- The number of composable pairs of basis matrix units. -/
theorem tb_triples (a b : ℕ) :
    (Finset.univ.filter fun t : Fin (a + b) × Fin (a + b) × Fin (a + b) =>
      twoBlockPattern a b (t.1, t.2.1) = true ∧ twoBlockPattern a b (t.2.1, t.2.2) = true).card =
      a ^ 3 + b ^ 3 + a ^ 2 * b + a * b ^ 2 := by
  have hlt : (Finset.univ.filter fun i : Fin (a + b) => (i : ℕ) < a).card = a := by
    rw [Fin.card_filter_val_lt]
    omega
  have hge : (Finset.univ.filter fun i : Fin (a + b) => ¬((i : ℕ) < a)).card = b := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i : Fin (a + b) => (i : ℕ) < a)
    rw [hlt, Finset.card_univ, Fintype.card_fin] at h
    omega
  have hsplit : (Finset.univ.filter fun t : Fin (a + b) × Fin (a + b) × Fin (a + b) =>
      twoBlockPattern a b (t.1, t.2.1) = true ∧ twoBlockPattern a b (t.2.1, t.2.2) = true) =
      ((Finset.univ.filter fun i : Fin (a + b) => (i : ℕ) < a) ×ˢ
        ((Finset.univ.filter fun i : Fin (a + b) => (i : ℕ) < a) ×ˢ Finset.univ)) ∪
      (Finset.univ ×ˢ ((Finset.univ.filter fun i : Fin (a + b) => ¬((i : ℕ) < a)) ×ˢ
        (Finset.univ.filter fun i : Fin (a + b) => ¬((i : ℕ) < a)))) := by
    ext ⟨p, k, q⟩
    simp only [twoBlockPattern, decide_eq_true_eq, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_product, and_true]
    omega
  have hdisj : Disjoint ((Finset.univ.filter fun i : Fin (a + b) => (i : ℕ) < a) ×ˢ
        ((Finset.univ.filter fun i : Fin (a + b) => (i : ℕ) < a) ×ˢ Finset.univ))
      (Finset.univ ×ˢ ((Finset.univ.filter fun i : Fin (a + b) => ¬((i : ℕ) < a)) ×ˢ
        (Finset.univ.filter fun i : Fin (a + b) => ¬((i : ℕ) < a)))) := by
    rw [Finset.disjoint_left]
    rintro ⟨p, k, q⟩ h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product] at h1 h2
    omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product,
    Finset.card_product, Finset.card_product, hlt, hge, Finset.card_univ, Fintype.card_fin]
  ring

theorem tbZ_eq_one (a b : ℕ) (x y o : Fin (a ^ 2 + a * b + b ^ 2)) :
    tbZ a b x y o = 1 ↔ ((tbE a b x).1.2 = (tbE a b y).1.1 ∧
      (tbE a b o).1 = ((tbE a b x).1.1, (tbE a b y).1.2)) := by
  unfold tbZ
  rw [Prod.ext_iff]
  split_ifs with h
  · simp only [true_iff]
    exact ⟨h.1, h.2.1, h.2.2⟩
  · simp only [zero_ne_one, false_iff]
    exact fun h' => h ⟨h'.1, h'.2.1, h'.2.2⟩

theorem tb_count (a b : ℕ) :
    ∑ o : Fin (a ^ 2 + a * b + b ^ 2), (2 * (Finset.univ.filter fun xy :
      Fin (a ^ 2 + a * b + b ^ 2) × Fin (a ^ 2 + a * b + b ^ 2) =>
        tbZ a b xy.1 xy.2 o = 1).card - 1) ≤
      2 * (a ^ 3 + b ^ 3 + a ^ 2 * b + a * b ^ 2) - (a ^ 2 + b ^ 2 + a * b) := by
  classical
  -- every output has a term
  have hpos : ∀ o : Fin (a ^ 2 + a * b + b ^ 2), 1 ≤ (Finset.univ.filter fun xy :
      Fin (a ^ 2 + a * b + b ^ 2) × Fin (a ^ 2 + a * b + b ^ 2) =>
        tbZ a b xy.1 xy.2 o = 1).card := by
    intro o
    obtain ⟨⟨⟨p, q⟩, h⟩, rfl⟩ := (tbE a b).symm.surjective o
    have hpp : twoBlockPattern a b (p, p) = true := by
      simp only [twoBlockPattern, decide_eq_true_eq]
      omega
    refine Finset.card_pos.mpr ⟨((tbE a b).symm ⟨(p, p), hpp⟩, (tbE a b).symm ⟨(p, q), h⟩), ?_⟩
    rw [Finset.mem_filter, tbZ_eq_one]
    simp
  -- double counting
  have hN : ∑ o : Fin (a ^ 2 + a * b + b ^ 2), (Finset.univ.filter fun xy :
      Fin (a ^ 2 + a * b + b ^ 2) × Fin (a ^ 2 + a * b + b ^ 2) =>
        tbZ a b xy.1 xy.2 o = 1).card = a ^ 3 + b ^ 3 + a ^ 2 * b + a * b ^ 2 := by
    have h1 : ∑ o : Fin (a ^ 2 + a * b + b ^ 2), (Finset.univ.filter fun xy :
        Fin (a ^ 2 + a * b + b ^ 2) × Fin (a ^ 2 + a * b + b ^ 2) =>
          tbZ a b xy.1 xy.2 o = 1).card =
        ∑ xy : Fin (a ^ 2 + a * b + b ^ 2) × Fin (a ^ 2 + a * b + b ^ 2),
          (if (tbE a b xy.1).1.2 = (tbE a b xy.2).1.1 then 1 else 0) := by
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun xy _ => ?_
      rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
      by_cases hcomp : (tbE a b xy.1).1.2 = (tbE a b xy.2).1.1
      · rw [ite_eq_left hcomp]
        have hf : (Finset.univ.filter fun o => tbZ a b xy.1 xy.2 o = 1) =
            Finset.univ.filter fun o => (tbE a b o).1 = ((tbE a b xy.1).1.1, (tbE a b xy.2).1.2) :=
          Finset.filter_congr fun o _ => by rw [tbZ_eq_one]; simp [hcomp]
        rw [hf, tb_fiber]
        have hp : twoBlockPattern a b ((tbE a b xy.1).1.1, (tbE a b xy.2).1.2) = true := by
          refine tb_pat a b (j := (tbE a b xy.1).1.2) ?_ ?_
          · exact (tbE a b xy.1).2
          · rw [hcomp]; exact (tbE a b xy.2).2
        rw [ite_eq_left hp]
      · rw [ite_eq_right hcomp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro o _ ho
        rw [tbZ_eq_one] at ho
        exact hcomp ho.1
    rw [h1, ← Finset.sum_filter, ← Finset.card_eq_sum_ones, ← tb_triples]
    refine Finset.card_bij (fun xy _ => ((tbE a b xy.1).1.1, (tbE a b xy.1).1.2, (tbE a b xy.2).1.2))
      (fun xy hxy => ?_) (fun xy hxy xy' hxy' he => ?_) (fun t ht => ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy ⊢
      refine ⟨(tbE a b xy.1).2, ?_⟩
      rw [hxy, Prod.mk.eta]
      exact (tbE a b xy.2).2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hxy hxy'
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, h2, h3⟩ := he
      have hx : xy.1 = xy'.1 := (tbE a b).injective (Subtype.ext (Prod.ext h1 h2))
      have hy : xy.2 = xy'.2 :=
        (tbE a b).injective (Subtype.ext (Prod.ext (by rw [← hxy, ← hxy', h2]) h3))
      exact Prod.ext hx hy
    · obtain ⟨i, j, l⟩ := t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      refine ⟨((tbE a b).symm ⟨(i, j), ht.1⟩, (tbE a b).symm ⟨(j, l), ht.2⟩), ?_, ?_⟩
      · simp
      · simp
  have h2 : ∑ o : Fin (a ^ 2 + a * b + b ^ 2), (2 * (Finset.univ.filter fun xy :
      Fin (a ^ 2 + a * b + b ^ 2) × Fin (a ^ 2 + a * b + b ^ 2) =>
        tbZ a b xy.1 xy.2 o = 1).card - 1) + ∑ _o : Fin (a ^ 2 + a * b + b ^ 2), 1 =
      2 * ∑ o : Fin (a ^ 2 + a * b + b ^ 2), (Finset.univ.filter fun xy :
        Fin (a ^ 2 + a * b + b ^ 2) × Fin (a ^ 2 + a * b + b ^ 2) =>
          tbZ a b xy.1 xy.2 o = 1).card := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun o _ => by have := hpos o; omega
  have h3 : ∑ _o : Fin (a ^ 2 + a * b + b ^ 2), (1 : ℕ) = a ^ 2 + a * b + b ^ 2 := by simp
  have h4 : a ^ 2 + b ^ 2 + a * b = a ^ 2 + a * b + b ^ 2 := by ring
  omega

theorem main (a b : ℕ) (R : Type) [Field R] (h_a : 2 ≤ a) (h_b : 2 ≤ b) :
    OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.TwoBlockUpperTriangularMatrixAlgebras.basis a b R) (Catalogue.TwoBlockUpperTriangularMatrixAlgebras.basis a b R) (Catalogue.TwoBlockUpperTriangularMatrixAlgebras.basis a b R) (Catalogue.twoBlockUpperTriangularMatrixMultiplication a b R)) ≤ (2 * (a ^ 3 + b ^ 3 + a ^ 2 * b + a * b ^ 2) - (a ^ 2 + b ^ 2 + a * b)) := by
  have _ha := h_a
  have _hb := h_b
  rw [Catalogue.twoBlockUpperTriangularMatrixMultiplication, coordinatePolynomialsIn_mul]
  refine (Tensor.totalComplexity_le_schoolbook (tbZ a b) _ (fun x y o => ?_)
    (fun x y o => ?_)).trans (tb_count a b)
  · rw [tb_entry]
    simp only [tbZ]
    split_ifs <;> simp
  · simp only [tbZ]
    split_ifs <;> simp

end TwoBlockUpperTriangularMatrixAlgebras.R003766