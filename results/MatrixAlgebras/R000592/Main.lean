import Catalogue.Maps.MatrixMultiplicationOneLayerBoundary
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount

namespace MatrixAlgebras.R000592
open OpenTanuki Catalogue

/-- Counting variables with a covering set `S` of outputs: if every variable has a nonzero
coefficient in some output of `S`, every program performs at least `m + n - |S|` operations. -/
theorem cover_le {R : Type} [CommRing R] {m n k : ℕ} (T : Tensor m n k R) (S : Finset (Fin k))
    (h₁ : ∀ i, ∃ j, ∃ o ∈ S, T i j o ≠ 0) (h₂ : ∀ j, ∃ i, ∃ o ∈ S, T i j o ≠ 0) :
    m + n ≤ S.card + StraightLine.totalComplexity T.bilinearPolynomial := by
  classical
  have hall : ∀ x : Fin (m + n), x ∈ S.biUnion fun o => (T.bilinearPolynomial o).vars := by
    intro x
    refine Fin.addCases (fun i => ?_) (fun j => ?_) x
    · obtain ⟨j, o, ho, h⟩ := h₁ i
      exact Finset.mem_biUnion.mpr ⟨o, ho, T.castAdd_mem_vars_bilinearPolynomial h⟩
    · obtain ⟨i, o, ho, h⟩ := h₂ j
      exact Finset.mem_biUnion.mpr ⟨o, ho, T.natAdd_mem_vars_bilinearPolynomial h⟩
  have h := StraightLine.card_vars_le_card_add_totalComplexity T.bilinearPolynomial
    (T.exists_computableWithin_bilinearPolynomial _) S (fun x _ => hall x)
  have huniv : (Finset.univ.biUnion fun o => (T.bilinearPolynomial o).vars) = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro x
    obtain ⟨o, -, hx⟩ := Finset.mem_biUnion.mp (hall x)
    exact Finset.mem_biUnion.mpr ⟨o, Finset.mem_univ _, hx⟩
  rw [huniv, Finset.card_univ, Fintype.card_fin] at h
  exact h

/-- The one-layer boundary reads every entry through the `a + c` outputs of the last column
above the corner and the last row left of the corner. -/
theorem ol_cover (R : Type) [Field R] (a b c : ℕ) (lam : R) (ha : 1 ≤ a) (hc : 1 ≤ c) :
    (a + 1) * (b + 1) + (b + 1) * (c + 1) ≤ (a + c) +
      StraightLine.totalComplexity (Tensor.oneLayerBoundary R a b c lam).bilinearPolynomial := by
  classical
  let S : Finset (Fin ((a + 1) * (c + 1))) :=
    (Finset.univ.image fun i : Fin a => finProdFinEquiv (Fin.castSucc i, Fin.last c)) ∪
      (Finset.univ.image fun k : Fin c => finProdFinEquiv (Fin.last a, Fin.castSucc k))
  have hS : S.card ≤ a + c := by
    refine (Finset.card_union_le _ _).trans (add_le_add ?_ ?_)
    · exact Finset.card_image_le.trans (by simp)
    · exact Finset.card_image_le.trans (by simp)
  have h := cover_le (Tensor.oneLayerBoundary R a b c lam) S (fun x => ?_) (fun y => ?_)
  · omega
  · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
    induction i using Fin.lastCases with
    | last =>
      refine ⟨finProdFinEquiv (j, Fin.castSucc ⟨0, hc⟩),
        finProdFinEquiv (Fin.last a, Fin.castSucc ⟨0, hc⟩),
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨⟨0, hc⟩, Finset.mem_univ _, rfl⟩), ?_⟩
      have h0 : (0 : ℕ) ≠ c := by omega
      simp [Tensor.oneLayerBoundary, h0]
    | cast i =>
      refine ⟨finProdFinEquiv (j, Fin.last c), finProdFinEquiv (Fin.castSucc i, Fin.last c),
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩), ?_⟩
      have hi : (i : ℕ) ≠ a := by omega
      simp [Tensor.oneLayerBoundary, hi]
  · obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective y
    induction k using Fin.lastCases with
    | last =>
      refine ⟨finProdFinEquiv (Fin.castSucc ⟨0, ha⟩, j),
        finProdFinEquiv (Fin.castSucc ⟨0, ha⟩, Fin.last c),
        Finset.mem_union_left _ (Finset.mem_image.mpr ⟨⟨0, ha⟩, Finset.mem_univ _, rfl⟩), ?_⟩
      have h0 : (0 : ℕ) ≠ a := by omega
      simp [Tensor.oneLayerBoundary, h0]
    | cast k =>
      refine ⟨finProdFinEquiv (Fin.last a, j), finProdFinEquiv (Fin.last a, Fin.castSucc k),
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩), ?_⟩
      have hk : (k : ℕ) ≠ c := by omega
      simp [Tensor.oneLayerBoundary, hk]

/-- The one-layer boundary of `⟨a + 1, b + 1, c + 1⟩` with `a, b, c ≥ 1`: outputs, and inputs
minus the covering outputs. -/
theorem ol_lower (R : Type) [Field R] (a b c : ℕ) (lam : R) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 1 ≤ c) :
    max ((a + 1) * (c + 1)) ((a + 1) * (b + 1) + (b + 1) * (c + 1) - (a + c)) ≤
      OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials
        (Catalogue.matrixMultiplicationOneLayerBoundary R a b c lam)) := by
  rw [coordinatePolynomials_of_eval _ _ fun _ _ => rfl]
  -- the middle index of each output: `b`, except `0` for the corner output
  let jj (z : Fin ((a + 1) * (c + 1))) : Fin (b + 1) :=
    if ((finProdFinEquiv.symm z).1 : ℕ) = a ∧ ((finProdFinEquiv.symm z).2 : ℕ) = c then 0
    else Fin.last b
  have h₁ : (a + 1) * (c + 1) ≤ StraightLine.totalComplexity
      (Tensor.oneLayerBoundary R a b c lam).bilinearPolynomial := by
    refine Tensor.le_totalComplexity_of_linearIndependent _ id
      (Tensor.linearIndependent_bilinearPolynomial _ id
        (fun z => finProdFinEquiv ((finProdFinEquiv.symm z).1, jj z))
        (fun z => finProdFinEquiv (jj z, (finProdFinEquiv.symm z).2)) (fun z z' hzz => ?_)
        (fun z => ?_))
    · obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective z
      obtain ⟨⟨i', k'⟩, rfl⟩ := finProdFinEquiv.surjective z'
      have hne : ¬ (i = i' ∧ k = k') := fun ⟨h1, h2⟩ => hzz (by rw [h1, h2])
      simp only [id, Tensor.oneLayerBoundary, Equiv.symm_apply_apply]
      rw [ite_eq_right]
      tauto
    · obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective z
      simp only [id, Tensor.oneLayerBoundary, Equiv.symm_apply_apply, jj, and_true]
      by_cases hik : (i : ℕ) = a ∧ (k : ℕ) = c
      · simp only [hik, and_self, ↓reduceIte, Fin.val_zero]
        have h0 : ¬ (0 = b) := by omega
        simp [h0]
      · simp only [hik, ↓reduceIte, Fin.val_last, lt_irrefl, false_and, and_false]
        rw [ite_eq_right]
        · exact one_ne_zero
        · tauto
  have h₃ := ol_cover R a b c lam ha hc
  have h₂ := Tensor.add_le_totalComplexity_of_forall (Tensor.oneLayerBoundary R a b c lam)
    (fun x => ?_) (fun y => ?_)
  · omega
  · obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective x
    by_cases hij : (i : ℕ) < a ∧ (j : ℕ) < b
    · refine ⟨finProdFinEquiv (j, Fin.last c), finProdFinEquiv (i, Fin.last c), ?_⟩
      have hia : (i : ℕ) ≠ a := by omega
      simp [Tensor.oneLayerBoundary, hia]
    · refine ⟨finProdFinEquiv (j, 0), finProdFinEquiv (i, 0), ?_⟩
      have hc0 : ¬ (0 = c) := by omega
      simp only [Tensor.oneLayerBoundary, Equiv.symm_apply_apply, and_self, ↓reduceIte,
        Fin.val_zero]
      rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
      exact one_ne_zero
  · obtain ⟨⟨j, k⟩, rfl⟩ := finProdFinEquiv.surjective y
    by_cases hjk : (j : ℕ) < b ∧ (k : ℕ) < c
    · refine ⟨finProdFinEquiv (Fin.last a, j), finProdFinEquiv (Fin.last a, k), ?_⟩
      have hkc : (k : ℕ) ≠ c := by omega
      simp [Tensor.oneLayerBoundary, hkc]
    · refine ⟨finProdFinEquiv (0, j), finProdFinEquiv (0, k), ?_⟩
      have ha0 : ¬ (0 = a) := by omega
      simp only [Tensor.oneLayerBoundary, Equiv.symm_apply_apply, and_self, ↓reduceIte,
        Fin.val_zero]
      rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
      exact one_ne_zero


theorem main (R : Type) [Field R] :
    30 ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomials (Catalogue.matrixMultiplicationOneLayerBoundary R 3 4 5 (0 : R))) := by
  have h := ol_lower R 3 4 5 (0 : R) (by norm_num) (by norm_num) (by norm_num)
  omega

end MatrixAlgebras.R000592