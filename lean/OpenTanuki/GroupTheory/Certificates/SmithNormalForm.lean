import OpenTanuki.GroupTheory.FGAbelian
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Quotient.Pi

/-! A certificate for the Smith normal form of a rectangular integer matrix.
The certificate contains row and column transformations and their inverses. The checker multiplies
these matrices, checks the diagonal and divisibility chain, and yields an additive isomorphism
from the cokernel of the original matrix to the product of its diagonal cyclic quotients. -/

namespace OpenTanuki.GroupTheory

open Matrix

/-- The proposed nonnegative diagonal and the transformations realizing it. -/
structure SmithCertificate (m n : ℕ) where
  /-- The row transformation. -/
  left : Matrix (Fin m) (Fin m) ℤ
  /-- The inverse of the row transformation. -/
  leftInv : Matrix (Fin m) (Fin m) ℤ
  /-- The column transformation. -/
  right : Matrix (Fin n) (Fin n) ℤ
  /-- The inverse of the column transformation. -/
  rightInv : Matrix (Fin n) (Fin n) ℤ
  /-- The diagonal in order, including units and any zeros. -/
  factors : Fin (min m n) → ℕ

namespace SmithCertificate

variable {m n : ℕ}

/-- The diagonal entry in a row, taken as zero when that row has no diagonal position. -/
def rowFactor (c : SmithCertificate m n) (i : Fin m) : ℕ :=
  if h : i.val < min m n then c.factors ⟨i.val, h⟩ else 0

/-- The rectangular diagonal matrix specified by the certificate. -/
def diagonal (c : SmithCertificate m n) : Matrix (Fin m) (Fin n) ℤ :=
  Matrix.of fun i j => if i.val = j.val then (c.rowFactor i : ℤ) else 0

/-- The proposed inverses, matrix identity, and divisibility chain can be checked by integer
arithmetic. -/
def check (c : SmithCertificate m n) (A : Matrix (Fin m) (Fin n) ℤ) : Bool :=
  decide (c.left * c.leftInv = 1) && decide (c.leftInv * c.left = 1) &&
  decide (c.right * c.rightInv = 1) && decide (c.rightInv * c.right = 1) &&
  decide (c.left * A * c.right = c.diagonal) &&
  decide (∀ i j : Fin (min m n), i ≤ j → c.factors i ∣ c.factors j)

/-- Acceptance is equivalent to the two inverse identities for each transformation, the
transformed matrix identity, and the divisibility chain. -/
theorem check_iff (c : SmithCertificate m n) (A : Matrix (Fin m) (Fin n) ℤ) :
    c.check A = true ↔ c.left * c.leftInv = 1 ∧ c.leftInv * c.left = 1 ∧
    c.right * c.rightInv = 1 ∧ c.rightInv * c.right = 1 ∧
    c.left * A * c.right = c.diagonal ∧
    (∀ i j : Fin (min m n), i ≤ j → c.factors i ∣ c.factors j) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc]

/-- The accepted row transformation as an invertible matrix. -/
def leftUnit (c : SmithCertificate m n) {A : Matrix (Fin m) (Fin n) ℤ} (h : c.check A = true) :
    GL (Fin m) ℤ :=
  ⟨c.left, c.leftInv, (c.check_iff A |>.mp h).1, (c.check_iff A |>.mp h).2.1⟩

/-- The accepted column transformation as an invertible matrix. -/
def rightUnit (c : SmithCertificate m n) {A : Matrix (Fin m) (Fin n) ℤ} (h : c.check A = true) :
    GL (Fin n) ℤ :=
  ⟨c.right, c.rightInv, (c.check_iff A |>.mp h).2.2.1, (c.check_iff A |>.mp h).2.2.2.1⟩

/-- The unit row transformation descends to an equivalence of the original and diagonal
cokernels. -/
def equivDiagonalQuotient (c : SmithCertificate m n) {A : Matrix (Fin m) (Fin n) ℤ}
    (h : c.check A = true) :
    ((Fin m → ℤ) ⧸ LinearMap.range (Matrix.toLin' A)) ≃ₗ[ℤ]
      ((Fin m → ℤ) ⧸ LinearMap.range (Matrix.toLin' c.diagonal)) := by
  let e := (Matrix.GeneralLinearGroup.toLin (c.leftUnit h)).toLinearEquiv
  let f := (Matrix.GeneralLinearGroup.toLin (c.rightUnit h)).toLinearEquiv
  have hr : LinearMap.range (Matrix.toLin' c.right) = ⊤ :=
    LinearMap.range_eq_top.mpr f.surjective
  refine Submodule.Quotient.equiv _ _ e ?_
  have hD := (c.check_iff A |>.mp h).2.2.2.2.1
  change (LinearMap.range (Matrix.toLin' A)).map (Matrix.toLin' c.left) = _
  rw [← hD, Matrix.toLin'_mul, LinearMap.range_comp_of_range_eq_top _ hr, Matrix.toLin'_mul,
    LinearMap.range_comp]

private theorem diagonal_mulVec (c : SmithCertificate m n) (x : Fin n → ℤ) (i : Fin m) :
    (c.diagonal *ᵥ x) i =
      if h : i.val < n then (c.rowFactor i : ℤ) * x ⟨i.val, h⟩ else 0 := by
  unfold Matrix.mulVec dotProduct
  by_cases h : i.val < n
  · rw [dite_eq_left h, Finset.sum_eq_single ⟨i.val, h⟩]
    · simp [diagonal]
    · intro j _ hj
      have hi : i.val ≠ j.val := fun eq => hj (Fin.ext eq.symm)
      simp only [diagonal, Matrix.of_apply, ite_eq_right hi, zero_mul]
    · simp
  · rw [dite_eq_right h, Finset.sum_eq_zero]
    intro j _
    have hi : i.val ≠ j.val := fun eq => h (eq.symm ▸ j.isLt)
    simp only [diagonal, Matrix.of_apply, ite_eq_right hi, zero_mul]

private theorem rowFactor_eq_zero (c : SmithCertificate m n) (i : Fin m) (h : ¬i.val < n) :
    c.rowFactor i = 0 := by
  have h' : ¬i.val < min m n := fun hmin => h (lt_of_lt_of_le hmin (min_le_right _ _))
  exact dite_eq_right h'

private theorem range_diagonal (c : SmithCertificate m n) :
    LinearMap.range (Matrix.toLin' c.diagonal) = Submodule.pi Set.univ
      (fun i : Fin m => Submodule.span ℤ ({(c.rowFactor i : ℤ)} : Set ℤ)) := by
  ext a
  simp only [Submodule.mem_pi, Set.mem_univ, forall_true_left,
    Submodule.mem_span_singleton, smul_eq_mul, LinearMap.mem_range, Matrix.toLin'_apply]
  constructor
  · rintro ⟨x, rfl⟩ i
    rw [diagonal_mulVec]
    split_ifs with hi
    · exact ⟨x ⟨i.val, hi⟩, mul_comm _ _⟩
    · exact ⟨0, zero_mul _⟩
  · intro h
    choose x hx using h
    refine ⟨fun j => if hj : j.val < m then x ⟨j.val, hj⟩ else 0, ?_⟩
    funext i
    rw [diagonal_mulVec]
    by_cases hi : i.val < n
    · rw [dite_eq_left hi, dite_eq_left (show (⟨i.val, hi⟩ : Fin n).val < m from i.isLt)]
      change (c.rowFactor i : ℤ) * x i = a i
      rw [mul_comm]
      exact hx i
    · rw [dite_eq_right hi]
      have hr := rowFactor_eq_zero c i hi
      simpa only [hr, Int.natCast_zero, mul_zero] using hx i

/-- An accepted certificate identifies the additive presentation with the product of the
cyclic quotients on the diagonal, with `ZMod 0` for a free coordinate. -/
noncomputable def equivCyclicQuotients (c : SmithCertificate m n) {A : Matrix (Fin m) (Fin n) ℤ}
    (h : c.check A = true) :
    ((Fin m → ℤ) ⧸ LinearMap.range (Matrix.toLin' A)) ≃+ ((i : Fin m) → ZMod (c.rowFactor i)) :=
  (c.equivDiagonalQuotient h).toAddEquiv.trans <|
    (Submodule.quotEquivOfEq _ _ (range_diagonal c)).toAddEquiv.trans <|
      (Submodule.quotientPi (fun i : Fin m => Submodule.span ℤ ({(c.rowFactor i : ℤ)} : Set ℤ))).toAddEquiv.trans <|
        AddEquiv.piCongrRight fun i => (Int.quotientSpanEquivZMod (c.rowFactor i : ℤ)).toAddEquiv

private def freeRows (c : SmithCertificate m n) : Finset (Fin m) :=
  Finset.univ.filter fun i => c.rowFactor i = 0

private def torsionRows (c : SmithCertificate m n) : Finset (Fin m) :=
  Finset.univ.filter fun i => 2 ≤ c.rowFactor i

/-- The number of free coordinates specified by the certificate. -/
def freeRank (c : SmithCertificate m n) : ℕ := c.freeRows.card

/-- The number of nontrivial finite cyclic coordinates specified by the certificate. -/
def torsionCount (c : SmithCertificate m n) : ℕ := c.torsionRows.card

/-- The finite cyclic moduli of the certificate, in diagonal order. -/
def torsionFactors (c : SmithCertificate m n) (i : Fin c.torsionCount) : ℕ :=
  c.rowFactor (c.torsionRows.orderEmbOfFin rfl i)

/-- The nontrivial finite cyclic moduli of an accepted certificate are invariant factors. -/
theorem isInvariantFactors_torsionFactors (c : SmithCertificate m n) {A : Matrix (Fin m) (Fin n) ℤ}
    (h : c.check A = true) : IsInvariantFactors c.torsionFactors := by
  constructor
  · intro i
    exact (Finset.mem_filter.mp (c.torsionRows.orderEmbOfFin_mem rfl i)).2
  · intro i j hij
    let inRow : Fin c.torsionCount ↪o Fin m := c.torsionRows.orderEmbOfFin rfl
    have hle : (inRow i).val ≤ (inRow j).val := inRow.monotone hij
    change c.rowFactor (inRow i) ∣ c.rowFactor (inRow j)
    by_cases hj : (inRow j).val < min m n
    · have hi := lt_of_le_of_lt hle hj
      simp only [rowFactor, dite_eq_left hi, dite_eq_left hj]
      exact (c.check_iff A |>.mp h).2.2.2.2.2 _ _ hle
    · simp only [rowFactor, dite_eq_right hj]
      exact dvd_zero _

private def splitCyclicQuotients (c : SmithCertificate m n) :
    ((i : Fin m) → ZMod (c.rowFactor i)) ≃+
      (((i : c.freeRows) → ZMod (c.rowFactor i.val)) ×
        ((i : c.torsionRows) → ZMod (c.rowFactor i.val))) where
  toFun x := (fun i => x i.val, fun i => x i.val)
  invFun x i :=
    if h : i ∈ c.freeRows then x.1 ⟨i, h⟩
    else if h : i ∈ c.torsionRows then x.2 ⟨i, h⟩
    else 0
  left_inv x := by
    funext i
    by_cases hfree : i ∈ c.freeRows
    · simp only [dite_eq_left hfree]
    · by_cases htor : i ∈ c.torsionRows
      · simp only [dite_eq_right hfree, dite_eq_left htor]
      · have h1 : c.rowFactor i = 1 := by
          have hnzero : c.rowFactor i ≠ 0 :=
            fun h => hfree (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          have hnlarge : ¬2 ≤ c.rowFactor i :=
            fun h => htor (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h⟩)
          omega
        have : Subsingleton (ZMod (c.rowFactor i)) := by rw [h1]; infer_instance
        exact Subsingleton.elim _ _
  right_inv x := by
    apply Prod.ext <;> funext i
    · simp only [dite_eq_left i.property]
    · have ht := (Finset.mem_filter.mp i.property).2
      have hf : i.val ∉ c.freeRows := by
        intro h
        have hz := (Finset.mem_filter.mp h).2
        omega
      simp only [dite_eq_right hf, dite_eq_left i.property]
  map_add' _ _ := rfl

/-- An accepted certificate identifies the presented abelian group with its free coordinates
and invariant factors. -/
noncomputable def equivFGAb (c : SmithCertificate m n) {A : Matrix (Fin m) (Fin n) ℤ}
    (h : c.check A = true) :
    ((Fin m → ℤ) ⧸ LinearMap.range (Matrix.toLin' A)) ≃+ FGAb c.freeRank c.torsionFactors := by
  have hfree (i : c.freeRows) : c.rowFactor i.val = 0 :=
    (Finset.mem_filter.mp i.property).2
  let castFree : ((i : c.freeRows) → ZMod (c.rowFactor i.val)) ≃+ (c.freeRows → ℤ) :=
    AddEquiv.piCongrRight fun i => (ZMod.ringEquivCongr (hfree i)).toAddEquiv
  let freeIso := castFree.trans
    ⟨Equiv.piCongrLeft' (fun _ => ℤ) (c.freeRows.orderIsoOfFin rfl).toEquiv.symm, fun _ _ => rfl⟩
  let torsionIso : ((i : c.torsionRows) → ZMod (c.rowFactor i.val)) ≃+
      ((i : Fin c.torsionCount) → ZMod (c.torsionFactors i)) :=
    ⟨Equiv.piCongrLeft' _ (c.torsionRows.orderIsoOfFin rfl).toEquiv.symm, fun _ _ => rfl⟩
  exact (c.equivCyclicQuotients h).trans ((splitCyclicQuotients c).trans (freeIso.prodCongr torsionIso))

end SmithCertificate

end OpenTanuki.GroupTheory
