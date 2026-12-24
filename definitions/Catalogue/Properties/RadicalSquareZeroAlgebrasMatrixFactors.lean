import Catalogue.RadicalSquareZeroAlgebrasMatrixFactors
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the split associative algebras with radical square zero
`R(b, M) := ⊕_i M_{b_i}(F) ⊕ ⊕_{i,j} (F^{b_i × b_j})^{m_ij}` that the record O000272 asserts: for all
sizes `b`, all multiplicities `M`, and over every field, `R(b, M)` is associative
(`isAssociative`) and unital (`isUnital`).

The basis consists of matrix units, and the product of two matrix units is a matrix unit or zero:
`IsProduct x y z` says that `x y = z`, which happens when the column block of `x` is the row block
of `y`, their inner indices agree, and not both are bimodule units.

* A summand of a product has the row block of the first factor and the column block of the second,
  and it is a bimodule summand exactly when one factor is (`isProduct_blocks`), so both bracketings
  of a product of three matrix units are the same condition: matching blocks and indices, at most
  one bimodule unit, and the result in the summand of the bimodule unit, or of the last factor when
  all three are in simple factors (`left_iff`, `right_iff`). The partial product is therefore
  associative (`isProduct_assoc`), and so is `R(b, M)` (`isAssociative`).
* The sum of the diagonal matrix units `E_pp` of the simple factors is a two-sided identity
  (`unit_isLeftUnit`, `unit_isRightUnit`, `isUnital`). -/

namespace Catalogue.RadicalSquareZeroAlgebrasMatrixFactors

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal

variable {t : ℕ} {b : Fin t → ℕ} {M : Fin t → Fin t → ℕ}

/-- A matrix unit is determined by its summand, its row, and its column. -/
theorem index_ext {x y : Index t b M} (h1 : x.1 = y.1) (h2 : (x.2.1 : ℕ) = y.2.1)
    (h3 : (x.2.2 : ℕ) = y.2.2) : x = y := by
  obtain ⟨β, p, q⟩ := x
  obtain ⟨β', p', q'⟩ := y
  obtain rfl : β = β' := h1
  obtain rfl : p = p' := Fin.ext h2
  obtain rfl : q = q' := Fin.ext h3
  rfl

/-- A simple factor has the same block of rows and of columns. -/
theorem colBlock_of_not_isRight {β : Kind t M} (h : β.isRight = false) :
    colBlock β = rowBlock β := by
  rcases β with i | _
  · rfl
  · simp at h

/-- The summand of a product of two matrix units has the block of rows of the first factor and
the block of columns of the second, and it is a bimodule summand exactly when one factor is. -/
theorem isProduct_blocks {x y m : Index t b M} (h : IsProduct x y m) :
    rowBlock m.1 = rowBlock x.1 ∧ colBlock m.1 = colBlock y.1 ∧
      m.1.isRight = (x.1.isRight || y.1.isRight) := by
  obtain ⟨hb, -, hR, hm, -, -⟩ := h
  cases hx : x.1.isRight
  · have hy : colBlock x.1 = rowBlock x.1 := colBlock_of_not_isRight hx
    simp only [hx, Bool.false_eq_true, ↓reduceIte] at hm
    rw [hm]
    exact ⟨by rw [← hb, hy], rfl, by simp⟩
  · have hy : y.1.isRight = false := by
      cases hy : y.1.isRight
      · rfl
      · exact absurd ⟨hx, hy⟩ hR
    simp only [hx, ↓reduceIte] at hm
    rw [hm]
    exact ⟨rfl, by rw [colBlock_of_not_isRight hy, ← hb], by simp [hx]⟩

/-- The partial product of the matrix units is a partial function. -/
theorem isProduct_unique (x y z z' : Index t b M) (h : IsProduct x y z) (h' : IsProduct x y z') :
    z = z' :=
  index_ext (h.2.2.2.1.trans h'.2.2.2.1.symm) (h.2.2.2.2.1.trans h'.2.2.2.2.1.symm)
    (h.2.2.2.2.2.trans h'.2.2.2.2.2.symm)

/-- The condition for a product of three matrix units, symmetric in the bracketing: matching blocks
and indices, at most one bimodule unit, and the result in the summand of the bimodule unit, or of
the last factor when all three are in simple factors. -/
def TripleProduct (x y z l : Index t b M) : Prop :=
  colBlock x.1 = rowBlock y.1 ∧ colBlock y.1 = rowBlock z.1 ∧ (x.2.2 : ℕ) = y.2.1 ∧
    (y.2.2 : ℕ) = z.2.1 ∧ ¬ (x.1.isRight ∧ y.1.isRight) ∧ ¬ (x.1.isRight ∧ z.1.isRight) ∧
    ¬ (y.1.isRight ∧ z.1.isRight) ∧
    l.1 = (if x.1.isRight then x.1 else if y.1.isRight then y.1 else z.1) ∧
    (l.2.1 : ℕ) = x.2.1 ∧ (l.2.2 : ℕ) = z.2.2

/-- The product `(xy)z = l` is the triple product. -/
theorem left_iff (x y z l : Index t b M) :
    (∃ m, IsProduct x y m ∧ IsProduct m z l) ↔ TripleProduct x y z l := by
  constructor
  · rintro ⟨m, h1, h2⟩
    obtain ⟨hrow, hcol, hR⟩ := isProduct_blocks h1
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
    rw [hR] at b3
    refine ⟨a1, hcol ▸ b1, a2, by rw [← a6]; exact b2, a3, fun h => b3 (by simp [h.1, h.2]),
      fun h => b3 (by simp [h.1, h.2]), ?_, by rw [b5, a5], b6⟩
    rw [b4, hR, a4]
    cases x.1.isRight <;> cases y.1.isRight <;> simp
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    cases hx : x.1.isRight
    · have hxr : rowBlock x.1 = rowBlock y.1 := by rw [← colBlock_of_not_isRight hx, h1]
      let m : Index t b M := ⟨y.1, (⟨x.2.1, by rw [← hxr]; exact x.2.1.isLt⟩, y.2.2)⟩
      refine ⟨m, ⟨h1, h3, by simp [hx], by simp [m, hx], rfl, rfl⟩, ⟨h2, h4, ?_, ?_, h9, h10⟩⟩
      · simp only [m]
        intro h
        exact h7 h
      · simp only [m]
        rw [h8]
        simp [hx]
    · have hy : y.1.isRight = false := by
        cases hy : y.1.isRight
        · rfl
        · exact absurd ⟨hx, hy⟩ h5
      have hz : z.1.isRight = false := by
        cases hz : z.1.isRight
        · rfl
        · exact absurd ⟨hx, hz⟩ h6
      have hyc : colBlock y.1 = colBlock x.1 := by rw [colBlock_of_not_isRight hy, h1]
      let m : Index t b M := ⟨x.1, (x.2.1, ⟨y.2.2, by rw [← hyc]; exact y.2.2.isLt⟩)⟩
      refine ⟨m, ⟨h1, h3, by simp [hx, hy], by simp [m, hx], rfl, rfl⟩,
        ⟨by simp only [m]; rw [← hyc, h2], h4, by simp [hz], ?_, h9, h10⟩⟩
      simp only [m]
      rw [h8]
      simp [hx]

/-- The product `x(yz) = l` is the triple product. -/
theorem right_iff (x y z l : Index t b M) :
    (∃ m, IsProduct y z m ∧ IsProduct x m l) ↔ TripleProduct x y z l := by
  constructor
  · rintro ⟨m, h1, h2⟩
    obtain ⟨hrow, hcol, hR⟩ := isProduct_blocks h1
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
    obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
    rw [hR] at b3
    refine ⟨hrow ▸ b1, a1, by rw [b2, a5], a2, fun h => b3 (by simp [h.1, h.2]),
      fun h => b3 (by simp [h.1, h.2]), a3, ?_, b5, by rw [b6, a6]⟩
    rw [b4, a4]
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
    cases hy : y.1.isRight
    · have hzr : rowBlock z.1 = rowBlock y.1 := by rw [← h2, colBlock_of_not_isRight hy]
      let m : Index t b M := ⟨z.1, (⟨y.2.1, by rw [hzr]; exact y.2.1.isLt⟩, z.2.2)⟩
      refine ⟨m, ⟨h2, h4, by simp [hy], by simp [m, hy], rfl, rfl⟩,
        ⟨by simp only [m]; rw [hzr, h1], h3, by simpa [m] using h6, ?_, h9, h10⟩⟩
      simp only [m]
      rw [h8]
      simp [hy]
    · have hx : x.1.isRight = false := by
        cases hx : x.1.isRight
        · rfl
        · exact absurd ⟨hx, hy⟩ h5
      have hz : z.1.isRight = false := by
        cases hz : z.1.isRight
        · rfl
        · exact absurd ⟨hy, hz⟩ h7
      have hzc : colBlock z.1 = colBlock y.1 := by rw [colBlock_of_not_isRight hz, h2]
      let m : Index t b M := ⟨y.1, (y.2.1, ⟨z.2.2, by rw [← hzc]; exact z.2.2.isLt⟩)⟩
      refine ⟨m, ⟨h2, h4, by simp [hy, hz], by simp [m, hy], rfl, rfl⟩,
        ⟨h1, h3, by simp [hx], ?_, h9, h10⟩⟩
      simp only [m]
      rw [h8]
      simp [hx, hy]

/-- The partial product of the matrix units is associative. -/
theorem isProduct_assoc (x y z l : Index t b M) :
    (∃ m, IsProduct x y m ∧ IsProduct m z l) ↔ ∃ m, IsProduct y z m ∧ IsProduct x m l :=
  (left_iff x y z l).trans (right_iff x y z l).symm

/-- The structure constants of `R(b, M)` satisfy the associativity equations. -/
theorem tensor_assoc {F : Type*} [Field F] : IsAssoc (tensor t b M F) :=
  numbered_assoc _ (relTensor_assoc _ _ isProduct_unique isProduct_assoc
    (fun _ _ _ _ _ _ _ _ _ _ => rfl))

/-- The split algebra with radical square zero `R(b, M)` is associative, for all sizes and
multiplicities and over every field. -/
theorem isAssociative (t : ℕ) (b : Fin t → ℕ) (M : Fin t → Fin t → ℕ) (F : Type*) [Field F] :
    IsAssociative (RadicalSquareZeroAlgebrasMatrixFactors t b M F) :=
  isAssociative_iff.2 (StructAlg.mul_assoc_of_isAssoc tensor_assoc)

/-- The diagonal matrix unit `E_pp` of the simple factor `M_{b_i}(F)` at the row `p` of the
block `i`. -/
def diagUnit (i : Fin t) (p : Fin (b i)) : Index t b M := ⟨Sum.inl i, (p, p)⟩

/-- The coordinates of the sum of the diagonal matrix units of the simple factors. -/
def unitVec (F : Type*) [Field F] (x : Index t b M) : F :=
  if x.1.isRight = false ∧ (x.2.1 : ℕ) = x.2.2 then 1 else 0

/-- A diagonal unit of a simple factor is a `diagUnit`. -/
theorem eq_diagUnit {x : Index t b M} (h : x.1.isRight = false ∧ (x.2.1 : ℕ) = x.2.2) :
    ∃ i p, x = diagUnit i p := by
  obtain ⟨β, p, q⟩ := x
  rcases β with i | _
  · exact ⟨i, p, index_ext rfl rfl h.2.symm⟩
  · simp at h

/-- The sum of the diagonal units of the simple factors is a left identity. -/
theorem unit_isLeftUnit {F : Type*} [Field F] :
    IsLeftUnit (relTensor (IsProduct (t := t) (b := b) (M := M)) fun _ _ => (1 : F))
      (unitVec F) := by
  intro y z
  rw [sum_eq_single (diagUnit (rowBlock y.1) y.2.1) (fun x _ hx => ?_)
    (fun h => absurd (mem_univ _) h)]
  · have hu : unitVec F (diagUnit (M := M) (rowBlock y.1) y.2.1) = 1 := by
      simp [unitVec, diagUnit]
    rw [hu, one_mul, relTensor]
    by_cases hyz : y = z
    · subst hyz
      rw [ite_eq_left ⟨rfl, rfl, by simp [diagUnit], by simp [diagUnit], rfl, rfl⟩,
        ite_eq_left rfl]
    · rw [ite_eq_right (fun h => hyz (index_ext (by rw [h.2.2.2.1]; simp [diagUnit])
        (by rw [h.2.2.2.2.1]; rfl) h.2.2.2.2.2.symm)), ite_eq_right hyz]
  · rw [unitVec, relTensor]
    by_cases hx' : x.1.isRight = false ∧ (x.2.1 : ℕ) = x.2.2
    · obtain ⟨i, p, rfl⟩ := eq_diagUnit hx'
      rw [ite_eq_left hx', one_mul, ite_eq_right]
      rintro ⟨h1, h2, -, -, -, -⟩
      apply hx
      obtain rfl : i = rowBlock y.1 := h1
      exact index_ext rfl h2 h2
    · rw [ite_eq_right hx', zero_mul]

/-- The sum of the diagonal units of the simple factors is a right identity. -/
theorem unit_isRightUnit {F : Type*} [Field F] :
    IsRightUnit (relTensor (IsProduct (t := t) (b := b) (M := M)) fun _ _ => (1 : F))
      (unitVec F) := by
  intro x z
  rw [sum_eq_single (diagUnit (colBlock x.1) x.2.2) (fun y _ hy => ?_)
    (fun h => absurd (mem_univ _) h)]
  · have hu : unitVec F (diagUnit (M := M) (colBlock x.1) x.2.2) = 1 := by
      simp [unitVec, diagUnit]
    rw [hu, one_mul, relTensor]
    have hxe : (if x.1.isRight then x.1 else (diagUnit (M := M) (colBlock x.1) x.2.2).1) = x.1 := by
      cases hx : x.1.isRight
      · simp only [Bool.false_eq_true, ↓reduceIte, diagUnit]
        obtain ⟨β, p, q⟩ := x
        rcases β with i | _
        · rfl
        · simp at hx
      · simp
    by_cases hxz : x = z
    · subst hxz
      rw [ite_eq_left ⟨rfl, rfl, by simp [diagUnit], hxe.symm, rfl, rfl⟩, ite_eq_left rfl]
    · rw [ite_eq_right (fun h => hxz (index_ext (by rw [h.2.2.2.1, hxe]) h.2.2.2.2.1.symm
        (by rw [h.2.2.2.2.2]; rfl))), ite_eq_right hxz]
  · rw [unitVec, relTensor]
    by_cases hy' : y.1.isRight = false ∧ (y.2.1 : ℕ) = y.2.2
    · obtain ⟨i, p, rfl⟩ := eq_diagUnit hy'
      rw [ite_eq_left hy', one_mul, ite_eq_right]
      rintro ⟨h1, h2, -, -, -, -⟩
      apply hy
      obtain rfl : i = colBlock x.1 := h1.symm
      exact index_ext rfl h2.symm h2.symm
    · rw [ite_eq_right hy', zero_mul]

/-- The split algebra with radical square zero `R(b, M)` is unital, for all sizes and
multiplicities and over every field: the sum of the diagonal matrix units of the simple factors is
the identity. -/
theorem isUnital (t : ℕ) (b : Fin t → ℕ) (M : Fin t → Fin t → ℕ) (F : Type*) [Field F] :
    Properties.IsUnital (RadicalSquareZeroAlgebrasMatrixFactors t b M F) :=
  ⟨⟨_, fun x => ⟨StructAlg.mul_of_isLeftUnit (numbered_isLeftUnit _ unit_isLeftUnit) x,
    StructAlg.mul_of_isRightUnit (numbered_isRightUnit _ unit_isRightUnit) x⟩⟩⟩

end Catalogue.RadicalSquareZeroAlgebrasMatrixFactors
