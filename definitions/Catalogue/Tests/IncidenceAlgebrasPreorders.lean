import Catalogue.IncidenceAlgebrasPreorders

/-! Checks of the incidence algebra definitions against the records O000285, M000535, M000869,
M000870, M000871, and M001004. The related pairs, their order, and the products of matrix units
`E_ij E_kl = δ_jk E_il` were computed outside Lean from the records' text, for the preorder on
`{1, 2, 3}` in which `1` and `2` are equivalent and lie below `3` (written on `Fin 3`), for the
chain `1 < 2`, and for the Boolean lattices of subsets of `{1, 2}` and `{1, 2, 3}`. -/

namespace Catalogue.Tests.IncidenceAlgebrasPreorders

open Catalogue OpenTanuki MvPolynomial Module IncidenceAlgebrasPreorders

/-- The preorder on `{1, 2, 3}` with `1 ⪯ 2`, `2 ⪯ 1`, and both below `3`: `i ⪯ j` unless `i` is
`3` and `j` is not. -/
def Q (i j : Fin 3) : Prop := (j : ℕ) = 2 ∨ (i : ℕ) ≠ 2

instance : DecidableRel Q := fun i j => inferInstanceAs (Decidable ((j : ℕ) = 2 ∨ (i : ℕ) ≠ 2))

theorem Q_refl : ∀ i, Q i i := by decide

theorem Q_trans : ∀ i j k, Q i j → Q j k → Q i k := by decide

/-! The related pairs of `Q` in lexicographic order, and the dimension `7`. -/

example : pairs 3 Q = [(0, 0), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 2)] := by decide

/-- The basis element with index `5` is `E_{2,3}`, the matrix unit at `(1, 2)` on `Fin 3`. -/
example (F : Type*) [Field F] :
    ((IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨5, by decide⟩ :
      IncidenceAlgebrasPreorders 3 Q Q_refl Q_trans F) : Matrix (Fin 3) (Fin 3) F) =
      Matrix.single 1 2 1 := by
  rw [basis_apply]
  rfl

/-! Products of matrix units in `I(Q, F)`: `E_12 E_21 = E_11`, `E_21 E_13 = E_23`,
`E_13 E_33 = E_13`, `E_23 E_12 = 0`, `E_11 E_22 = 0`, `E_33 E_33 = E_33`, `E_22 E_23 = E_23`. -/

example (F : Type*) [Field F] :
    IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨1, by decide⟩ *
        IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨3, by decide⟩ =
      IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨0, by decide⟩ :=
  basis_mul_basis (by decide) (by decide)

example (F : Type*) [Field F] :
    IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨3, by decide⟩ *
        IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨2, by decide⟩ =
      IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨5, by decide⟩ :=
  basis_mul_basis (by decide) (by decide)

example (F : Type*) [Field F] :
    IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨2, by decide⟩ *
        IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨6, by decide⟩ =
      IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨2, by decide⟩ :=
  basis_mul_basis (by decide) (by decide)

example (F : Type*) [Field F] :
    IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨5, by decide⟩ *
        IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨1, by decide⟩ = 0 :=
  basis_mul_basis_eq_zero (by decide)

example (F : Type*) [Field F] :
    IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨0, by decide⟩ *
        IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨4, by decide⟩ = 0 :=
  basis_mul_basis_eq_zero (by decide)

example (F : Type*) [Field F] :
    IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨6, by decide⟩ *
        IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨6, by decide⟩ =
      IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨6, by decide⟩ :=
  basis_mul_basis (by decide) (by decide)

example (F : Type*) [Field F] :
    IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨4, by decide⟩ *
        IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨5, by decide⟩ =
      IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨5, by decide⟩ :=
  basis_mul_basis (by decide) (by decide)

/-- The multiplication map is the product: `E_21 E_13 = E_23`. -/
example (F : Type*) [Field F] :
    preorderIncidenceMultiplication 3 Q Q_refl Q_trans F
        (IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨3, by decide⟩)
        (IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨2, by decide⟩) =
      IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨5, by decide⟩ :=
  basis_mul_basis (by decide) (by decide)

/-- The identity of `I(Q, F)` is the identity matrix. -/
example (F : Type*) [Field F] :
    ((1 : IncidenceAlgebrasPreorders 3 Q Q_refl Q_trans F) : Matrix (Fin 3) (Fin 3) F) = 1 := rfl

/-- The commutator `[E_12, E_21] = E_11 - E_22`. -/
example (F : Type*) [Field F] :
    preorderIncidenceCommutator 3 Q Q_refl Q_trans F
        (IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨1, by decide⟩)
        (IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨3, by decide⟩) =
      IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨0, by decide⟩ -
        IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨4, by decide⟩ := by
  have h₁ : IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨1, by decide⟩ *
      IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨3, by decide⟩ =
      IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨0, by decide⟩ :=
    basis_mul_basis (by decide) (by decide)
  have h₂ : IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨3, by decide⟩ *
      IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨1, by decide⟩ =
      IncidenceAlgebrasPreorders.basis 3 Q Q_refl Q_trans F ⟨4, by decide⟩ :=
    basis_mul_basis (by decide) (by decide)
  rw [preorderIncidenceCommutator, LinearMap.mk₂_apply, h₁, h₂]

/-! The chain `1 < 2` gives the upper triangular matrices with basis `E_11, E_12, E_22`. -/

theorem le_refl' : ∀ i : Fin 2, i ≤ i := fun i => le_refl i

theorem le_trans' : ∀ i j k : Fin 2, i ≤ j → j ≤ k → i ≤ k := fun _ _ _ => le_trans

example : pairs 2 (· ≤ ·) = [(0, 0), (0, 1), (1, 1)] := by decide

/-- Squaring: `(a E_11 + b E_12 + c E_22)^2 = a^2 E_11 + (ab + bc) E_12 + c^2 E_22`. -/
example (F : Type*) [Field F] :
    preorderIncidenceSquaring 2 (· ≤ ·) le_refl' le_trans' F ⟨1, by decide⟩ =
      X ⟨0, by decide⟩ * X ⟨1, by decide⟩ + X ⟨1, by decide⟩ * X ⟨2, by decide⟩ := by
  have hsum : ∀ f : Fin (pairs 2 (· ≤ ·)).length → MvPolynomial (Fin (pairs 2 (· ≤ ·)).length) F,
      ∑ i, f i = f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ := fun f => by
    rw [sum_fin_of_eq (show (pairs 2 (· ≤ ·)).length = 3 by decide), Fin.sum_univ_three]
    rfl
  have b := IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F
  have h00 : IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨0, by decide⟩ *
      IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨0, by decide⟩ =
      IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨0, by decide⟩ :=
    basis_mul_basis (by decide) (by decide)
  have h01 : IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨0, by decide⟩ *
      IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨1, by decide⟩ =
      IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨1, by decide⟩ :=
    basis_mul_basis (by decide) (by decide)
  have h02 : IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨0, by decide⟩ *
      IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨2, by decide⟩ = 0 :=
    basis_mul_basis_eq_zero (by decide)
  have h10 : IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨1, by decide⟩ *
      IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨0, by decide⟩ = 0 :=
    basis_mul_basis_eq_zero (by decide)
  have h11 : IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨1, by decide⟩ *
      IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨1, by decide⟩ = 0 :=
    basis_mul_basis_eq_zero (by decide)
  have h12 : IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨1, by decide⟩ *
      IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨2, by decide⟩ =
      IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨1, by decide⟩ :=
    basis_mul_basis (by decide) (by decide)
  have h20 : IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨2, by decide⟩ *
      IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨0, by decide⟩ = 0 :=
    basis_mul_basis_eq_zero (by decide)
  have h21 : IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨2, by decide⟩ *
      IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨1, by decide⟩ = 0 :=
    basis_mul_basis_eq_zero (by decide)
  have h22 : IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨2, by decide⟩ *
      IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨2, by decide⟩ =
      IncidenceAlgebrasPreorders.basis 2 (· ≤ ·) le_refl' le_trans' F ⟨2, by decide⟩ :=
    basis_mul_basis (by decide) (by decide)
  simp only [preorderIncidenceSquaring, diagonalPolynomial, bilinearTensor, LinearMap.mul_apply',
    hsum, h00, h01, h02, h10, h11, h12, h20, h21, h22, map_zero, Basis.repr_self,
    Finsupp.single_apply, Finsupp.coe_zero, Pi.zero_apply]
  simp (config := { decide := true })

/-- The inverse of `x = x_0 E_11 + x_1 E_12 + x_2 E_22`, with determinant `x_0 x_2`, is
`(x_2 E_11 - x_1 E_12 + x_0 E_22) / (x_0 x_2)`. -/
example (F : Type*) [Field F] :
    let x₀ := StraightLine.Division.vars (pairs 2 (· ≤ ·)).length F ⟨0, by decide⟩
    let x₁ := StraightLine.Division.vars (pairs 2 (· ≤ ·)).length F ⟨1, by decide⟩
    let x₂ := StraightLine.Division.vars (pairs 2 (· ≤ ·)).length F ⟨2, by decide⟩
    preorderIncidenceInverse 2 (· ≤ ·) le_refl' le_trans' F ⟨0, by decide⟩ = (x₀ * x₂)⁻¹ * x₂ ∧
      preorderIncidenceInverse 2 (· ≤ ·) le_refl' le_trans' F ⟨1, by decide⟩ = (x₀ * x₂)⁻¹ * -x₁ ∧
      preorderIncidenceInverse 2 (· ≤ ·) le_refl' le_trans' F ⟨2, by decide⟩ = (x₀ * x₂)⁻¹ * x₀ := by
  intro x₀ x₁ x₂
  simp only [preorderIncidenceInverse, Matrix.smul_apply, Matrix.adjugate_fin_two,
    Matrix.det_fin_two, Matrix.of_apply, smul_eq_mul]
  have hg : (pairs 2 (· ≤ ·))[1]'(by decide) = (0, 1) := by decide
  refine ⟨?_, ?_, ?_⟩ <;> simp (config := { decide := true }) [x₀, x₁, x₂, pairIndex, hg] <;> rfl

/-! The inverse on the chain `1 < 2 < 3`, whose coordinate at `E_13` is
`(x_12 x_23 - x_13 x_22) / (x_11 x_22 x_33)`, and on the preorder `Q`, which is not a partial
order: its coordinate at `E_23` is `(x_13 x_21 - x_11 x_23) / (x_11 x_22 x_33 - x_12 x_21 x_33)`. The
expected values were computed outside Lean with sympy. -/

theorem le_refl₃ : ∀ i : Fin 3, i ≤ i := fun i => le_refl i

theorem le_trans₃ : ∀ i j k : Fin 3, i ≤ j → j ≤ k → i ≤ k := fun _ _ _ => le_trans

example (F : Type*) [Field F] :
    let v (i j : Fin 3) (h : i ≤ j) :=
      StraightLine.Division.vars (pairs 3 (· ≤ ·)).length F (pairIndex (P := (· ≤ ·)) h)
    preorderIncidenceInverse 3 (· ≤ ·) le_refl₃ le_trans₃ F ⟨2, by decide⟩ =
      (v 0 0 (by decide) * v 1 1 (by decide) * v 2 2 (by decide))⁻¹ *
        (v 0 1 (by decide) * v 1 2 (by decide) - v 0 2 (by decide) * v 1 1 (by decide)) := by
  intro v
  have hg : (pairs 3 (· ≤ ·))[2]'(by decide) = (0, 2) := by decide
  simp (config := { decide := true }) only [preorderIncidenceInverse, Matrix.smul_apply,
    Matrix.adjugate_fin_three, Matrix.det_fin_three, Matrix.of_apply, smul_eq_mul, hg,
    List.get_eq_getElem, ↓reduceDIte, v]
  simp

example (F : Type*) [Field F] :
    let v (i j : Fin 3) (h : Q i j) :=
      StraightLine.Division.vars (pairs 3 Q).length F (pairIndex (P := Q) h)
    preorderIncidenceInverse 3 Q Q_refl Q_trans F ⟨5, by decide⟩ =
      (v 0 0 (by decide) * v 1 1 (by decide) * v 2 2 (by decide) -
          v 0 1 (by decide) * v 1 0 (by decide) * v 2 2 (by decide))⁻¹ *
        (v 0 2 (by decide) * v 1 0 (by decide) - v 0 0 (by decide) * v 1 2 (by decide)) := by
  intro v
  have hg : (pairs 3 Q)[5]'(by decide) = (1, 2) := by decide
  simp (config := { decide := true }) only [preorderIncidenceInverse, Matrix.smul_apply,
    Matrix.adjugate_fin_three, Matrix.det_fin_three, Matrix.of_apply, smul_eq_mul, hg,
    List.get_eq_getElem, ↓reduceDIte, v, mul_zero, sub_zero, add_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Matrix.cons_val_zero]
  ring

/-! The Boolean lattices: `3^n` related pairs, and products `e_{S,T} e_{T,V} = e_{S,V}`. -/

example : (pairs (2 ^ 1) (subsetRel 1)).length = 3 := by decide

example : (pairs (2 ^ 2) (subsetRel 2)).length = 9 := by decide

example : (pairs (2 ^ 3) (subsetRel 3)).length = 27 := by decide

example : pairs (2 ^ 2) (subsetRel 2) =
    [(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 3), (2, 2), (2, 3), (3, 3)] := by decide

/-- `e_{∅,{1}} e_{{1},{1,2}} = e_{∅,{1,2}}`. -/
example (F : Type*) [Field F] :
    booleanLatticeIncidenceMultiplication 2 F
        (IncidenceAlgebrasPreorders.basis _ _ _ _ F ⟨1, by decide⟩)
        (IncidenceAlgebrasPreorders.basis _ _ _ _ F ⟨5, by decide⟩) =
      IncidenceAlgebrasPreorders.basis _ _ _ _ F ⟨3, by decide⟩ :=
  basis_mul_basis (by decide) (by decide)

/-- `e_{{1},{1,2}} e_{{1,2},{1,2}} = e_{{1},{1,2}}`. -/
example (F : Type*) [Field F] :
    booleanLatticeIncidenceMultiplication 2 F
        (IncidenceAlgebrasPreorders.basis _ _ _ _ F ⟨5, by decide⟩)
        (IncidenceAlgebrasPreorders.basis _ _ _ _ F ⟨8, by decide⟩) =
      IncidenceAlgebrasPreorders.basis _ _ _ _ F ⟨5, by decide⟩ :=
  basis_mul_basis (by decide) (by decide)

/-- `e_{∅,{2}} e_{{1},{1,2}} = 0`. -/
example (F : Type*) [Field F] :
    booleanLatticeIncidenceMultiplication 2 F
        (IncidenceAlgebrasPreorders.basis _ _ _ _ F ⟨2, by decide⟩)
        (IncidenceAlgebrasPreorders.basis _ _ _ _ F ⟨5, by decide⟩) = 0 :=
  basis_mul_basis_eq_zero (by decide)

end Catalogue.Tests.IncidenceAlgebrasPreorders
