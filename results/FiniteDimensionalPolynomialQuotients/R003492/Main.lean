import Catalogue.FiniteDimensionalPolynomialQuotients
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Data.Complex.Basic
import Catalogue.RankHelpers.LiteralInstances
import OpenTanuki.Algebra.LocalRank
import OpenTanuki.Algebra.QuadraticAlderStrassen
import OpenTanuki.Catalogue.IntegerCertificate
import OpenTanuki.Algebra.SquareZeroRank

/-! Multiplication in a finite-dimensional quotient of a polynomial ring, through a model algebra with integer structure constants. -/

namespace FiniteDimensionalPolynomialQuotients.R003492
set_option linter.unusedSimpArgs false

open OpenTanuki Catalogue MvPolynomial Module

/-- The ideal `I`. -/
noncomputable abbrev I : Ideal (MvPolynomial (Fin 4) ℂ) :=
  Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} ^ 2 + Ideal.span {MvPolynomial.X 2, MvPolynomial.X 3} ^ 2

/-- The quotient `ℂ[x]/I`. -/
abbrev Q : Type := FiniteDimensionalPolynomialQuotients 4 ℂ I

/-- The monomials that form a basis of `ℂ[x]/I`. -/
noncomputable def m : Fin 9 → MvPolynomial (Fin 4) ℂ :=
  ![1, X 3, X 2, X 1, X 0, X 1 * X 3, X 1 * X 2, X 0 * X 3, X 0 * X 2]

/-- The structure constants of `ℂ[x]/I` in the basis `m`. -/
def T0 : Fin 9 → Fin 9 → Fin 9 → ℤ :=
  ![![![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1]],
    ![![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]],
    ![![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]]]

/-- The structure tensor over `ℂ`. -/
abbrev cT : Tensor 9 9 9 ℂ := fun i j k => (T0 i j k : ℂ)

/-- The algebra with structure tensor `cT`. -/
abbrev B : Type := StructAlg ℂ cT

theorem T0_unit : ∀ j k : Fin 9, T0 0 j k = if j = k then 1 else 0 := by decide

theorem T0_unit' : ∀ i k : Fin 9, T0 i 0 k = if i = k then 1 else 0 := by decide

theorem T0_comm : ∀ i j k : Fin 9, T0 i j k = T0 j i k := by decide

theorem T0_assoc : ∀ i j k l : Fin 9, ∑ m, T0 i j m * T0 m k l = ∑ m, T0 j k m * T0 i m l := by
  decide +kernel

theorem cT_unit : ∀ j k : Fin 9, cT 0 j k = if j = k then 1 else 0 := fun j k => by
  simp only [cT, T0_unit j k]; split_ifs <;> simp

theorem cT_unit' : ∀ i k : Fin 9, cT i 0 k = if i = k then 1 else 0 := fun i k => by
  simp only [cT, T0_unit' i k]; split_ifs <;> simp

theorem cT_assoc : ∀ i j k l : Fin 9, ∑ m, cT i j m * cT m k l = ∑ m, cT j k m * cT i m l :=
  fun i j k l => by
    have h := congrArg (Int.cast : ℤ → ℂ) (T0_assoc i j k l)
    push_cast at h
    exact h

/-- `B` is a commutative ring with identity `e_0`. -/
noncomputable abbrev BRing : CommRing B :=
  { StructAlg.ring ((StructAlg.basis : Basis (Fin 9) ℂ B) 0) (StructAlg.basis_mul_of_tensor cT_unit)
      (StructAlg.mul_basis_of_tensor cT_unit') (StructAlg.mul_assoc_of_tensor cT_assoc) with
    mul_comm := fun x y => StructAlg.ext fun k => by
      show ∑ i, ∑ j, cT i j k * x i * y j = ∑ i, ∑ j, cT i j k * y i * x j
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      simp only [cT]
      rw [T0_comm]
      ring }

/-- An integer coordinate vector as an element of `B`. -/
def castV (v : Fin 9 → ℤ) : B := fun k => (v k : ℂ)

/-- The product of integer coordinate vectors. -/
def mulZ (v w : Fin 9 → ℤ) : Fin 9 → ℤ := fun k => ∑ i, ∑ j, T0 i j k * v i * w j

/-- The coordinate vector of `e_j`. -/
def unitZ (j : Fin 9) : Fin 9 → ℤ := fun k => if j = k then 1 else 0

/-- Powers of integer coordinate vectors. -/
def powZ (v : Fin 9 → ℤ) : ℕ → Fin 9 → ℤ
  | 0 => unitZ 0
  | n + 1 => mulZ (powZ v n) v

theorem castV_mul (v w : Fin 9 → ℤ) : castV v * castV w = castV (mulZ v w) :=
  StructAlg.ext fun k => by
    show ∑ i, ∑ j, cT i j k * castV v i * castV w j = castV (mulZ v w) k
    simp only [castV, mulZ, cT]
    push_cast
    rfl

theorem castV_add (v w : Fin 9 → ℤ) : castV v + castV w = castV (v + w) :=
  StructAlg.ext fun k => by simp [castV]

theorem castV_sub (v w : Fin 9 → ℤ) : castV v - castV w = castV (v - w) :=
  StructAlg.ext fun k => by simp [castV]

theorem castV_neg (v : Fin 9 → ℤ) : -castV v = castV (-v) :=
  StructAlg.ext fun k => by simp [castV]

theorem basis_eq (j : Fin 9) : (StructAlg.basis : Basis (Fin 9) ℂ B) j = castV (unitZ j) :=
  StructAlg.ext fun k => by
    rw [StructAlg.basis_apply]
    simp only [castV, unitZ]
    split_ifs <;> simp

theorem castV_eq_zero {v : Fin 9 → ℤ} (h : v = 0) : castV v = 0 :=
  StructAlg.ext fun k => by simp [castV, h]

theorem castV_congr {v w : Fin 9 → ℤ} (h : v = w) : castV v = castV w := h ▸ rfl

/-- The coordinates of the variables in the basis `m`. -/
def gen : Fin 4 → Fin 9 → ℤ := ![![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0]]

/-- The span of the classes of the basis monomials. -/
noncomputable abbrev S : Submodule ℂ Q := Submodule.span ℂ (Set.range fun j => Ideal.Quotient.mk I (m j))

/-- The generators of `I`. -/
noncomputable def gs : Fin 6 → MvPolynomial (Fin 4) ℂ := ![MvPolynomial.X 0 ^ 2, MvPolynomial.X 0 * MvPolynomial.X 1, MvPolynomial.X 1 ^ 2, MvPolynomial.X 2 ^ 2, MvPolynomial.X 2 * MvPolynomial.X 3, MvPolynomial.X 3 ^ 2]

theorem gs_mem : ∀ l, gs l ∈ I := by
  have hI : I = Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} ^ 2 ⊔
      Ideal.span {MvPolynomial.X 2, MvPolynomial.X 3} ^ 2 := Submodule.add_eq_sup _ _
  intro l
  rw [hI]
  fin_cases l
  · exact Ideal.mem_sup_left (show MvPolynomial.X 0 ^ 2 ∈ _ from
      Ideal.pow_mem_pow (Ideal.subset_span (by simp)) 2)
  · exact Ideal.mem_sup_left (show MvPolynomial.X 0 * MvPolynomial.X 1 ∈ _ by
      rw [sq]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
  · exact Ideal.mem_sup_left (show MvPolynomial.X 1 ^ 2 ∈ _ from
      Ideal.pow_mem_pow (Ideal.subset_span (by simp)) 2)
  · exact Ideal.mem_sup_right (show MvPolynomial.X 2 ^ 2 ∈ _ from
      Ideal.pow_mem_pow (Ideal.subset_span (by simp)) 2)
  · exact Ideal.mem_sup_right (show MvPolynomial.X 2 * MvPolynomial.X 3 ∈ _ by
      rw [sq]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) (Ideal.subset_span (by simp)))
  · exact Ideal.mem_sup_right (show MvPolynomial.X 3 ^ 2 ∈ _ from
      Ideal.pow_mem_pow (Ideal.subset_span (by simp)) 2)

theorem memComb {P : MvPolynomial (Fin 4) ℂ} (qs : Fin 6 → MvPolynomial (Fin 4) ℂ)
    (h : P = ∑ l, qs l * gs l) : P ∈ I :=
  h ▸ Ideal.sum_mem _ fun l _ => Ideal.mul_mem_left _ _ (gs_mem l)

/-- A combination of the basis monomials with integer coefficients. -/
noncomputable def lc (c : Fin 9 → ℤ) : MvPolynomial (Fin 4) ℂ := ∑ k, (c k : MvPolynomial (Fin 4) ℂ) * m k

theorem memLC {p : MvPolynomial (Fin 4) ℂ} (c : Fin 9 → ℤ) (h : p - lc c ∈ I) :
    Ideal.Quotient.mk I p ∈ S := by
  have e : Ideal.Quotient.mk I p = Ideal.Quotient.mk I (lc c) := Ideal.Quotient.eq.mpr h
  rw [e, lc, map_sum]
  refine Submodule.sum_mem _ fun k _ => ?_
  rw [map_mul, map_intCast, ← zsmul_eq_mul]
  exact zsmul_mem (Submodule.subset_span (Set.mem_range_self k)) _

theorem span_0_0 : Ideal.Quotient.mk I (X 0 * m 0) ∈ S :=
  memLC ![0, 0, 0, 0, 1, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_1 : Ideal.Quotient.mk I (X 0 * m 1) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 1, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_2 : Ideal.Quotient.mk I (X 0 * m 2) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 1] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_3 : Ideal.Quotient.mk I (X 0 * m 3) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 1, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_4 : Ideal.Quotient.mk I (X 0 * m 4) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![1, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_5 : Ideal.Quotient.mk I (X 0 * m 5) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, X 3, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_6 : Ideal.Quotient.mk I (X 0 * m 6) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, X 2, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_7 : Ideal.Quotient.mk I (X 0 * m 7) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![X 3, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_0_8 : Ideal.Quotient.mk I (X 0 * m 8) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![X 2, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_0 : Ideal.Quotient.mk I (X 1 * m 0) ∈ S :=
  memLC ![0, 0, 0, 1, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_1 : Ideal.Quotient.mk I (X 1 * m 1) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 1, 0, 0, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_2 : Ideal.Quotient.mk I (X 1 * m 2) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 1, 0, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_3 : Ideal.Quotient.mk I (X 1 * m 3) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 1, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_4 : Ideal.Quotient.mk I (X 1 * m 4) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 1, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_5 : Ideal.Quotient.mk I (X 1 * m 5) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, X 3, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_6 : Ideal.Quotient.mk I (X 1 * m 6) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, X 2, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_7 : Ideal.Quotient.mk I (X 1 * m 7) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, X 3, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_1_8 : Ideal.Quotient.mk I (X 1 * m 8) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, X 2, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_0 : Ideal.Quotient.mk I (X 2 * m 0) ∈ S :=
  memLC ![0, 0, 1, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_1 : Ideal.Quotient.mk I (X 2 * m 1) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, 1, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_2 : Ideal.Quotient.mk I (X 2 * m 2) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 1, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_3 : Ideal.Quotient.mk I (X 2 * m 3) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 1, 0, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_4 : Ideal.Quotient.mk I (X 2 * m 4) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 1] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_5 : Ideal.Quotient.mk I (X 2 * m 5) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, X 1, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_6 : Ideal.Quotient.mk I (X 2 * m 6) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, X 1, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_7 : Ideal.Quotient.mk I (X 2 * m 7) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, X 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_2_8 : Ideal.Quotient.mk I (X 2 * m 8) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, X 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_3_0 : Ideal.Quotient.mk I (X 3 * m 0) ∈ S :=
  memLC ![0, 1, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_3_1 : Ideal.Quotient.mk I (X 3 * m 1) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, 0, 1] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_3_2 : Ideal.Quotient.mk I (X 3 * m 2) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, 1, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_3_3 : Ideal.Quotient.mk I (X 3 * m 3) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 1, 0, 0, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_3_4 : Ideal.Quotient.mk I (X 3 * m 4) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 1, 0] (memComb ![0, 0, 0, 0, 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_3_5 : Ideal.Quotient.mk I (X 3 * m 5) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, 0, X 1] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_3_6 : Ideal.Quotient.mk I (X 3 * m 6) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, X 1, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_3_7 : Ideal.Quotient.mk I (X 3 * m 7) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, 0, X 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_3_8 : Ideal.Quotient.mk I (X 3 * m 8) ∈ S :=
  memLC ![0, 0, 0, 0, 0, 0, 0, 0, 0] (memComb ![0, 0, 0, 0, X 0, 0] (by
    simp only [lc, m, gs, Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, zero_mul, one_mul, neg_mul, add_zero]
    ring))

theorem span_X : ∀ (v : Fin 4) (j : Fin 9), Ideal.Quotient.mk I (X v * m j) ∈ S := by
  intro v j
  fin_cases v <;> fin_cases j
  exacts [span_0_0, span_0_1, span_0_2, span_0_3, span_0_4, span_0_5, span_0_6, span_0_7, span_0_8, span_1_0, span_1_1, span_1_2, span_1_3, span_1_4, span_1_5, span_1_6, span_1_7, span_1_8, span_2_0, span_2_1, span_2_2, span_2_3, span_2_4, span_2_5, span_2_6, span_2_7, span_2_8, span_3_0, span_3_1, span_3_2, span_3_3, span_3_4, span_3_5, span_3_6, span_3_7, span_3_8]

theorem span_all (p : MvPolynomial (Fin 4) ℂ) : Ideal.Quotient.mk I p ∈ S := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have h1 : (C a : MvPolynomial (Fin 4) ℂ) = a • m 0 := by
      rw [smul_eq_C_mul]; simp [m]
    rw [h1, show Ideal.Quotient.mk I (a • m 0) = a • Ideal.Quotient.mk I (m 0) from
      map_smul (Ideal.Quotient.mkₐ ℂ I) a (m 0)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self 0))
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p v hp =>
    rw [map_mul]
    refine Submodule.span_induction (p := fun s _ => s * Ideal.Quotient.mk I (X v) ∈ S) ?_ ?_ ?_ ?_ hp
    · rintro _ ⟨j, rfl⟩
      rw [← map_mul, mul_comm]
      exact span_X v j
    · simp
    · intro x y _ _ hx hy
      rw [add_mul]
      exact add_mem hx hy
    · intro a x _ hx
      rw [smul_mul_assoc]
      exact Submodule.smul_mem _ _ hx

theorem span_top : S = ⊤ := eq_top_iff.mpr fun q _ => by
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
  exact span_all p

theorem nil_B : ∀ j : Fin 9, j ≠ 0 → powZ (unitZ j) 9 = 0 := by decide +kernel

/-- `ℂ[x]/I` is isomorphic to `B` through a multiplicative linear equivalence, and it is a local
ring. -/
theorem transfer : (∃ e : Q ≃ₗ[ℂ] B, ∀ x y, e (x * y) = e x * e y) ∧ IsLocalRing Q := by
  let _ : CommRing B := BRing
  let _ : Algebra ℂ B := Algebra.ofModule smul_mul_assoc mul_smul_comm
  have castV_one : (1 : B) = castV (unitZ 0) := basis_eq 0
  have cm : ∀ v w : Fin 9 → ℤ, castV v * castV w = castV (mulZ v w) := castV_mul
  have ca : ∀ v w : Fin 9 → ℤ, castV v + castV w = castV (v + w) := castV_add
  have cs : ∀ v w : Fin 9 → ℤ, castV v - castV w = castV (v - w) := castV_sub
  have cn : ∀ v : Fin 9 → ℤ, -castV v = castV (-v) := castV_neg
  have castV_pow : ∀ (v : Fin 9 → ℤ) (n : ℕ), castV v ^ n = castV (powZ v n) := by
    intro v n
    induction n with
    | zero => rw [pow_zero]; exact castV_one
    | succ n ih => rw [pow_succ, ih, cm]; rfl
  let φ : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] B := aeval fun i => castV (gen i)
  have hJ : ∀ S : Set (MvPolynomial (Fin 4) ℂ), (∀ p ∈ S, ∀ q ∈ S, φ (p * q) = 0) →
      Ideal.span S ^ 2 ≤ RingHom.ker φ := by
    intro S hS
    rw [sq, Ideal.span_mul_span]
    refine Ideal.span_le.mpr ?_
    rintro _ ⟨p, hp, q, hq, rfl⟩
    exact (RingHom.mem_ker).mpr (hS p hp q hq)
  have h1 := hJ {MvPolynomial.X 0, MvPolynomial.X 1} (by
    intro p hp q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    all_goals
      simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
      exact castV_eq_zero (by decide +kernel))
  have h2 := hJ {MvPolynomial.X 2, MvPolynomial.X 3} (by
    intro p hp q hq
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hp hq
    rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
    all_goals
      simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
      exact castV_eq_zero (by decide +kernel))
  have φ_I : ∀ a ∈ I, φ a = 0 := by
    intro a ha
    have hI : I = Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} ^ 2 ⊔
        Ideal.span {MvPolynomial.X 2, MvPolynomial.X 3} ^ 2 := Submodule.add_eq_sup _ _
    rw [hI] at ha
    exact (RingHom.mem_ker).mp ((sup_le h1 h2) ha)
  have φ_m_0 : φ (1) = castV (unitZ 0) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
  have φ_m_1 : φ (X 3) = castV (unitZ 1) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m_2 : φ (X 2) = castV (unitZ 2) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m_3 : φ (X 1) = castV (unitZ 3) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m_4 : φ (X 0) = castV (unitZ 4) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m_5 : φ (X 1 * X 3) = castV (unitZ 5) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m_6 : φ (X 1 * X 2) = castV (unitZ 6) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m_7 : φ (X 0 * X 3) = castV (unitZ 7) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m_8 : φ (X 0 * X 2) = castV (unitZ 8) := by
    simp only [φ, map_add, map_sub, map_neg, map_mul, map_pow, map_one, aeval_X, cm, ca, cs, cn, castV_pow, castV_one]
    exact castV_congr (by decide +kernel)
  have φ_m : ∀ j, φ (m j) = (StructAlg.basis : Basis (Fin 9) ℂ B) j := by
    intro j
    rw [basis_eq]
    fin_cases j
    exacts [φ_m_0, φ_m_1, φ_m_2, φ_m_3, φ_m_4, φ_m_5, φ_m_6, φ_m_7, φ_m_8]
  let ψ : Q →ₐ[ℂ] B := Ideal.Quotient.liftₐ I φ φ_I
  have ψ_mk : ∀ p, ψ (Ideal.Quotient.mk I p) = φ p := fun p => rfl
  let σ : B →ₗ[ℂ] Q :=
    (StructAlg.basis : Basis (Fin 9) ℂ B).constr ℂ fun j => Ideal.Quotient.mk I (m j)
  have ψσ : ∀ b, ψ (σ b) = b := by
    have h : ψ.toLinearMap ∘ₗ σ = LinearMap.id := (StructAlg.basis : Basis (Fin 9) ℂ B).ext fun j => by
      simp only [LinearMap.comp_apply, σ, Basis.constr_basis, AlgHom.toLinearMap_apply,
        LinearMap.id_apply]
      rw [ψ_mk, φ_m]
    exact fun b => LinearMap.congr_fun h b
  have σψ : ∀ q, σ (ψ q) = q := by
    have h : σ ∘ₗ ψ.toLinearMap = LinearMap.id := LinearMap.ext_on_range span_top fun j => by
      simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.id_apply]
      rw [ψ_mk, φ_m, Basis.constr_basis]
    exact fun q => LinearMap.congr_fun h q
  let eQ : Q ≃ₐ[ℂ] B :=
    AlgEquiv.ofBijective ψ ⟨Function.LeftInverse.injective σψ, Function.RightInverse.surjective ψσ⟩
  refine ⟨⟨eQ.toLinearEquiv, fun x y => map_mul eQ x y⟩, ?_⟩
  have _ : Nontrivial B := ⟨⟨1, 0, fun h => by
    have h0 := congrArg (fun x : B => x 0) h
    simp [castV_one, castV, unitZ] at h0⟩⟩
  have hB : IsLocalRing B := by
    refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun a => ?_
    let b := (StructAlg.basis : Basis (Fin 9) ℂ B)
    have hnil : ∀ i : Fin 8, IsNilpotent (b i.succ) := fun i =>
      ⟨9, by rw [basis_eq, castV_pow, nil_B _ (Fin.succ_ne_zero i)]; exact castV_eq_zero rfl⟩
    have ha : a = a 0 • (1 : B) + ∑ i : Fin 8, a i.succ • b i.succ := by
      conv_lhs => rw [← b.sum_repr a]
      rw [Fin.sum_univ_succ]
      rfl
    have hn : IsNilpotent (∑ i : Fin 8, a i.succ • b i.succ) :=
      isNilpotent_sum fun i _ => (hnil i).smul _
    by_cases h0 : a 0 = 0
    · right
      rw [ha, h0, zero_smul, zero_add]
      exact hn.isUnit_one_sub
    · left
      rw [ha]
      refine hn.isUnit_add_left_of_commute ?_ (Commute.all _ _)
      rw [Algebra.smul_def, mul_one]
      exact (isUnit_iff_ne_zero.mpr h0).map _
  have _ : Nontrivial Q := eQ.symm.injective.nontrivial
  exact IsLocalRing.of_surjective' (eQ.symm : B →+* Q) eQ.symm.surjective

theorem finrank_Q : finrank ℂ Q = 9 := by
  obtain ⟨⟨e, _⟩, _⟩ := transfer
  rw [e.finrank_eq, Module.finrank_eq_card_basis (StructAlg.basis : Basis (Fin 9) ℂ B),
    Fintype.card_fin]

theorem rank_Q : bilinearRank (polynomialQuotientMultiplication 4 ℂ I) = tensorRank cT := by
  obtain ⟨⟨e, he⟩, _⟩ := transfer
  have h1 : algebraRank ℂ B = algebraRank ℂ Q := algebraRank_congr e he
  have h2 : algebraRank ℂ B = tensorRank (structureTensor (StructAlg.basis : Basis (Fin 9) ℂ B)) :=
    algebraRank_eq _
  have h3 : structureTensor (StructAlg.basis : Basis (Fin 9) ℂ B) = cT := StructAlg.structureTensor_basis
  show algebraRank ℂ Q = _
  rw [← h1, h2, h3]

theorem borderRank_Q : bilinearBorderRank (polynomialQuotientMultiplication 4 ℂ I) = borderRank cT := by
  obtain ⟨⟨e, he⟩, _⟩ := transfer
  have h1 : bilinearBorderRank (LinearMap.mul ℂ B) = bilinearBorderRank (LinearMap.mul ℂ Q) :=
    bilinearBorderRank_congr (LinearMap.mul ℂ Q) (LinearMap.mul ℂ B) e e e (fun x y => (he x y).symm)
  have h2 := bilinearBorderRank_mul_eq (StructAlg.basis : Basis (Fin 9) ℂ B)
  have h3 : structureTensor (StructAlg.basis : Basis (Fin 9) ℂ B) = cT := StructAlg.structureTensor_basis
  show bilinearBorderRank (LinearMap.mul ℂ Q) = _
  rw [← h1, h2, h3]

theorem rank_ge : 17 ≤ bilinearRank (polynomialQuotientMultiplication 4 ℂ I) := by
  have _ := transfer.2
  have h := algebraRank_alderStrassen_local ℂ Q
  have e := finrank_Q
  exact le_of_eq_of_le (by omega) h

theorem quad_ge : 17 ≤
    StraightLine.quadraticComplexity (bilinearPolynomials (polynomialQuotientMultiplication 4 ℂ I)) := by
  have _ := transfer.2
  have h := quadraticComplexity_alderStrassen_local ℂ Q
  have e := finrank_Q
  exact le_of_eq_of_le (by omega) h

theorem border_ge : 9 ≤ bilinearBorderRank (polynomialQuotientMultiplication 4 ℂ I) := by
  rw [borderRank_Q]
  exact le_borderRank_of_int_first ℂ T0 id (fun z => (0, z)) (fun x y => if x = y then 1 else 0) 1
    (by decide +kernel) (by simp)

/-- Rational decompositions bound the rank of `cT`. -/
theorem tensorRank_le_of_rat {rk : ℕ} (a b c : Fin rk → Fin 9 → ℚ)
    (h : ∀ i j o, (T0 i j o : ℚ) = ∑ t, a t i * b t j * c t o) : tensorRank cT ≤ rk :=
  tensorRank_le
    { a := fun t i => (a t i : ℂ)
      b := fun t j => (b t j : ℂ)
      c := fun t o => (c t o : ℂ)
      coefficients := fun i j o => by
        have h' := congrArg (Rat.cast : ℚ → ℂ) (h i j o)
        push_cast at h'
        exact h' }

/-- The subspace of `B` where the coordinates in `S` vanish. -/
def cs (S : Finset (Fin 9)) : Submodule ℂ B where
  carrier := {z | ∀ k ∈ S, z k = 0}
  add_mem' := fun {a b} ha hb k hk => by rw [StructAlg.add_apply, ha k hk, hb k hk, add_zero]
  zero_mem' := fun k _ => rfl
  smul_mem' := fun c z hz k hk => by rw [StructAlg.smul_apply, hz k hk, mul_zero]

theorem mem_cs_empty (z : B) : z ∈ cs ∅ := fun k hk => absurd hk (Finset.notMem_empty k)

/-- Products land in a coordinate subspace when the structure constants vanish there. -/
theorem mul_mem_cs {S₁ S₂ S₃ : Finset (Fin 9)}
    (htab : ∀ i j k, i ∉ S₁ → j ∉ S₂ → k ∈ S₃ → T0 i j k = 0) {a z : B} (ha : a ∈ cs S₁)
    (hz : z ∈ cs S₂) : a * z ∈ cs S₃ := by
  intro k hk
  rw [StructAlg.mul_apply]
  refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
  by_cases hi : i ∈ S₁
  · rw [ha i hi, mul_zero, zero_mul]
  by_cases hj : j ∈ S₂
  · rw [hz j hj, mul_zero]
  · simp [cT, htab i j k hi hj hk]

theorem basis_mem_cs {S : Finset (Fin 9)} {j : Fin 9} (h : j ∉ S) :
    (StructAlg.basis : Basis (Fin 9) ℂ B) j ∈ cs S := fun k hk => by
  have hne : j ≠ k := fun e => h (e ▸ hk)
  simp [StructAlg.basis_apply, hne]

theorem finrank_cs_ge (S : Finset (Fin 9)) {r : ℕ} (L : Fin r → Fin 9)
    (hL : Function.Injective L) (hLS : ∀ t, L t ∉ S) : r ≤ finrank ℂ (cs S) := by
  have hli := (StructAlg.basis : Basis (Fin 9) ℂ B).linearIndependent.comp L hL
  have hspan : Submodule.span ℂ (Set.range ((StructAlg.basis : Basis (Fin 9) ℂ B) ∘ L)) ≤ cs S := by
    rw [Submodule.span_le]
    rintro _ ⟨t, rfl⟩
    exact basis_mem_cs (hLS t)
  have h := Submodule.finrank_mono hspan
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at h

section QuadBlock

open Finset

/-- A symmetric matrix `a bᵀ + b aᵀ` has rank at most two: if `D` times its entries at
`(1,1)`, `(1,3)`, `(1,2)` vanish and `D P(1,4) = D P(2,3) = e`, then `e = 0`. -/
theorem polar_rank_two_aux (D a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ e : ℂ)
    (h11 : D * (a₁ * b₁ + a₁ * b₁) = 0) (h13 : D * (a₁ * b₃ + a₃ * b₁) = 0)
    (h12 : D * (a₁ * b₂ + a₂ * b₁) = 0)
    (h14 : D * (a₁ * b₄ + a₄ * b₁) = e) (h23 : D * (a₂ * b₃ + a₃ * b₂) = e) : e = 0 := by
  have hY : (D * (a₁ * b₃ - a₃ * b₁)) ^ 2 = 0 := by
    linear_combination (D * (a₁ * b₃ + a₃ * b₁)) * h13 - (D * (a₃ * b₃ + a₃ * b₃)) * h11 
  have hY0 : D * (a₁ * b₃ - a₃ * b₁) = 0 := pow_eq_zero_iff two_ne_zero |>.mp hY
  have he : e ^ 2 = 0 := by
    linear_combination (D * (a₃ * b₄ + a₄ * b₃)) * h12 + (D * (a₂ * b₄ - a₄ * b₂)) * hY0 -
      (D * (a₂ * b₃ + a₃ * b₂)) * h14 - e * h23
  exact pow_eq_zero_iff two_ne_zero |>.mp he

/-- Two products of linear forms in both inputs cannot compute the pair of forms
`(u₁v₂ + u₂v₁, u₂v₂)`. -/
theorem quad_false_of_le_two {M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] [AddCommGroup P] [Module ℂ P] {f : M →ₗ[ℂ] N →ₗ[ℂ] P} {x y : M} {x' y' : N}
    {φ ψ : P →ₗ[ℂ] ℂ}
    (h1 : φ (f x x') = 0) (h2 : φ (f x y') = 1) (h3 : φ (f y x') = 1)
    (h5 : ψ (f x x') = 0) (h6 : ψ (f x y') = 0) (h7 : ψ (f y x') = 0) (h8 : ψ (f y y') = 1)
    (k : ℕ) (hk : k ≤ 2) (hq : QuadraticAlgorithmWithin f k) : False := by
  obtain ⟨u, v, c, hc⟩ := hq
  have hp := polar_of_quadraticAlgorithm hc
  have ev (χ : P →ₗ[ℂ] ℂ) (z z' : M × N) :
      χ (f z.1 z'.2 + f z'.1 z.2) = ∑ t, (u t z * v t z' + u t z' * v t z) * χ (c t) := by
    rw [hp, map_sum]
    exact Finset.sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul]
  have Φss := ev φ (x, 0) (x, 0)
  have Φss' := ev φ (x, 0) (0, x')
  have Φst := ev φ (x, 0) (y, 0)
  have Φst' := ev φ (x, 0) (0, y')
  have Φts' := ev φ (y, 0) (0, x')
  have Ψss := ev ψ (x, 0) (x, 0)
  have Ψss' := ev ψ (x, 0) (0, x')
  have Ψst := ev ψ (x, 0) (y, 0)
  have Ψst' := ev ψ (x, 0) (0, y')
  have Ψts' := ev ψ (y, 0) (0, x')
  have Ψtt' := ev ψ (y, 0) (0, y')
  dsimp only at Φss Φss' Φst Φst' Φts' Ψss Ψss' Ψst Ψst' Ψts' Ψtt'
  simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add] at Φss Φss' Φst Φst' Φts' Ψss Ψss' Ψst Ψst' Ψts' Ψtt'
  rw [h1] at Φss'
  rw [h2] at Φst'
  rw [h3] at Φts'
  rw [h5] at Ψss'
  rw [h6] at Ψst'
  rw [h7] at Ψts'
  rw [h8] at Ψtt'
  interval_cases k
  · simp at Ψtt'
  · simp only [Fin.sum_univ_one] at Φss Φss' Φst Φst' Φts'
    have h := polar_rank_two_aux (φ (c 0)) (u 0 (x, 0)) (u 0 (y, 0)) (u 0 (0, x')) (u 0 (0, y'))
      (v 0 (x, 0)) (v 0 (y, 0)) (v 0 (0, x')) (v 0 (0, y')) 1
      (by linear_combination -Φss) (by linear_combination -Φss') (by linear_combination -Φst)
      (by linear_combination -Φst') (by linear_combination -Φts')
    exact one_ne_zero h
  · simp only [Fin.sum_univ_two] at Φss Φss' Φst Φst' Φts' Ψss Ψss' Ψst Ψst' Ψts' Ψtt'
    have h₁ := polar_rank_two_aux (φ (c 0) * ψ (c 1) - φ (c 1) * ψ (c 0))
      (u 0 (x, 0)) (u 0 (y, 0)) (u 0 (0, x')) (u 0 (0, y'))
      (v 0 (x, 0)) (v 0 (y, 0)) (v 0 (0, x')) (v 0 (0, y')) (ψ (c 1))
      (by linear_combination (-ψ (c 1)) * Φss + φ (c 1) * Ψss)
      (by linear_combination (-ψ (c 1)) * Φss' + φ (c 1) * Ψss')
      (by linear_combination (-ψ (c 1)) * Φst + φ (c 1) * Ψst)
      (by linear_combination (-ψ (c 1)) * Φst' + φ (c 1) * Ψst')
      (by linear_combination (-ψ (c 1)) * Φts' + φ (c 1) * Ψts')
    have h₀ := polar_rank_two_aux (φ (c 1) * ψ (c 0) - φ (c 0) * ψ (c 1))
      (u 1 (x, 0)) (u 1 (y, 0)) (u 1 (0, x')) (u 1 (0, y'))
      (v 1 (x, 0)) (v 1 (y, 0)) (v 1 (0, x')) (v 1 (0, y')) (ψ (c 0))
      (by linear_combination (-ψ (c 0)) * Φss + φ (c 0) * Ψss)
      (by linear_combination (-ψ (c 0)) * Φss' + φ (c 0) * Ψss')
      (by linear_combination (-ψ (c 0)) * Φst + φ (c 0) * Ψst)
      (by linear_combination (-ψ (c 0)) * Φst' + φ (c 0) * Ψst')
      (by linear_combination (-ψ (c 0)) * Φts' + φ (c 0) * Ψts')
    rw [h₀, h₁] at Ψtt'
    simp at Ψtt'

/-- A quadratic algorithm for the multiplication with `r` products gives one for `ℓ ∘ μ` with
`r - 2 dim I - dim (A ⧸ I)` products, where `μ : M × M → A` is the restricted multiplication,
`I` a nilpotent two-sided ideal, `I I, M I, I M ⊆ I₀ ⊆ I`, `M M ⊆ I`, and `ℓ` vanishes on `I₀`. -/
theorem quad_mul_mem {A : Type*} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
    (I : Ideal A) [I.IsTwoSided] (hI : IsNilpotent I)
    (I₀ : Submodule ℂ A) (hI₀ : ∀ z ∈ I₀, z ∈ I) (M : Submodule ℂ A)
    (hII : ∀ z ∈ I, ∀ z' ∈ I, z * z' ∈ I₀) (hMI : ∀ x ∈ M, ∀ z ∈ I, x * z ∈ I₀)
    (hIM : ∀ z ∈ I, ∀ x ∈ M, z * x ∈ I₀) (hMM : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ I)
    {W : Type*} [AddCommGroup W] [Module ℂ W] (ℓ : A →ₗ[ℂ] W) (hℓ : ∀ z ∈ I₀, ℓ z = 0)
    {r : ℕ} (h : QuadraticAlgorithmWithin (LinearMap.mul ℂ A) r) :
    ∃ r', QuadraticAlgorithmWithin
        (((LinearMap.mul ℂ A).compl₁₂ M.subtype M.subtype).compr₂ ℓ) r' ∧
      r' + 2 * finrank ℂ (I.restrictScalars ℂ) + finrank ℂ (A ⧸ I) ≤ r := by
  classical
  obtain ⟨u, v, c, hc⟩ := h
  have hpol := polar_of_quadraticAlgorithm hc
  let I' := I.restrictScalars ℂ
  let J : Submodule ℂ (A × A) := I'.prod I'
  obtain ⟨L, K, -, -, hkill, hsup, hdim, hstuck⟩ := exists_kill u v univ J ⊤
  rw [top_inf_eq] at hsup
  have hzero (z : A × A) (hz : z ∈ L ⊓ J) (z' : A × A) (hz' : z' ∈ L) :
      z.1 * z'.2 + z'.1 * z.2 = 0 := by
    have he := hpol z z'
    simp only [LinearMap.mul_apply'] at he
    rw [he]
    refine sum_eq_zero fun t _ => ?_
    by_cases htK : t ∈ K
    · rcases hkill t htK with h0 | h0
      · rw [h0 z (Submodule.mem_inf.mp hz).1, h0 z' hz', zero_mul, zero_mul, add_zero, zero_smul]
      · rw [h0 z (Submodule.mem_inf.mp hz).1, h0 z' hz', mul_zero, mul_zero, add_zero,
          zero_smul]
    · obtain ⟨h1, h2⟩ := hstuck t (mem_univ t) htK z hz
      rw [h1, h2, zero_mul, mul_zero, add_zero, zero_smul]
  have hbot : L ⊓ J = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp (Submodule.mem_inf.mp hz).2
    have hx' : z.1 ∈ I := hx
    have hy' : z.2 ∈ I := hy
    have hmem (p : A × A) : p ∈ L ⊔ J := by rw [hsup]; exact Submodule.mem_top
    obtain ⟨l₁, hl₁, j₁, hj₁, h₁⟩ := Submodule.mem_sup.mp (hmem ((0 : A), (1 : A)))
    obtain ⟨l₂, hl₂, j₂, hj₂, h₂⟩ := Submodule.mem_sup.mp (hmem ((1 : A), (0 : A)))
    obtain ⟨ha, hb⟩ := Submodule.mem_prod.mp hj₁
    obtain ⟨hc', hd⟩ := Submodule.mem_prod.mp hj₂
    have ha' : j₁.1 ∈ I := ha
    have hb' : j₁.2 ∈ I := hb
    have hc'' : j₂.1 ∈ I := hc'
    have hd' : j₂.2 ∈ I := hd
    have e₁ := hzero z hz l₁ hl₁
    have e₂ := hzero z hz l₂ hl₂
    rw [eq_sub_of_add_eq h₁] at e₁
    rw [eq_sub_of_add_eq h₂] at e₂
    simp only [Prod.fst_sub, Prod.snd_sub] at e₁ e₂
    have hx₁ : z.1 = z.1 * j₁.2 + j₁.1 * z.2 := eq_of_sub_eq_zero (by rw [← e₁]; noncomm_ring)
    have hy₁ : z.2 = j₂.1 * z.2 + z.1 * j₂.2 := eq_of_sub_eq_zero (by rw [← e₂]; noncomm_ring)
    have hpow (k : ℕ) : z.1 ∈ I ^ k ∧ z.2 ∈ I ^ k := by
      induction k with
      | zero =>
        simp only [Submodule.pow_zero, Ideal.one_eq_top, Submodule.mem_top, and_self]
      | succ k ih =>
        constructor
        · rw [hx₁]
          refine Ideal.add_mem _ ?_ ?_
          · rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul ih.1 hb'
          · rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul ha' ih.2
        · rw [hy₁]
          refine Ideal.add_mem _ ?_ ?_
          · rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul hc'' ih.2
          · rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul ih.1 hd'
    obtain ⟨e, he⟩ := hI
    obtain ⟨h1, h2⟩ := hpow e
    rw [he] at h1 h2
    exact Prod.ext (Ideal.mem_bot.mp h1) (Ideal.mem_bot.mp h2)
  have hJ : finrank ℂ J = 2 * finrank ℂ I' := by
    rw [(Submodule.prodEquiv I' I').finrank_eq, Module.finrank_prod]
    ring
  have hcard : K.card = 2 * finrank ℂ I' := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq L J
    rw [hsup, hbot, finrank_bot, finrank_top] at h
    rw [finrank_top] at hdim
    omega
  obtain ⟨σ', hσ'⟩ := exists_retraction_of_sup_eq_top L J hsup
  have hL (z : A × A) (hz : z ∈ L) : z.1 * z.2 = ∑ t ∈ Kᶜ, (u t z * v t z) • c t := by
    have h0 := hc z.1 z.2
    simp only [LinearMap.mul_apply', Prod.mk.eta] at h0
    rw [h0]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ ht => ?_
    rw [Finset.mem_compl, not_not] at ht
    rcases hkill t ht with h0 | h0
    · rw [h0 z hz, zero_mul, zero_smul]
    · rw [h0 z hz, mul_zero, zero_smul]
  let q := Ideal.Quotient.mkₐ ℂ I
  obtain ⟨sec, hsec⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective ℂ I))
  have hsec' (x : A ⧸ I) : q (sec x) = x := LinearMap.congr_fun hsec x
  have hq (a b : A) (hab : a - b ∈ I) : q b = q a := by
    rw [Ideal.Quotient.mkₐ_eq_mk]
    exact (Ideal.Quotient.eq.mpr hab).symm
  have hσq (a b : A) : q (σ' (a, b)).1 = q a ∧ q (σ' (a, b)).2 = q b := by
    obtain ⟨h1, h2⟩ := Submodule.mem_prod.mp (hσ' (a, b)).2
    exact ⟨hq a _ h1, hq b _ h2⟩
  have hspan : Submodule.span ℂ ((fun t => q (c t)) '' ((Kᶜ : Finset (Fin r)) : Set (Fin r))) =
      ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : x = q ((σ' (sec x, 1)).1 * (σ' (sec x, 1)).2) := by
      rw [map_mul, (hσq _ _).1, (hσq _ _).2, hsec', map_one, mul_one]
    rw [hx, hL _ (hσ' _).1, map_sum]
    exact Submodule.sum_mem _ fun t ht => by
      rw [show q ((u t (σ' (sec x, 1)) * v t (σ' (sec x, 1))) • c t) =
          (u t (σ' (sec x, 1)) * v t (σ' (sec x, 1))) • q (c t) from
        q.toLinearMap.map_smul _ _]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, by simpa using ht, rfl⟩)
  obtain ⟨U, hU, bas, hbas⟩ := exists_basis_in (Kᶜ : Finset (Fin r)) (fun t => q (c t)) hspan
  let σ'' : A ⧸ I →ₗ[ℂ] A := bas.constr ℂ (fun i : U => c i)
  have hσ'' (i : U) : σ'' (q (c i)) = c i := by
    rw [← hbas i]
    exact bas.constr_basis ℂ _ i
  let π : A →ₗ[ℂ] A := LinearMap.id - σ''.comp q.toLinearMap
  have hπc (t : Fin r) (ht : t ∈ U) : π (c t) = 0 := by
    change c t - σ'' (q (c t)) = 0
    rw [hσ'' ⟨t, ht⟩, sub_self]
  have hπI (z : A) (hz : z ∈ I) : π z = z := by
    change z - σ'' (q z) = z
    rw [show q z = 0 from Ideal.Quotient.eq_zero_iff_mem.mpr hz, map_zero, sub_zero]
  let τ : (M × M) →ₗ[ℂ] A × A := σ'.comp (M.subtype.prodMap M.subtype)
  have hτ (x y : M) : τ (x, y) = σ' ((x : A), (y : A)) := rfl
  refine ⟨(Kᶜ \ U).card, quadraticAlgorithmWithin_of_finset (Kᶜ \ U) (fun t => (u t).comp τ)
    (fun t => (v t).comp τ) (fun t => ℓ (π (c t))) fun x y => ?_, ?_⟩
  · change ℓ ((x : A) * y) = _
    simp only [LinearMap.comp_apply, hτ]
    set p := σ' ((x : A), (y : A))
    obtain ⟨ha, hb⟩ := Submodule.mem_prod.mp (hσ' ((x : A), (y : A))).2
    have ha' : (x : A) - p.1 ∈ I := ha
    have hb' : (y : A) - p.2 ∈ I := hb
    have hxy : (x : A) * y ∈ I := hMM x x.2 y y.2
    have ht0 : p.1 * p.2 - (x : A) * y ∈ I₀ := by
      have e : p.1 * p.2 - (x : A) * y = -((x : A) * ((y : A) - p.2)) +
          -(((x : A) - p.1) * (y : A)) + ((x : A) - p.1) * ((y : A) - p.2) := by noncomm_ring
      rw [e]
      exact add_mem (add_mem (I₀.neg_mem (hMI x x.2 _ hb')) (I₀.neg_mem (hIM _ ha' y y.2)))
        (hII _ ha' _ hb')
    have hp : ℓ ((x : A) * y) = ℓ (π (p.1 * p.2)) := by
      rw [show p.1 * p.2 = (x : A) * y + (p.1 * p.2 - (x : A) * y) by abel, map_add,
        hπI _ hxy, hπI _ (hI₀ _ ht0), map_add, hℓ _ ht0, add_zero]
    rw [hp, hL p (hσ' _).1, map_sum, map_sum]
    simp only [LinearMap.map_smul]
    symm
    refine Finset.sum_subset Finset.sdiff_subset fun t ht ht' => ?_
    have htU : t ∈ U := by
      by_contra hn
      exact ht' (Finset.mem_sdiff.mpr ⟨ht, hn⟩)
    rw [hπc t htU, map_zero, smul_zero]
  · have h1 := Finset.card_sdiff_of_subset hU
    have h2 : finrank ℂ (A ⧸ I) = U.card := by
      rw [finrank_eq_card_basis bas, Fintype.card_coe]
    have h3 : Kᶜ.card + K.card = r := by
      rw [Finset.card_compl_add_card, Fintype.card_fin]
    have h4 := Finset.card_le_card hU
    change _ + 2 * finrank ℂ I' + _ ≤ r
    omega

/-- The bound `2 dim A` for quadratic algorithms from a two-sided subspace `J` with `J J J = 0`,
`I₀ ≤ J`, `M` with `J J, M J, J M ⊆ I₀`, `M M ⊆ J`, `dim A ≤ dim J + 3`, and the pair of forms
`(u₁v₂ + u₂v₁, u₂v₂)` on `x, y ∈ M`. -/
theorem two_mul_finrank_le_quad_of_forms {A : Type*} [Ring A] [Algebra ℂ A] [Module.Finite ℂ A]
    (J I₀ M : Submodule ℂ A)
    (hJl : ∀ a z, z ∈ J → a * z ∈ J) (hJr : ∀ a z, z ∈ J → z * a ∈ J)
    (hJ3 : ∀ a ∈ J, ∀ b ∈ J, ∀ c ∈ J, a * b * c = 0) (hI₀ : I₀ ≤ J)
    (hJJ : ∀ z ∈ J, ∀ z' ∈ J, z * z' ∈ I₀) (hMJ : ∀ x ∈ M, ∀ z ∈ J, x * z ∈ I₀)
    (hJM : ∀ z ∈ J, ∀ x ∈ M, z * x ∈ I₀) (hMM : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ J)
    (hdim : finrank ℂ A ≤ finrank ℂ J + 3) {x y : A} (hx : x ∈ M) (hy : y ∈ M)
    (φ ψ : A →ₗ[ℂ] ℂ) (hφ : ∀ z ∈ I₀, φ z = 0) (hψ : ∀ z ∈ I₀, ψ z = 0)
    (h1 : φ (x * x) = 0) (h2 : φ (x * y) = 1) (h3 : φ (y * x) = 1)
    (h5 : ψ (x * x) = 0) (h6 : ψ (x * y) = 0) (h7 : ψ (y * x) = 0) (h8 : ψ (y * y) = 1)
    (r : ℕ) (hr : QuadraticAlgorithmWithin (LinearMap.mul ℂ A) r) : 2 * finrank ℂ A ≤ r := by
  let I : Ideal A :=
    { carrier := J
      add_mem' := J.add_mem
      zero_mem' := J.zero_mem
      smul_mem' := fun a z hz => hJl a z hz }
  have : I.IsTwoSided := ⟨fun b ha => hJr b _ ha⟩
  have hIJ : I.restrictScalars ℂ = J := Submodule.ext fun z => Iff.rfl
  have hd : finrank ℂ (A ⧸ I) + finrank ℂ (I.restrictScalars ℂ) = finrank ℂ A :=
    (I.restrictScalars ℂ).finrank_quotient_add_finrank
  have hJ' : finrank ℂ (I.restrictScalars ℂ) = finrank ℂ J := by rw [hIJ]
  have hnil : IsNilpotent I := by
    refine ⟨3, le_bot_iff.mp ?_⟩
    change I ^ (0 + 1 + 1 + 1) ≤ ⊥
    rw [Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_zero]
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    refine Submodule.mul_induction_on ha (fun a₁ ha₁ a₂ ha₂ => ?_) (fun s t hs ht => ?_)
    · rw [Ideal.mem_bot]
      exact hJ3 a₁ (Ideal.mul_le_right ha₁) a₂ ha₂ b hb
    · rw [Ideal.mem_bot] at hs ht ⊢
      rw [add_mul, hs, ht, add_zero]
  obtain ⟨r', hr', hle⟩ := quad_mul_mem I hnil I₀ (fun z hz => hI₀ hz) M hJJ hMJ hJM hMM
    (φ.prod ψ) (fun z hz => by simp [hφ z hz, hψ z hz]) hr
  have h3' : 3 ≤ r' := by
    by_contra hlt
    exact quad_false_of_le_two (f := ((LinearMap.mul ℂ A).compl₁₂ M.subtype M.subtype).compr₂
      (φ.prod ψ)) (x := ⟨x, hx⟩) (y := ⟨y, hy⟩) (x' := ⟨x, hx⟩) (y' := ⟨y, hy⟩)
      (φ := LinearMap.fst ℂ ℂ ℂ) (ψ := LinearMap.snd ℂ ℂ ℂ) h1 h2 h3 h5 h6 h7 h8 r' (by omega) hr'
  omega

/-- If `χ ∘ f` has an identity minor of size `ρ`, a quadratic algorithm for `f` has at least `ρ`
products whose output `χ` does not kill. -/
theorem minor_le_card {M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    [AddCommGroup P] [Module ℂ P] {f : M →ₗ[ℂ] N →ₗ[ℂ] P} {r : ℕ}
    {u v : Fin r → (M × N) →ₗ[ℂ] ℂ} {c : Fin r → P}
    (hc : ∀ x y, f x y = ∑ t, (u t (x, y) * v t (x, y)) • c t) (χ : P →ₗ[ℂ] ℂ) {ρ : ℕ}
    (a : Fin ρ → M) (b : Fin ρ → N) (hab : ∀ i j, χ (f (a i) (b j)) = if i = j then 1 else 0) :
    ρ ≤ (Finset.univ.filter fun t => χ (c t) ≠ 0).card := by
  classical
  set S := Finset.univ.filter fun t => χ (c t) ≠ 0 with hS
  let Λ : (M × N) →ₗ[ℂ] (S → ℂ) × (S → ℂ) :=
    LinearMap.prod (LinearMap.pi fun t : S => u t) (LinearMap.pi fun t : S => v t)
  let w : Fin ρ ⊕ Fin ρ → M × N := Sum.elim (fun i => (a i, 0)) (fun j => (0, b j))
  have hpol := polar_of_quadraticAlgorithm hc
  have hli : LinearIndependent ℂ (Λ ∘ w) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    set z := ∑ k, g k • w k with hz_def
    have hz : Λ z = 0 := by
      rw [hz_def, map_sum]
      simpa only [map_smul, Function.comp_apply] using hg
    have huv (t : Fin r) (ht : t ∈ S) : u t z = 0 ∧ v t z = 0 := by
      have h1 := congrArg (fun p => p.1 ⟨t, ht⟩) hz
      have h2 := congrArg (fun p => p.2 ⟨t, ht⟩) hz
      exact ⟨h1, h2⟩
    have hχ (z' : M × N) : χ (f z.1 z'.2 + f z'.1 z.2) = 0 := by
      rw [hpol, map_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      rw [map_smul, smul_eq_mul]
      by_cases ht : t ∈ S
      · rw [(huv t ht).1, (huv t ht).2]
        ring
      · have h0 : χ (c t) = 0 := by
          by_contra hne
          exact ht (Finset.mem_filter.mpr ⟨Finset.mem_univ t, hne⟩)
        rw [h0, mul_zero]
    have hz1 : z.1 = ∑ i, g (Sum.inl i) • a i := by
      rw [hz_def, Prod.fst_sum, Fintype.sum_sum_type]
      simp [w]
    have hz2 : z.2 = ∑ j, g (Sum.inr j) • b j := by
      rw [hz_def, Prod.snd_sum, Fintype.sum_sum_type]
      simp [w]
    intro k
    cases k with
    | inl j =>
      have h := hχ (0, b j)
      simp only [map_zero, LinearMap.zero_apply, add_zero] at h
      rw [hz1, map_sum, LinearMap.sum_apply, map_sum] at h
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, hab, mul_ite, mul_one,
        mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
      exact h
    | inr i =>
      have h := hχ (a i, 0)
      simp only [map_zero, zero_add] at h
      rw [hz2, map_sum, map_sum] at h
      simp only [map_smul, smul_eq_mul, hab, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ite_true] at h
      exact h
  have h := hli.fintype_card_le_finrank
  rw [Fintype.card_sum, Fintype.card_fin, Module.finrank_prod, Module.finrank_fintype_fun_eq_card,
    Fintype.card_coe] at h
  omega

/-- The bound `2 dim A` for quadratic algorithms from a two-sided subspace `J` with `J J = 0`,
a subspace `M` with `M J = J M = 0` and `M M ⊆ J`, once every quadratic algorithm for the
restricted multiplication `M × M → A` has at least `dim A - dim J` products. -/
theorem two_mul_finrank_le_quad_of_submodule {A : Type*} [Ring A] [Algebra ℂ A]
    [Module.Finite ℂ A] (J M : Submodule ℂ A)
    (hJl : ∀ a z, z ∈ J → a * z ∈ J) (hJr : ∀ a z, z ∈ J → z * a ∈ J)
    (hJJ : ∀ z ∈ J, ∀ z' ∈ J, z * z' = 0) (hMJ : ∀ x ∈ M, ∀ z ∈ J, x * z = 0)
    (hJM : ∀ z ∈ J, ∀ x ∈ M, z * x = 0) (hMM : ∀ x ∈ M, ∀ y ∈ M, x * y ∈ J)
    (hR : ∀ r', QuadraticAlgorithmWithin ((LinearMap.mul ℂ A).compl₁₂ M.subtype M.subtype) r' →
      finrank ℂ A ≤ finrank ℂ J + r')
    (r : ℕ) (hr : QuadraticAlgorithmWithin (LinearMap.mul ℂ A) r) : 2 * finrank ℂ A ≤ r := by
  let I : Ideal A :=
    { carrier := J
      add_mem' := J.add_mem
      zero_mem' := J.zero_mem
      smul_mem' := fun a z hz => hJl a z hz }
  have : I.IsTwoSided := ⟨fun b ha => hJr b _ ha⟩
  have hIJ : I.restrictScalars ℂ = J := Submodule.ext fun z => Iff.rfl
  have hd : finrank ℂ (A ⧸ I) + finrank ℂ (I.restrictScalars ℂ) = finrank ℂ A :=
    (I.restrictScalars ℂ).finrank_quotient_add_finrank
  have hJ' : finrank ℂ (I.restrictScalars ℂ) = finrank ℂ J := by rw [hIJ]
  have hnil : IsNilpotent I := by
    refine ⟨2, le_bot_iff.mp ?_⟩
    change I ^ (0 + 1 + 1) ≤ ⊥
    rw [Submodule.pow_succ, Submodule.pow_succ, Submodule.pow_zero]
    refine Ideal.mul_le.mpr fun a ha b hb => ?_
    rw [Ideal.mem_bot]
    exact hJJ a (Ideal.mul_le_right ha) b hb
  obtain ⟨r', hr', hle⟩ := quad_mul_mem I hnil ⊥
    (fun z hz => by rw [Submodule.mem_bot] at hz; rw [hz]; exact I.zero_mem) M
    (fun z hz z' hz' => by rw [hJJ z hz z' hz']; exact Submodule.zero_mem _)
    (fun x hx z hz => by rw [hMJ x hx z hz]; exact Submodule.zero_mem _)
    (fun z hz x hx => by rw [hJM z hz x hx]; exact Submodule.zero_mem _) hMM
    LinearMap.id (fun z hz => by rw [Submodule.mem_bot] at hz; rw [hz, map_zero]) hr
  have h := hR r' (by obtain ⟨u, v, c, hc⟩ := hr'; exact ⟨u, v, c, hc⟩)
  omega

/-- `minor_le_card` for an identity minor of size one. -/
theorem minor1_le_card {M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] [AddCommGroup P] [Module ℂ P] {f : M →ₗ[ℂ] N →ₗ[ℂ] P} {r : ℕ}
    {u v : Fin r → (M × N) →ₗ[ℂ] ℂ} {c : Fin r → P}
    (hc : ∀ x y, f x y = ∑ t, (u t (x, y) * v t (x, y)) • c t) (χ : P →ₗ[ℂ] ℂ) (a₀ : M) (b₀ : N)
    (h00 : χ (f a₀ b₀) = 1) : 1 ≤ (Finset.univ.filter fun t => χ (c t) ≠ 0).card :=
  minor_le_card hc χ ![a₀] ![b₀] (by intro i j; fin_cases i; fin_cases j; simpa using h00)

/-- `minor_le_card` for an identity minor of size two. -/
theorem minor2_le_card {M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] [AddCommGroup P] [Module ℂ P] {f : M →ₗ[ℂ] N →ₗ[ℂ] P} {r : ℕ}
    {u v : Fin r → (M × N) →ₗ[ℂ] ℂ} {c : Fin r → P}
    (hc : ∀ x y, f x y = ∑ t, (u t (x, y) * v t (x, y)) • c t) (χ : P →ₗ[ℂ] ℂ) (a₀ a₁ : M)
    (b₀ b₁ : N) (h00 : χ (f a₀ b₀) = 1) (h01 : χ (f a₀ b₁) = 0) (h10 : χ (f a₁ b₀) = 0)
    (h11 : χ (f a₁ b₁) = 1) : 2 ≤ (Finset.univ.filter fun t => χ (c t) ≠ 0).card :=
  minor_le_card hc χ ![a₀, a₁] ![b₀, b₁] (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h10, h11])

/-- `minor_le_card` for an identity minor of size three. -/
theorem minor3_le_card {M N P : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
    [Module ℂ N] [AddCommGroup P] [Module ℂ P] {f : M →ₗ[ℂ] N →ₗ[ℂ] P} {r : ℕ}
    {u v : Fin r → (M × N) →ₗ[ℂ] ℂ} {c : Fin r → P}
    (hc : ∀ x y, f x y = ∑ t, (u t (x, y) * v t (x, y)) • c t) (χ : P →ₗ[ℂ] ℂ) (a₀ a₁ a₂ : M)
    (b₀ b₁ b₂ : N) (h00 : χ (f a₀ b₀) = 1) (h01 : χ (f a₀ b₁) = 0) (h02 : χ (f a₀ b₂) = 0)
    (h10 : χ (f a₁ b₀) = 0) (h11 : χ (f a₁ b₁) = 1) (h12 : χ (f a₁ b₂) = 0)
    (h20 : χ (f a₂ b₀) = 0) (h21 : χ (f a₂ b₁) = 0) (h22 : χ (f a₂ b₂) = 1) :
    3 ≤ (Finset.univ.filter fun t => χ (c t) ≠ 0).card :=
  minor_le_card hc χ ![a₀, a₁, a₂] ![b₀, b₁, b₂] (by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h00, h01, h02, h10, h11, h12, h20, h21, h22])

end QuadBlock

/-- Every quadratic algorithm for the multiplication of `ℂ[x]/I` has at least twice its dimension
many products: on `J = m²` and the degree-one part `M`, four products cannot compute the
multiplication `M × M → A`, since some nonzero member of its pencil is reached by at most one
product while every nonzero member has an identity minor of size two. -/
theorem quad_ge2 : ∀ r, QuadraticAlgorithmWithin (LinearMap.mul ℂ Q) r → 18 ≤ r := by
  intro r hr
  obtain ⟨⟨e, he⟩, _⟩ := transfer
  have hfin : finrank ℂ B = 9 := by
    rw [Module.finrank_eq_card_basis (StructAlg.basis : Basis (Fin 9) ℂ B), Fintype.card_fin]
  have hJ := finrank_cs_ge {0, 1, 2, 3, 4} (![5, 6, 7, 8] : Fin 4 → Fin 9) (by decide) (by decide)
  have hzero {S₁ S₂ : Finset (Fin 9)}
      (htab : ∀ i j k, i ∉ S₁ → j ∉ S₂ → k ∈ (Finset.univ : Finset (Fin 9)) → T0 i j k = 0)
      {a z : B} (ha : a ∈ cs S₁) (hz : z ∈ cs S₂) : a * z = 0 := by
    have h := mul_mem_cs htab ha hz
    exact StructAlg.ext fun k => h k (Finset.mem_univ k)
  have hbb (i j l : Fin 9) : ((StructAlg.basis : Basis (Fin 9) ℂ B) i * (StructAlg.basis : Basis (Fin 9) ℂ B) j) l = (T0 i j l : ℂ) :=
    StructAlg.basis_mul_basis_apply i j l
  have hcoord (l : Fin 9) (z : B) : (StructAlg.basis : Basis (Fin 9) ℂ B).coord l z = z l := by
    rw [Basis.coord_apply, StructAlg.basis_repr]
  let _ : CommRing B := BRing
  let _ : Algebra ℂ B := Algebra.ofModule smul_mul_assoc mul_smul_comm
  have hB : QuadraticAlgorithmWithin (LinearMap.mul ℂ B) r := by
    obtain ⟨u, v, c, hc⟩ := hr
    have h' := QuadraticAlgorithmWithin.of_kill hc (f' := LinearMap.mul ℂ B)
      (LinearMap.prodMap e.symm.toLinearMap e.symm.toLinearMap) e.toLinearMap
      (fun x y => by simp [he]) ∅ (by simp)
    simpa using h'
  have key := two_mul_finrank_le_quad_of_submodule (cs {0, 1, 2, 3, 4}) (cs {0, 5, 6, 7, 8})
    (fun a z hz => mul_mem_cs (by decide) (mem_cs_empty a) hz)
    (fun a z hz => mul_mem_cs (by decide) hz (mem_cs_empty a))
    (fun z hz z' hz' => hzero (by decide) hz hz')
    (fun x hx z hz => hzero (by decide) hx hz)
    (fun z hz x hx => hzero (by decide) hz hx)
    (fun x hx y hy => mul_mem_cs (by decide) hx hy) ?_ r hB
  · rw [hfin] at key
    exact key
  intro r' hr'
  rw [hfin]
  suffices h5 : 5 ≤ r' by omega
  by_contra hlt
  obtain ⟨u, v, c, hc⟩ := hr'
  have hE (j : Fin 9) (hj : j ∉ ({0, 5, 6, 7, 8} : Finset (Fin 9))) : (StructAlg.basis : Basis (Fin 9) ℂ B) j ∈ cs {0, 5, 6, 7, 8} :=
    basis_mem_cs hj
  have hexp3 (χ : B →ₗ[ℂ] ℂ) (g : Fin 9 → Fin 9 → ℂ) (hg : ∀ i k, χ ((StructAlg.basis : Basis (Fin 9) ℂ B) i * (StructAlg.basis : Basis (Fin 9) ℂ B) k) = g i k)
      (s₀ s₁ s₂ t₀ t₁ t₂ : ℂ) (i₀ i₁ i₂ k₀ k₁ k₂ : Fin 9) :
      χ ((s₀ • (StructAlg.basis : Basis (Fin 9) ℂ B) i₀ + s₁ • (StructAlg.basis : Basis (Fin 9) ℂ B) i₁ + s₂ • (StructAlg.basis : Basis (Fin 9) ℂ B) i₂) *
        (t₀ • (StructAlg.basis : Basis (Fin 9) ℂ B) k₀ + t₁ • (StructAlg.basis : Basis (Fin 9) ℂ B) k₁ + t₂ • (StructAlg.basis : Basis (Fin 9) ℂ B) k₂)) =
      s₀ * t₀ * g i₀ k₀ + s₀ * t₁ * g i₀ k₁ + s₀ * t₂ * g i₀ k₂ +
      s₁ * t₀ * g i₁ k₀ + s₁ * t₁ * g i₁ k₁ + s₁ * t₂ * g i₁ k₂ +
      s₂ * t₀ * g i₂ k₀ + s₂ * t₁ * g i₂ k₁ + s₂ * t₂ * g i₂ k₂ := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, map_add, map_smul, smul_eq_mul, hg]
    ring
  -- a nonzero member that vanishes on the outputs of all products but the first
  let w : Fin 4 → (Fin (r' - 1) → ℂ) := fun j s =>
    (StructAlg.basis : Basis (Fin 9) ℂ B).coord (![5, 6, 7, 8] j) (c ⟨s.val + 1, by omega⟩)
  have hnli : ¬ LinearIndependent ℂ w := fun h => by
    have h' := h.fintype_card_le_finrank
    rw [Fintype.card_fin, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h'
    omega
  obtain ⟨g, hgw, hg0⟩ := Fintype.not_linearIndependent_iff.mp hnli
  have hgv (i k : Fin 9) : (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) ((StructAlg.basis : Basis (Fin 9) ℂ B) i * (StructAlg.basis : Basis (Fin 9) ℂ B) k) = g 0 * (T0 i k 5 : ℂ) + g 1 * (T0 i k 6 : ℂ) + g 2 * (T0 i k 7 : ℂ) + g 3 * (T0 i k 8 : ℂ) := by
    simp only [LinearMap.add_apply, LinearMap.smul_apply, hcoord, hbb, smul_eq_mul]
  have hg : ∀ i k, (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) ((StructAlg.basis : Basis (Fin 9) ℂ B) i * (StructAlg.basis : Basis (Fin 9) ℂ B) k) = g 0 * (T0 i k 5 : ℂ) + g 1 * (T0 i k 6 : ℂ) + g 2 * (T0 i k 7 : ℂ) + g 3 * (T0 i k 8 : ℂ) := hgv
  have hS : (Finset.univ.filter fun t => (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) (c t) ≠ 0).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    have h0 (t : Fin r') (ht : (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) (c t) ≠ 0) : t.val = 0 := by
      by_contra hne
      apply ht
      have h1 := congrFun hgw ⟨t.val - 1, by omega⟩
      simp only [Fin.sum_univ_four, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, w,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
        Fin.succ_one_eq_two] at h1
      have ht' : (⟨t.val - 1 + 1, by omega⟩ : Fin r') = t := Fin.ext (by simp only; omega)
      rw [ht'] at h1
      simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination h1
    exact Fin.ext ((h0 a (Finset.mem_filter.mp ha).2).trans (h0 b (Finset.mem_filter.mp hb).2).symm)
  obtain ⟨j, hj⟩ := hg0
  by_cases hg0 : g 0 ≠ 0
  · have h2 := minor2_le_card hc (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8)
          (⟨(1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 1 (by decide))) (Submodule.smul_mem _ _ (hE 1 (by decide)))) (Submodule.smul_mem _ _ (hE 1 (by decide)))⟩ : ↥(cs {0, 5, 6, 7, 8})) (⟨(1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 3 (by decide))) (Submodule.smul_mem _ _ (hE 3 (by decide)))) (Submodule.smul_mem _ _ (hE 3 (by decide)))⟩ : ↥(cs {0, 5, 6, 7, 8})) (⟨(1 / g 0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 3 (by decide))) (Submodule.smul_mem _ _ (hE 3 (by decide)))) (Submodule.smul_mem _ _ (hE 3 (by decide)))⟩ : ↥(cs {0, 5, 6, 7, 8})) (⟨(1 / g 0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 1 (by decide))) (Submodule.smul_mem _ _ (hE 1 (by decide)))) (Submodule.smul_mem _ _ (hE 1 (by decide)))⟩ : ↥(cs {0, 5, 6, 7, 8}))
          (by show (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1) * ((1 / g 0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3)) = 1; rw [hexp3 _ _ hg]; norm_num [T0]; field_simp)
          (by show (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1) * ((1 / g 0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1)) = 0; rw [hexp3 _ _ hg]; norm_num [T0])
          (by show (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3) * ((1 / g 0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3)) = 0; rw [hexp3 _ _ hg]; norm_num [T0])
          (by show (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3) * ((1 / g 0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1)) = 1; rw [hexp3 _ _ hg]; norm_num [T0]; field_simp)
    omega
  push Not at hg0
  by_cases hg1 : g 1 ≠ 0
  · have h2 := minor2_le_card hc (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8)
          (⟨(1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 2 (by decide))) (Submodule.smul_mem _ _ (hE 2 (by decide)))) (Submodule.smul_mem _ _ (hE 2 (by decide)))⟩ : ↥(cs {0, 5, 6, 7, 8})) (⟨(1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 3 (by decide))) (Submodule.smul_mem _ _ (hE 3 (by decide)))) (Submodule.smul_mem _ _ (hE 3 (by decide)))⟩ : ↥(cs {0, 5, 6, 7, 8})) (⟨(1 / g 1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 3 (by decide))) (Submodule.smul_mem _ _ (hE 3 (by decide)))) (Submodule.smul_mem _ _ (hE 3 (by decide)))⟩ : ↥(cs {0, 5, 6, 7, 8})) (⟨(1 / g 1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 2 (by decide))) (Submodule.smul_mem _ _ (hE 2 (by decide)))) (Submodule.smul_mem _ _ (hE 2 (by decide)))⟩ : ↥(cs {0, 5, 6, 7, 8}))
          (by show (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2) * ((1 / g 1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3)) = 1; rw [hexp3 _ _ hg]; norm_num [T0]; field_simp)
          (by show (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2) * ((1 / g 1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2)) = 0; rw [hexp3 _ _ hg]; norm_num [T0])
          (by show (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3) * ((1 / g 1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3)) = 0; rw [hexp3 _ _ hg]; norm_num [T0])
          (by show (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 3) * ((1 / g 1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2)) = 1; rw [hexp3 _ _ hg]; norm_num [T0]; field_simp)
    omega
  push Not at hg1
  by_cases hg2 : g 2 ≠ 0
  · have h2 := minor2_le_card hc (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8)
          (⟨(1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 1 (by decide))) (Submodule.smul_mem _ _ (hE 1 (by decide)))) (Submodule.smul_mem _ _ (hE 1 (by decide)))⟩ : ↥(cs {0, 5, 6, 7, 8})) (⟨(1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 4 (by decide))) (Submodule.smul_mem _ _ (hE 4 (by decide)))) (Submodule.smul_mem _ _ (hE 4 (by decide)))⟩ : ↥(cs {0, 5, 6, 7, 8})) (⟨(1 / g 2 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 4 (by decide))) (Submodule.smul_mem _ _ (hE 4 (by decide)))) (Submodule.smul_mem _ _ (hE 4 (by decide)))⟩ : ↥(cs {0, 5, 6, 7, 8})) (⟨(1 / g 2 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 1 (by decide))) (Submodule.smul_mem _ _ (hE 1 (by decide)))) (Submodule.smul_mem _ _ (hE 1 (by decide)))⟩ : ↥(cs {0, 5, 6, 7, 8}))
          (by show (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1) * ((1 / g 2 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4)) = 1; rw [hexp3 _ _ hg]; norm_num [T0]; field_simp)
          (by show (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1) * ((1 / g 2 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1)) = 0; rw [hexp3 _ _ hg]; norm_num [T0])
          (by show (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4) * ((1 / g 2 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4)) = 0; rw [hexp3 _ _ hg]; norm_num [T0])
          (by show (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4) * ((1 / g 2 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 1)) = 1; rw [hexp3 _ _ hg]; norm_num [T0]; field_simp)
    omega
  push Not at hg2
  by_cases hg3 : g 3 ≠ 0
  · have h2 := minor2_le_card hc (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8)
          (⟨(1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 2 (by decide))) (Submodule.smul_mem _ _ (hE 2 (by decide)))) (Submodule.smul_mem _ _ (hE 2 (by decide)))⟩ : ↥(cs {0, 5, 6, 7, 8})) (⟨(1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 4 (by decide))) (Submodule.smul_mem _ _ (hE 4 (by decide)))) (Submodule.smul_mem _ _ (hE 4 (by decide)))⟩ : ↥(cs {0, 5, 6, 7, 8})) (⟨(1 / g 3 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 4 (by decide))) (Submodule.smul_mem _ _ (hE 4 (by decide)))) (Submodule.smul_mem _ _ (hE 4 (by decide)))⟩ : ↥(cs {0, 5, 6, 7, 8})) (⟨(1 / g 3 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2, Submodule.add_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ (hE 2 (by decide))) (Submodule.smul_mem _ _ (hE 2 (by decide)))) (Submodule.smul_mem _ _ (hE 2 (by decide)))⟩ : ↥(cs {0, 5, 6, 7, 8}))
          (by show (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2) * ((1 / g 3 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4)) = 1; rw [hexp3 _ _ hg]; norm_num [T0]; field_simp)
          (by show (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2) * ((1 / g 3 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2)) = 0; rw [hexp3 _ _ hg]; norm_num [T0])
          (by show (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4) * ((1 / g 3 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4)) = 0; rw [hexp3 _ _ hg]; norm_num [T0])
          (by show (g 0 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 5 + g 1 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 6 + g 2 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 7 + g 3 • (StructAlg.basis : Basis (Fin 9) ℂ B).coord 8) (((1 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 4) * ((1 / g 3 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2 + (0 : ℂ) • (StructAlg.basis : Basis (Fin 9) ℂ B) 2)) = 1; rw [hexp3 _ _ hg]; norm_num [T0]; field_simp)
    omega
  push Not at hg3
  fin_cases j <;> simp_all
theorem main  :
    18 ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.polynomialQuotientMultiplication 4 ℂ (Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1} ^ 2 + Ideal.span {MvPolynomial.X 2, MvPolynomial.X 3} ^ 2))) := by
  show 18 ≤ StraightLine.multiplicativeComplexity (bilinearPolynomials (LinearMap.mul ℂ Q))
  exact le_multiplicativeComplexity_of_forall (LinearMap.mul ℂ Q) quad_ge2

end FiniteDimensionalPolynomialQuotients.R003492