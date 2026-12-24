import OpenTanuki.AlgebraicGroups.Affine
import Catalogue.LorentzLieAlgebra

/-! The Lorentz group `O(1, 3)`, the isometry group of the Minkowski form `diag(-1, 1, 1, 1)`, its
determinant-one subgroup `SO(1, 3)`, and the Poincaré group, the affine extension of `O(1, 3)`.
The isometry group of a form equals that of its negative, so `O(1, 3)` is also the isometry group
of `diag(1, -1, -1, -1)`. The proper orthochronous Lorentz group `SO⁺(1, 3)` is cut out of the real
points of `SO(1, 3)` by the inequality `g₀₀ > 0`, so it is a subgroup of the real points and not a
matrix group given by equations; its closure under products is the reverse Cauchy–Schwarz
inequality for timelike vectors. When `2` is not a zero divisor, the catalogue's Lorentz Lie
algebra in its basis `J_1, J_2, J_3, K_1, K_2, K_3` is the Lie algebra of `O(1, 3)`. -/

namespace OpenTanuki.AlgebraicGroups

open Matrix MvPolynomial GroupTheory.Coordinates

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

namespace MatrixAlgGroup

section Negation

variable {R : Type u} [CommRing R] {n : ℕ} (B : Matrix (Fin n) (Fin n) R)

/-- The isometry group of a form equals that of its negative. -/
theorem points_formIsometry_neg (S : Type v) [CommRing S] [Algebra R S] :
    (formIsometry.{u, v} (-B)).points S = (formIsometry.{u, v} B).points S := by
  ext g
  rw [mem_points_formIsometry, mem_points_formIsometry, Matrix.map_neg _ (map_neg _),
    Matrix.mul_neg, Matrix.neg_mul, neg_inj]

theorem lieAlgebra_formIsometry_neg (S : Type v) [CommRing S] [Algebra R S] :
    (formIsometry.{u, v} (-B)).lieAlgebra S = (formIsometry.{u, v} B).lieAlgebra S := by
  ext X
  change tangentUnit X ∈ (formIsometry.{u, v} (-B)).points (DualNumber S) ↔
    tangentUnit X ∈ (formIsometry.{u, v} B).points (DualNumber S)
  rw [points_formIsometry_neg]

end Negation

section Lorentz

/-- The Minkowski form `diag(-1, 1, 1, 1)`, with the time coordinate first. -/
def lorentzForm (R : Type*) [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.diagonal ![-1, 1, 1, 1]

variable {R : Type u} [CommRing R]

theorem map_lorentzForm {S : Type*} [CommRing S] (f : R →+* S) :
    (lorentzForm R).map f = lorentzForm S := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [lorentzForm]

private theorem lorentzForm_int : lorentzForm ℤ = -indefiniteForm 1 3 ℤ := by
  decide

theorem lorentzForm_eq_neg_indefiniteForm : lorentzForm R = -indefiniteForm 1 3 R := by
  rw [← map_lorentzForm (Int.castRingHom R), lorentzForm_int, Matrix.map_neg _ (map_neg _),
    map_indefiniteForm]

theorem isUnit_det_lorentzForm : IsUnit (lorentzForm R).det := by
  rw [lorentzForm, Matrix.det_diagonal, Fin.prod_univ_four]
  simp

/-- The Lorentz group `O(1, 3)` is also the isometry group of `diag(1, -1, -1, -1)`. -/
theorem points_lorentz_eq_indefinite (S : Type v) [CommRing S] [Algebra R S] :
    (formIsometry.{u, v} (lorentzForm R)).points S =
      (formIsometry.{u, v} (indefiniteForm 1 3 R)).points S := by
  rw [lorentzForm_eq_neg_indefiniteForm, points_formIsometry_neg]

end Lorentz

section Orthochronous

private theorem lorentz_row (g : GL (Fin 4) ℝ)
    (hg : g ∈ (formIsometry.{0, 0} (lorentzForm ℝ)).points ℝ) :
    g.val 0 0 ^ 2 = 1 + (g.val 0 1 ^ 2 + g.val 0 2 ^ 2 + g.val 0 3 ^ 2) ∧
      g.val 0 0 ^ 2 = 1 + (g.val 1 0 ^ 2 + g.val 2 0 ^ 2 + g.val 3 0 ^ 2) := by
  rw [mem_points_formIsometry, map_lorentzForm] at hg
  have hinv : g.val * (lorentzForm ℝ * g.valᵀ * lorentzForm ℝ) = 1 := by
    have hl : (lorentzForm ℝ * g.valᵀ * lorentzForm ℝ) * g.val = 1 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc g.valᵀ, hg]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [lorentzForm, Matrix.mul_apply, Fin.sum_univ_four]
    exact mul_eq_one_comm.mp hl
  have hsq : lorentzForm ℝ * lorentzForm ℝ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lorentzForm, Matrix.mul_apply, Fin.sum_univ_four]
  have hrow : g.val * lorentzForm ℝ * g.valᵀ = lorentzForm ℝ :=
    calc g.val * lorentzForm ℝ * g.valᵀ =
        g.val * (lorentzForm ℝ * g.valᵀ * lorentzForm ℝ) * lorentzForm ℝ := by
          simp only [Matrix.mul_assoc, hsq, Matrix.mul_one]
      _ = lorentzForm ℝ := by rw [hinv, Matrix.one_mul]
  have h1 := congrFun (congrFun hrow 0) 0
  have h2 := congrFun (congrFun hg 0) 0
  simp [lorentzForm, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply] at h1 h2
  constructor <;> nlinarith [h1, h2]

/-- The proper orthochronous Lorentz group `SO⁺(1, 3)`: the real points of `SO(1, 3)` whose
time-time entry is positive. It is a subgroup of the real points of `SO(1, 3)`, cut out by an
inequality rather than by equations. -/
def properOrthochronous : Subgroup (GL (Fin 4) ℝ) where
  carrier := {g | g ∈ (specialFormIsometry.{0, 0} (lorentzForm ℝ)).points ℝ ∧ 0 < g.val 0 0}
  one_mem' := ⟨Subgroup.one_mem _, by simp⟩
  mul_mem' := by
    rintro g h ⟨hg, hg0⟩ ⟨hh, hh0⟩
    refine ⟨Subgroup.mul_mem _ hg hh, ?_⟩
    rw [points_specialFormIsometry] at hg hh
    obtain ⟨ga, -⟩ := lorentz_row g (Subgroup.mem_inf.mp hg).1
    obtain ⟨-, hb⟩ := lorentz_row h (Subgroup.mem_inf.mp hh).1
    rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_four]
    set a1 := g.val 0 1
    set a2 := g.val 0 2
    set a3 := g.val 0 3
    set b1 := h.val 1 0
    set b2 := h.val 2 0
    set b3 := h.val 3 0
    have hcs : (a1 * b1 + a2 * b2 + a3 * b3) ^ 2 <
        (g.val 0 0 * h.val 0 0) ^ 2 := by
      rw [mul_pow, ga, hb]
      nlinarith [sq_nonneg (a1 * b2 - a2 * b1), sq_nonneg (a1 * b3 - a3 * b1),
        sq_nonneg (a2 * b3 - a3 * b2), sq_nonneg a1, sq_nonneg a2, sq_nonneg a3, sq_nonneg b1,
        sq_nonneg b2, sq_nonneg b3]
    have hpos : 0 < g.val 0 0 * h.val 0 0 := mul_pos hg0 hh0
    have habs := abs_lt_of_sq_lt_sq hcs hpos.le
    have := neg_abs_le (a1 * b1 + a2 * b2 + a3 * b3)
    linarith
  inv_mem' := by
    rintro g ⟨hg, hg0⟩
    refine ⟨Subgroup.inv_mem _ hg, ?_⟩
    rw [points_specialFormIsometry] at hg
    have hgo := (Subgroup.mem_inf.mp hg).1
    rw [mem_points_formIsometry, map_lorentzForm] at hgo
    have hl : (lorentzForm ℝ * g.valᵀ * lorentzForm ℝ) * g.val = 1 := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc g.valᵀ, hgo]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [lorentzForm, Matrix.mul_apply, Fin.sum_univ_four]
    have hinv : (g⁻¹).val = lorentzForm ℝ * g.valᵀ * lorentzForm ℝ := by
      rw [coe_units_inv]
      exact Matrix.inv_eq_left_inv hl
    rw [hinv]
    simpa [lorentzForm, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply] using hg0

theorem properOrthochronous_le :
    properOrthochronous ≤ (specialFormIsometry.{0, 0} (lorentzForm ℝ)).points ℝ :=
  fun _ hg => hg.1

end Orthochronous

section Poincare

variable {R : Type u} [CommRing R] (S : Type v) [CommRing S] [Algebra R S]

/-- The points of the Poincaré group, the affine extension of `O(1, 3)`, are the matrices of the
affine automorphisms of `S⁴` whose linear part is a Lorentz transformation. -/
theorem mem_points_poincare (g : GL (Fin 5) S) :
    g ∈ (formIsometry.{u, v} (lorentzForm R)).affine.points S ↔
      ∃ a, affineToGL a = g ∧
        (affineLinearMatrix a)ᵀ * lorentzForm S * affineLinearMatrix a = lorentzForm S := by
  rw [points_affine, mem_affineSubgroup_iff]
  constructor
  · rintro ⟨a, ha, h, hh, hv⟩
    refine ⟨a, ha, ?_⟩
    rw [← hv, ← map_lorentzForm (algebraMap R S)]
    exact (mem_points_formIsometry _ S).mp hh
  · rintro ⟨a, ha, hL⟩
    refine ⟨a, ha, affineLinearUnit a, ?_, rfl⟩
    rw [mem_points_formIsometry, map_lorentzForm]
    exact hL

end Poincare

section LorentzLie

open Catalogue

/-- The integer matrices of the basis `J_1, J_2, J_3, K_1, K_2, K_3` of the Lorentz algebra:
`J_1 = E_32 - E_23`, `J_2 = E_13 - E_31`, `J_3 = E_21 - E_12`, and `K_a = E_0a + E_a0`, with
indices from `0` and time first. -/
def lorentzMatrix : Fin 6 → Matrix (Fin 4) (Fin 4) ℤ :=
  ![!![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0],
    !![0, 0, 0, 0; 0, 0, 0, 1; 0, 0, 0, 0; 0, -1, 0, 0],
    !![0, 0, 0, 0; 0, 0, -1, 0; 0, 1, 0, 0; 0, 0, 0, 0],
    !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 1, 0; 0, 0, 0, 0; 1, 0, 0, 0; 0, 0, 0, 0],
    !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; 1, 0, 0, 0]]

theorem lorentzMatrix_commutator (a b : Fin 6) :
    ∑ c, LorentzLieAlgebra.tensor ℤ a b c • lorentzMatrix c = lorentzMatrix a * lorentzMatrix b -
      lorentzMatrix b * lorentzMatrix a := by
  revert a b
  decide

variable {R : Type u} [CommRing R]

private theorem lorentz_mem (X : Matrix (Fin 4) (Fin 4) R) :
    X ∈ (formIsometry.{u, u} (lorentzForm R)).lieAlgebra R ↔
      Xᵀ * lorentzForm R = lorentzForm R * -X := by
  rw [lieAlgebra_formIsometry, map_lorentzForm, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule]
  rfl

private theorem lorentz_hmem (c : Fin 6) :
    (lorentzMatrix c).map (Int.cast : ℤ → R) ∈
      (formIsometry.{u, u} (lorentzForm R)).lieAlgebra R := by
  rw [lorentz_mem]
  ext i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    simp [lorentzMatrix, lorentzForm, Matrix.mul_apply, Matrix.diagonal_apply]

private theorem lorentz_hspan (h2 : IsLeftRegular (2 : R)) (X : Matrix (Fin 4) (Fin 4) R)
    (hX : X ∈ (formIsometry.{u, u} (lorentzForm R)).lieAlgebra R) :
    ∃ c : Fin 6 → R, ∑ a, c a • (lorentzMatrix a).map (Int.cast : ℤ → R) = X := by
  rw [lorentz_mem] at hX
  have he : ∀ i j, X j i * lorentzForm R j j = -(lorentzForm R i i * X i j) := fun i j => by
    have := congrFun (congrFun hX i) j
    simpa [Matrix.mul_apply, lorentzForm, Matrix.diagonal_apply, Fin.sum_univ_four,
      Finset.sum_ite_eq'] using this
  have hz : ∀ x : R, x + x = 0 → x = 0 := fun x hx => h2 (by
    change 2 * x = 2 * 0
    rw [two_mul, mul_zero, hx])
  have d0 : X 0 0 = 0 := hz _ (by have := he 0 0; simp [lorentzForm] at this; linear_combination -this)
  have d1 : X 1 1 = 0 := hz _ (by have := he 1 1; simp [lorentzForm] at this; linear_combination this)
  have d2 : X 2 2 = 0 := hz _ (by have := he 2 2; simp [lorentzForm] at this; linear_combination this)
  have d3 : X 3 3 = 0 := hz _ (by have := he 3 3; simp [lorentzForm] at this; linear_combination this)
  have e10 : X 1 0 = X 0 1 := by have := he 0 1; simp [lorentzForm] at this; linear_combination this
  have e20 : X 2 0 = X 0 2 := by have := he 0 2; simp [lorentzForm] at this; linear_combination this
  have e30 : X 3 0 = X 0 3 := by have := he 0 3; simp [lorentzForm] at this; linear_combination this
  have e21 : X 2 1 = -X 1 2 := by have := he 1 2; simp [lorentzForm] at this; linear_combination this
  have e31 : X 3 1 = -X 1 3 := by have := he 1 3; simp [lorentzForm] at this; linear_combination this
  have e32 : X 3 2 = -X 2 3 := by have := he 2 3; simp [lorentzForm] at this; linear_combination this
  refine ⟨![X 3 2, X 1 3, X 2 1, X 0 1, X 0 2, X 0 3], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [lorentzMatrix, Fin.sum_univ_succ, d0, d1, d2, d3, e10, e20, e30, e21, e31, e32]

private theorem lorentz_tensor_cast (a b c : Fin 6) :
    LorentzLieAlgebra.tensor R a b c = (LorentzLieAlgebra.tensor ℤ a b c : R) := by
  rw [LorentzLieAlgebra.tensor_cast, one_mul]
  rfl

private theorem lorentz_entries (a b : Fin 6) :
    (lorentzMatrix a).map (Int.cast : ℤ → R) (![3, 1, 2, 0, 0, 0] b) (![2, 3, 1, 1, 2, 3] b) =
      if a = b then 1 else 0 := by
  fin_cases a <;> fin_cases b <;> simp [lorentzMatrix]

/-- When `2` is not a zero divisor, the catalogue's Lorentz algebra in its basis
`J_1, J_2, J_3, K_1, K_2, K_3` is the Lie algebra of the Lorentz group `O(1, 3)`. -/
noncomputable def lorentzLieEquiv (R : Type u) [CommRing R] (h2 : IsLeftRegular (2 : R)) :
    LorentzLieAlgebra R ≃ₗ⁅R⁆ (formIsometry.{u, u} (lorentzForm R)).lieAlgebra R :=
  lieEquivOfCommutators
    (StructAlg.mul_self_of_tensor (fun i j k => (LorentzLieAlgebra.tensor_lie R).2.1 j i k)
      (LorentzLieAlgebra.tensor_lie R).1)
    (StructAlg.leibniz_of_tensor (LorentzLieAlgebra.tensor_lie R).2.2)
    _ (fun c => (lorentzMatrix c).map (Int.cast : ℤ → R))
    (commutator_map_intCast _ lorentz_tensor_cast lorentzMatrix lorentzMatrix_commutator)
    (linearIndependent_of_entries _ (fun b => (![3, 1, 2, 0, 0, 0] b, ![2, 3, 1, 1, 2, 3] b))
      lorentz_entries)
    lorentz_hmem (lorentz_hspan h2)

/-- The isomorphism `lorentzLieEquiv` sends the `c`-th catalogue basis element to the `c`-th
basis matrix. -/
theorem lorentzLieEquiv_basis (R : Type u) [CommRing R] (h2 : IsLeftRegular (2 : R)) (c : Fin 6) :
    ((lorentzLieEquiv R h2 (LorentzLieAlgebra.basis R c) :
      (formIsometry.{u, u} (lorentzForm R)).lieAlgebra R) : Matrix (Fin 4) (Fin 4) R) =
        (lorentzMatrix c).map (Int.cast : ℤ → R) :=
  lieEquivOfCommutators_basis _ _ _ _ _ _ _ _ _

/-- The Lie algebra of the Lorentz group `O(1, 3)` over a commutative ring `R` in which `2` is not
a zero divisor is the Lorentz algebra `so(1,3)_R`. -/
noncomputable def lieAlgebraEquiv_lorentz (R : Type u) [CommRing R] (h2 : IsLeftRegular (2 : R)) :
    (formIsometry.{u, u} (lorentzForm R)).lieAlgebra R ≃ₗ⁅R⁆ LorentzLieAlgebra R :=
  (lorentzLieEquiv R h2).symm

end LorentzLie

end MatrixAlgGroup

end OpenTanuki.AlgebraicGroups
