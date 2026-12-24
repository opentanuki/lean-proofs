import OpenTanuki.RepresentationTheory.Lie
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Lie.Sl2

/-! The split Lie algebra sl₂ and the integer matrices of its divided-power highest-weight
representations. -/

namespace OpenTanuki.RepresentationTheory.Sl2

open scoped BigOperators Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

open LieAlgebra.SpecialLinear

section Algebra

variable (R : Type*) [CommRing R]

/-- The positive root vector of the trace-zero two-by-two matrices. -/
def e : sl (Fin 2) R := single 0 1 (by decide) 1

/-- The negative root vector of the trace-zero two-by-two matrices. -/
def f : sl (Fin 2) R := single 1 0 (by decide) 1

/-- The simple coroot of the trace-zero two-by-two matrices. -/
def h : sl (Fin 2) R := singleSubSingle 0 1 1

@[simp] theorem lie_e_f : ⁅e R, f R⁆ = h R := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e, f, h]

@[simp] theorem lie_h_e : ⁅h R, e R⁆ = (2 : R) • e R := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e, h, Matrix.mul_apply, Fin.sum_univ_two]
  ring

@[simp] theorem lie_h_f : ⁅h R, f R⁆ = -((2 : R) • f R) := by
  apply Subtype.ext
  rw [sl_bracket]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [f, h, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The standard generators satisfy Mathlib's sl₂ triple relations. -/
theorem isSl2Triple [Nontrivial R] : IsSl2Triple (h R) (e R) (f R) where
  h_ne_zero := by
    intro hz
    have hz' := congrArg (fun x : sl (Fin 2) R => x.val 0 0) hz
    simp [h] at hz'
  lie_e_f := lie_e_f R
  lie_h_e_nsmul := by simp [two_smul]
  lie_h_f_nsmul := by simp [two_smul]

/-- A trace-zero two-by-two matrix is determined by its two off-diagonal entries and its first
diagonal entry, in the order e, f, h. -/
theorem eq_smul_generators (x : sl (Fin 2) R) :
    x = x.val 0 1 • e R + x.val 1 0 • f R + x.val 0 0 • h R := by
  have ht : x.val 0 0 + x.val 1 1 = 0 := by
    have hz : Matrix.trace x.val = 0 := x.property
    simpa only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two] using hz
  have hdiag : x.val 1 1 = -x.val 0 0 := eq_neg_of_add_eq_zero_right ht
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [e, f, h, hdiag]

/-- The coordinates in the ordered basis e, f, h of the split Lie algebra. -/
def coordinates : sl (Fin 2) R ≃ₗ[R] (Fin 3 → R) where
  toFun x := ![x.val 0 1, x.val 1 0, x.val 0 0]
  invFun a := a 0 • e R + a 1 • f R + a 2 • h R
  left_inv x := (eq_smul_generators R x).symm
  right_inv a := by
    ext j
    fin_cases j <;> simp [e, f, h]
  map_add' x y := by
    ext j
    fin_cases j <;> rfl
  map_smul' a x := by
    ext j
    fin_cases j <;> rfl

/-- The basis e, f, h in the order of the catalogue's trace-zero two-by-two record. -/
noncomputable def basis : Module.Basis (Fin 3) R (sl (Fin 2) R) :=
  (Pi.basisFun R (Fin 3)).map (coordinates R).symm

@[simp] theorem coordinates_symm_apply (a : Fin 3 → R) :
    (coordinates R).symm a = a 0 • e R + a 1 • f R + a 2 • h R := rfl

@[simp] theorem basis_zero : basis R 0 = e R := by
  simp [basis, Pi.basisFun_apply]

@[simp] theorem basis_one : basis R 1 = f R := by
  simp [basis, Pi.basisFun_apply]

@[simp] theorem basis_two : basis R 2 = h R := by
  simp [basis, Pi.basisFun_apply]

end Algebra

section Matrices

variable (R : Type*) [CommRing R]
variable (n : ℕ)

/-- The raising matrix in the ordered basis `f^j v₀ / j!` of the highest-weight module. -/
def raising : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j => if i.val + 1 = j.val then (n : R) - i.val else 0

/-- The lowering matrix in the ordered basis `f^j v₀ / j!` of the highest-weight module. -/
def lowering : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.of fun i j => if j.val + 1 = i.val then (i.val : R) else 0

/-- The coroot matrix in the ordered basis `f^j v₀ / j!` of the highest-weight module. -/
def weightMatrix : Matrix (Fin (n + 1)) (Fin (n + 1)) R :=
  Matrix.diagonal fun i => (n : R) - 2 * i.val

private theorem raising_mul_apply (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1)) :
    (raising R n * A) i j = if hi : i.val < n then
      ((n : R) - i.val) * A ⟨i.val + 1, Nat.succ_lt_succ hi⟩ j else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : i.val < n
  · rw [dite_eq_left hi, Finset.sum_eq_single_of_mem ⟨i.val + 1, Nat.succ_lt_succ hi⟩ (by simp)]
    · simp [raising]
    · intro k _ hk
      have hk' : i.val + 1 ≠ k.val := fun q => hk (Fin.ext q.symm)
      simp [raising, hk']
  · rw [dite_eq_right hi]
    apply Finset.sum_eq_zero
    intro k _
    have hk : i.val + 1 ≠ k.val := by have := k.isLt; omega
    simp [raising, hk]

private theorem lowering_mul_apply (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (i j : Fin (n + 1)) :
    (lowering R n * A) i j = if hi : 0 < i.val then
      (i.val : R) * A ⟨i.val - 1, by have := i.isLt; omega⟩ j else 0 := by
  rw [Matrix.mul_apply]
  by_cases hi : 0 < i.val
  · rw [dite_eq_left hi, Finset.sum_eq_single_of_mem ⟨i.val - 1, by have := i.isLt; omega⟩ (by simp)]
    · have heq : i.val - 1 + 1 = i.val := by omega
      simp [lowering, heq]
    · intro k _ hk
      have hk' : k.val + 1 ≠ i.val := fun q => hk (Fin.ext (show k.val = i.val - 1 by omega))
      simp [lowering, hk']
  · rw [dite_eq_right hi]
    apply Finset.sum_eq_zero
    intro k _
    have hk : k.val + 1 ≠ i.val := by omega
    simp [lowering, hk]

/-- A row of the raising matrix reads just the next coordinate. -/
theorem raising_mulVec_apply (v : Fin (n + 1) → R) (i : Fin (n + 1)) :
    (raising R n *ᵥ v) i = if hi : i.val < n then
      ((n : R) - i.val) * v ⟨i.val + 1, Nat.succ_lt_succ hi⟩ else 0 := by
  let A : Matrix (Fin (n + 1)) (Fin (n + 1)) R := Matrix.of fun k _ => v k
  exact raising_mul_apply R n A i 0

private theorem lie_raising_lowering : ⁅raising R n, lowering R n⁆ = weightMatrix R n := by
  ext i j
  simp only [LieRing.of_associative_ring_bracket, Matrix.sub_apply, raising_mul_apply,
    lowering_mul_apply, weightMatrix, Matrix.diagonal_apply]
  by_cases hij : i = j
  · subst j
    simp only [ite_true]
    by_cases hi : i.val < n
    · by_cases hj : 0 < i.val
      · have hpred : i.val - 1 + 1 = i.val := by omega
        simp only [dite_eq_left hi, dite_eq_left hj, lowering, raising, Matrix.of_apply, hpred, ite_true,
          Nat.cast_add, Nat.cast_one, Nat.cast_sub (Nat.one_le_of_lt hj)]
        ring
      · have hz : i.val = 0 := by omega
        have hn : n ≠ 0 := by omega
        simp [lowering, hz, hn]
    · have heq : i.val = n := by have := i.isLt; omega
      by_cases hj : 0 < i.val
      · have hpred : i.val - 1 + 1 = i.val := by omega
        simp only [dite_eq_right hi, dite_eq_left hj, raising, Matrix.of_apply, hpred, ite_true,
          Nat.cast_sub (Nat.one_le_of_lt hj), Nat.cast_one]
        rw [congrArg (fun m : ℕ => (m : R)) heq.symm]
        ring
      · have hz : i.val = 0 := by omega
        simp [hz, ← heq]
  · have hv : i.val ≠ j.val := fun q => hij (Fin.ext q)
    have hs (hi : i.val < n) : lowering R n ⟨i.val + 1, Nat.succ_lt_succ hi⟩ j = 0 := by
      simp [lowering, Ne.symm hv]
    have hp (hi : 0 < i.val) : raising R n ⟨i.val - 1, by have := i.isLt; omega⟩ j = 0 := by
      have hn : i.val - 1 + 1 ≠ j.val := by omega
      simp [raising, hn]
    split_ifs with hi hj <;> simp_all

private theorem lie_weight_raising : ⁅weightMatrix R n, raising R n⁆ = (2 : R) • raising R n := by
  ext i j
  simp only [LieRing.of_associative_ring_bracket, Matrix.sub_apply, weightMatrix,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.smul_apply, raising, Matrix.of_apply]
  split_ifs with heq
  · rw [← heq, Nat.cast_add, Nat.cast_one]
    ring
  · simp

private theorem lie_weight_lowering :
    ⁅weightMatrix R n, lowering R n⁆ = -((2 : R) • lowering R n) := by
  ext i j
  simp only [LieRing.of_associative_ring_bracket, Matrix.sub_apply, weightMatrix,
    Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.neg_apply, Matrix.smul_apply, lowering,
    Matrix.of_apply]
  split_ifs with heq
  · rw [← heq, Nat.cast_add, Nat.cast_one]
    ring
  · simp

/-- The underlying linear map determined by the raising, lowering, and coroot matrices. -/
def matrixAction : sl (Fin 2) R →ₗ[R] Matrix (Fin (n + 1)) (Fin (n + 1)) R where
  toFun x := x.val 0 1 • raising R n + x.val 1 0 • lowering R n + x.val 0 0 • weightMatrix R n
  map_add' x y := by
    change (x.val 0 1 + y.val 0 1) • raising R n + (x.val 1 0 + y.val 1 0) • lowering R n +
      (x.val 0 0 + y.val 0 0) • weightMatrix R n = _
    simp only [add_smul]
    abel
  map_smul' r x := by
    change (r * x.val 0 1) • raising R n + (r * x.val 1 0) • lowering R n +
      (r * x.val 0 0) • weightMatrix R n = _
    simp only [← smul_smul, smul_add, RingHom.id_apply]

@[simp] theorem matrixAction_e : matrixAction R n (e R) = raising R n := by
  simp [matrixAction, e]

@[simp] theorem matrixAction_f : matrixAction R n (f R) = lowering R n := by
  simp [matrixAction, f]

@[simp] theorem matrixAction_h : matrixAction R n (h R) = weightMatrix R n := by
  simp [matrixAction, h]

/-- The highest-weight n Lie module as matrices in the divided-power basis. -/
def highestWeight : LieMatrixRep R (sl (Fin 2) R) (n + 1) where
  toLinearMap := matrixAction R n
  map_lie' {x y} := by
    apply map_lie_of_basis (basis R) (matrixAction R n) _ x y
    intro i j
    fin_cases i <;> fin_cases j
    all_goals
      simp [lie_raising_lowering, lie_weight_raising, lie_weight_lowering,
        show ⁅f R, e R⁆ = -h R by rw [← lie_skew, lie_e_f],
        show ⁅e R, h R⁆ = -((2 : R) • e R) by rw [← lie_skew, lie_h_e],
        show ⁅f R, h R⁆ = (2 : R) • f R by rw [← lie_skew, lie_h_f, neg_neg],
        show ⁅lowering R n, raising R n⁆ = -weightMatrix R n by rw [← lie_skew, lie_raising_lowering],
        show ⁅raising R n, weightMatrix R n⁆ = -((2 : R) • raising R n) by
          rw [← lie_skew, lie_weight_raising],
        show ⁅lowering R n, weightMatrix R n⁆ = (2 : R) • lowering R n by
          rw [← lie_skew, lie_weight_lowering, neg_neg]]

@[simp] theorem highestWeight_e : highestWeight R n (e R) = raising R n := matrixAction_e R n
@[simp] theorem highestWeight_f : highestWeight R n (f R) = lowering R n := matrixAction_f R n
@[simp] theorem highestWeight_h : highestWeight R n (h R) = weightMatrix R n := matrixAction_h R n

end Matrices

/-- The Lie module of highest weight n, with divided-power column coordinates. -/
def V (R : Type*) (n : ℕ) := Fin (n + 1) → R

section Module

variable (R : Type*) [CommRing R] (n : ℕ)

instance : AddCommGroup (V R n) := inferInstanceAs (AddCommGroup (Fin (n + 1) → R))
instance : Module R (V R n) := inferInstanceAs (Module R (Fin (n + 1) → R))
instance [Nontrivial R] : Nontrivial (V R n) := inferInstanceAs (Nontrivial (Fin (n + 1) → R))

instance : LieRingModule (sl (Fin 2) R) (V R n) := (highestWeight R n).toLieRingModule
instance : LieModule R (sl (Fin 2) R) (V R n) := (highestWeight R n).toLieModule

/-- The ordered divided-power basis of the highest-weight module. -/
noncomputable def dividedPowerBasis : Module.Basis (Fin (n + 1)) R (V R n) :=
  Pi.basisFun R (Fin (n + 1))

@[simp] theorem dividedPowerBasis_apply (i : Fin (n + 1)) :
    dividedPowerBasis R n i = (Pi.single i 1 : V R n) := Pi.basisFun_apply R (Fin (n + 1)) i

theorem lie_apply (x : sl (Fin 2) R) (v : V R n) :
    ⁅x, v⁆ = highestWeight R n x *ᵥ v := rfl

@[simp] theorem lie_e_basis_zero : ⁅e R, dividedPowerBasis R n 0⁆ = 0 := by
  rw [lie_apply, highestWeight_e, dividedPowerBasis_apply, Matrix.mulVec_single_one]
  change (fun i => raising R n i 0) = fun _ => 0
  funext i
  simp [raising]

theorem lie_e_basis_succ (j : Fin n) :
    ⁅e R, dividedPowerBasis R n j.succ⁆ = ((n : R) - j.val) • dividedPowerBasis R n j.castSucc := by
  rw [lie_apply, highestWeight_e, dividedPowerBasis_apply, Matrix.mulVec_single_one,
    dividedPowerBasis_apply]
  change (fun i => raising R n i j.succ) = ((n : R) - j.val) • Pi.single j.castSucc 1
  funext i
  change raising R n i j.succ = ((n : R) - j.val) * (Pi.single j.castSucc 1 : Fin (n + 1) → R) i
  by_cases hi : i = j.castSucc
  · subst i
    simp [raising]
  · have hn : i.val ≠ j.val := fun h => hi (Fin.ext h)
    simp [raising, Ne.symm hi, hn]

@[simp] theorem lie_f_basis_last : ⁅f R, dividedPowerBasis R n (Fin.last n)⁆ = 0 := by
  rw [lie_apply, highestWeight_f, dividedPowerBasis_apply, Matrix.mulVec_single_one]
  change (fun i => lowering R n i (Fin.last n)) = fun _ => 0
  funext i
  have hi : n + 1 ≠ i.val := Nat.ne_of_gt i.isLt
  simp [lowering, hi]

theorem lie_f_basis_castSucc (j : Fin n) :
    ⁅f R, dividedPowerBasis R n j.castSucc⁆ = ((j.val : R) + 1) • dividedPowerBasis R n j.succ := by
  rw [lie_apply, highestWeight_f, dividedPowerBasis_apply, Matrix.mulVec_single_one,
    dividedPowerBasis_apply]
  change (fun i => lowering R n i j.castSucc) = ((j.val : R) + 1) • Pi.single j.succ 1
  funext i
  change lowering R n i j.castSucc = ((j.val : R) + 1) * (Pi.single j.succ 1 : Fin (n + 1) → R) i
  by_cases hi : i = j.succ
  · subst i
    simp [lowering, Nat.cast_add]
  · have hn : j.val + 1 ≠ i.val := fun h => hi (Fin.ext h.symm)
    simp [lowering, Ne.symm hi, hn]

theorem lie_h_basis (j : Fin (n + 1)) :
    ⁅h R, dividedPowerBasis R n j⁆ = ((n : R) - 2 * j.val) • dividedPowerBasis R n j := by
  rw [lie_apply, highestWeight_h, dividedPowerBasis_apply, weightMatrix, Matrix.diagonal_mulVec_single]
  funext i
  change (Pi.single j (((n : R) - 2 * j.val) * 1) : Fin (n + 1) → R) i =
    ((n : R) - 2 * j.val) * (Pi.single j 1 : Fin (n + 1) → R) i
  by_cases hi : j = i <;> simp [hi]

end Module

end OpenTanuki.RepresentationTheory.Sl2
