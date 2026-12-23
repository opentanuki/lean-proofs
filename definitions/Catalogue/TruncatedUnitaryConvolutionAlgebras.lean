import Catalogue.Support.HopfQuiverLocal

/-! The truncated unitary convolution algebras and their maps: O000116 (Truncated unitary
convolution algebras), M000316 (Truncated unitary convolution), and M000669 (Truncated unitary
convolution squaring).

The algebra `D^*_n(R)` has the basis `e_1, …, e_n`, where `e_a` has the index `a - 1`, and the
product `e_a e_b := e_{ab}` when `a` and `b` are coprime and `ab ≤ n`, and `0` otherwise. Its
structure tensor is the tensor of this partial product, which is associative because both
bracketings of `e_a e_b e_c` require `a`, `b`, and `c` to be pairwise coprime, and `e_1` is its
identity, so `D^*_n(R)` is an associative unital `R`-algebra. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module HopfQuiverLocal

/-- The structure constants of `D^*_n(R)` in the basis `e_1, …, e_n`, where `e_a` has the index
`a - 1`: `e_a e_b := e_{ab}` when `gcd(a, b) = 1` and `ab ≤ n`, and `0` otherwise. -/
def TruncatedUnitaryConvolutionAlgebras.tensor (n : ℕ) (R : Type*) [CommRing R] :
    Tensor n n n R :=
  fun a b c => if Nat.Coprime ((a : ℕ) + 1) ((b : ℕ) + 1) ∧
    ((a : ℕ) + 1) * ((b : ℕ) + 1) = (c : ℕ) + 1 then 1 else 0

/-- The truncated unitary convolution algebra `D^*_n(R)`: the free `R`-module with basis
`e_1, …, e_n` and the product `e_a e_b := e_{ab}` when `a` and `b` are coprime and `ab ≤ n`, and
`0` otherwise, so that the product of two arithmetic functions on `{1, …, n}` is their unitary
convolution truncated to the integers up to `n`. -/
abbrev TruncatedUnitaryConvolutionAlgebras (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (TruncatedUnitaryConvolutionAlgebras.tensor n R)

/-- The basis `e_1, …, e_n` of `D^*_n(R)`, in which `e_a` has the index `a - 1`. -/
noncomputable def TruncatedUnitaryConvolutionAlgebras.basis (n : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin n) R (TruncatedUnitaryConvolutionAlgebras n R) :=
  StructAlg.basis

namespace TruncatedUnitaryConvolutionAlgebras

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The coordinates of the identity `e_1`: `1` at the index `0` and `0` elsewhere. -/
def one (n : ℕ) (R : Type*) [CommRing R] : Fin n → R :=
  fun a => if (a : ℕ) = 0 then 1 else 0

theorem tensor_eq : tensor n R =
    relTensor (fun a b c : Fin n => Nat.Coprime ((a : ℕ) + 1) ((b : ℕ) + 1) ∧
      ((a : ℕ) + 1) * ((b : ℕ) + 1) = (c : ℕ) + 1) (fun _ _ => 1) := rfl

/-- The structure constants satisfy the associativity equations. -/
theorem tensor_assoc : IsAssoc (tensor n R) := by
  rw [tensor_eq]
  refine relTensor_assoc _ _ (fun a b k k' h h' => Fin.ext (by omega)) (fun a b c l => ?_)
    (fun _ _ _ _ _ _ _ _ _ _ => rfl)
  constructor
  · rintro ⟨m, ⟨h1, h2⟩, h3, h4⟩
    rw [← h2, Nat.coprime_mul_iff_left] at h3
    have h5 : ((a : ℕ) + 1) * ((b : ℕ) + 1) * ((c : ℕ) + 1) = (l : ℕ) + 1 := by rw [h2, h4]
    have hpos : 1 ≤ ((b : ℕ) + 1) * ((c : ℕ) + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hle : ((b : ℕ) + 1) * ((c : ℕ) + 1) ≤ (l : ℕ) + 1 := by
      rw [← h5, mul_assoc]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    refine ⟨⟨((b : ℕ) + 1) * ((c : ℕ) + 1) - 1, by omega⟩, ⟨h3.2, by simp only; omega⟩, ?_, ?_⟩
    · simp only
      rw [Nat.sub_add_cancel hpos, Nat.coprime_mul_iff_right]
      exact ⟨h1, h3.1⟩
    · simp only
      rw [Nat.sub_add_cancel hpos, ← h5, mul_assoc]
  · rintro ⟨m, ⟨h1, h2⟩, h3, h4⟩
    rw [← h2, Nat.coprime_mul_iff_right] at h3
    have h5 : ((a : ℕ) + 1) * ((b : ℕ) + 1) * ((c : ℕ) + 1) = (l : ℕ) + 1 := by
      rw [mul_assoc, h2, h4]
    have hpos : 1 ≤ ((a : ℕ) + 1) * ((b : ℕ) + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hle : ((a : ℕ) + 1) * ((b : ℕ) + 1) ≤ (l : ℕ) + 1 := by
      rw [← h5]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    refine ⟨⟨((a : ℕ) + 1) * ((b : ℕ) + 1) - 1, by omega⟩, ⟨h3.1, by simp only; omega⟩, ?_, ?_⟩
    · simp only
      rw [Nat.sub_add_cancel hpos, Nat.coprime_mul_iff_left]
      exact ⟨h3.2, h1⟩
    · simp only
      rw [Nat.sub_add_cancel hpos, h5]

/-- The element `e_1` is a left identity. -/
theorem one_isLeftUnit : IsLeftUnit (tensor n R) (one n R) := by
  intro j k
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  rw [sum_eq_single ⟨0, hn⟩ (fun b _ hb => by
    have hb' : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
    simp [one, hb']) (by simp)]
  simp [one, tensor, Fin.ext_iff]

/-- The element `e_1` is a right identity. -/
theorem one_isRightUnit : IsRightUnit (tensor n R) (one n R) := by
  intro i k
  have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
  rw [sum_eq_single ⟨0, hn⟩ (fun b _ hb => by
    have hb' : (b : ℕ) ≠ 0 := fun h => hb (Fin.ext h)
    simp [one, hb']) (by simp)]
  simp [one, tensor, Fin.ext_iff]

end TruncatedUnitaryConvolutionAlgebras

/-- `D^*_n(R)` is an associative ring with identity `e_1`. -/
noncomputable instance TruncatedUnitaryConvolutionAlgebras.instRing (n : ℕ) (R : Type*)
    [CommRing R] : Ring (TruncatedUnitaryConvolutionAlgebras n R) :=
  StructAlg.ring (show StructAlg _ _ from TruncatedUnitaryConvolutionAlgebras.one n R)
    (StructAlg.mul_of_isLeftUnit TruncatedUnitaryConvolutionAlgebras.one_isLeftUnit)
    (StructAlg.mul_of_isRightUnit TruncatedUnitaryConvolutionAlgebras.one_isRightUnit)
    (StructAlg.mul_assoc_of_isAssoc TruncatedUnitaryConvolutionAlgebras.tensor_assoc)

/-- `D^*_n(R)` is an associative unital `R`-algebra. -/
noncomputable instance TruncatedUnitaryConvolutionAlgebras.instAlgebra (n : ℕ) (R : Type*)
    [CommRing R] : Algebra R (TruncatedUnitaryConvolutionAlgebras n R) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- Truncated unitary convolution, the multiplication of `D^*_n(R)`, whose coordinates are
`z_m := ∑_{ab = m, gcd(a, b) = 1} x_a y_b` for `1 ≤ m ≤ n`. -/
noncomputable def truncatedUnitaryConvolution (n : ℕ) (R : Type*) [CommRing R] :
    TruncatedUnitaryConvolutionAlgebras n R →ₗ[R] TruncatedUnitaryConvolutionAlgebras n R →ₗ[R]
      TruncatedUnitaryConvolutionAlgebras n R :=
  LinearMap.mul R (TruncatedUnitaryConvolutionAlgebras n R)

/-- Truncated unitary convolution squaring `x ↦ xx`: the coordinates
`z_m := ∑_{ab = m, gcd(a, b) = 1} x_a x_b` of the square in the basis `e_1, …, e_n`, as
polynomials in the coordinates of `x`. -/
noncomputable def truncatedUnitaryConvolutionSquaring (n : ℕ) (R : Type*) [CommRing R] :
    Fin n → MvPolynomial (Fin n) R :=
  diagonalPolynomial (TruncatedUnitaryConvolutionAlgebras.basis n R)
    (TruncatedUnitaryConvolutionAlgebras.basis n R)
    (LinearMap.mul R (TruncatedUnitaryConvolutionAlgebras n R))

end Catalogue
