import Catalogue.Support.HopfQuiverLocal

/-! The truncated Dirichlet convolution algebras and their maps: O000115 (Truncated Dirichlet
convolution algebras), M000315 (Truncated Dirichlet convolution), M000668 (Truncated Dirichlet
convolution squaring), and M000044 (Truncated Dirichlet convolution inverse).

The algebra `D_n(R)` has the basis `e_1, …, e_n`, where `e_a` has the index `a - 1`, and the
product `e_a e_b := e_{ab}` when `ab ≤ n` and `0` otherwise. Its structure tensor is the tensor of
this partial product of the integers up to `n`, which is associative with identity `e_1`, so
`D_n(R)` is an associative unital `R`-algebra. The inverse is defined over a field by the record's
recurrence, as rational functions of the coordinates. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module HopfQuiverLocal

/-- The structure constants of `D_n(R)` in the basis `e_1, …, e_n`, where `e_a` has the index
`a - 1`: `e_a e_b := e_{ab}` when `ab ≤ n`, and `0` otherwise. -/
def TruncatedDirichletConvolutionAlgebras.tensor (n : ℕ) (R : Type*) [CommRing R] :
    Tensor n n n R :=
  fun a b c => if ((a : ℕ) + 1) * ((b : ℕ) + 1) = (c : ℕ) + 1 then 1 else 0

/-- The truncated Dirichlet convolution algebra `D_n(R)`: the free `R`-module with basis
`e_1, …, e_n` and the product `e_a e_b := e_{ab}` when `ab ≤ n` and `0` otherwise, so that the
product of two arithmetic functions on `{1, …, n}` is their Dirichlet convolution truncated to
the integers up to `n`. -/
abbrev TruncatedDirichletConvolutionAlgebras (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (TruncatedDirichletConvolutionAlgebras.tensor n R)

/-- The basis `e_1, …, e_n` of `D_n(R)`, in which `e_a` has the index `a - 1`. -/
noncomputable def TruncatedDirichletConvolutionAlgebras.basis (n : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin n) R (TruncatedDirichletConvolutionAlgebras n R) :=
  StructAlg.basis

namespace TruncatedDirichletConvolutionAlgebras

variable {n : ℕ} {R : Type*} [CommRing R]

/-- The coordinates of the identity `e_1`: `1` at the index `0` and `0` elsewhere. -/
def one (n : ℕ) (R : Type*) [CommRing R] : Fin n → R :=
  fun a => if (a : ℕ) = 0 then 1 else 0

theorem tensor_eq : tensor n R =
    relTensor (fun a b c : Fin n => ((a : ℕ) + 1) * ((b : ℕ) + 1) = (c : ℕ) + 1)
      (fun _ _ => 1) := rfl

/-- The structure constants satisfy the associativity equations. -/
theorem tensor_assoc : IsAssoc (tensor n R) := by
  rw [tensor_eq]
  refine relTensor_assoc _ _ (fun a b k k' h h' => Fin.ext (by omega)) (fun a b c l => ?_)
    (fun _ _ _ _ _ _ _ _ _ _ => rfl)
  have key : ∀ a b c l : Fin n, (∃ m : Fin n, ((a : ℕ) + 1) * ((b : ℕ) + 1) = (m : ℕ) + 1 ∧
      ((m : ℕ) + 1) * ((c : ℕ) + 1) = (l : ℕ) + 1) →
      ((a : ℕ) + 1) * ((b : ℕ) + 1) * ((c : ℕ) + 1) = (l : ℕ) + 1 := by
    rintro a b c l ⟨m, h1, h2⟩
    rw [h1, h2]
  constructor
  · intro h
    have h3 := key a b c l h
    have hpos : 1 ≤ ((b : ℕ) + 1) * ((c : ℕ) + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hle : ((b : ℕ) + 1) * ((c : ℕ) + 1) ≤ (l : ℕ) + 1 := by
      rw [← h3, mul_assoc]
      exact Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
    refine ⟨⟨((b : ℕ) + 1) * ((c : ℕ) + 1) - 1, by omega⟩, by simp only; omega, ?_⟩
    simp only
    rw [Nat.sub_add_cancel hpos, ← h3, mul_assoc]
  · rintro ⟨m, h1, h2⟩
    have h3 : ((a : ℕ) + 1) * ((b : ℕ) + 1) * ((c : ℕ) + 1) = (l : ℕ) + 1 := by
      rw [mul_assoc, h1, h2]
    have hpos : 1 ≤ ((a : ℕ) + 1) * ((b : ℕ) + 1) := Nat.one_le_iff_ne_zero.mpr (by positivity)
    have hle : ((a : ℕ) + 1) * ((b : ℕ) + 1) ≤ (l : ℕ) + 1 := by
      rw [← h3]
      exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
    refine ⟨⟨((a : ℕ) + 1) * ((b : ℕ) + 1) - 1, by omega⟩, by simp only; omega, ?_⟩
    simp only
    rw [Nat.sub_add_cancel hpos, h3]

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

/-- The coefficient `y_m` of the Dirichlet inverse of the arithmetic function `x`:
`y_1 := x_1⁻¹` and `y_m := -x_1⁻¹ ∑_{ab = m, a > 1} x_a y_b` for `m ≥ 2`. -/
noncomputable def inverseCoeff {K : Type*} [Field K] (x : ℕ → K) (m : ℕ) : K :=
  if m ≤ 1 then (x 1)⁻¹ else
    -(x 1)⁻¹ * ∑ a ∈ ((Nat.divisors m).filter (1 < ·)).attach, x a * inverseCoeff x (m / a)
decreasing_by
  have ha := (Finset.mem_filter.mp a.2).2
  exact Nat.div_lt_self (by omega) ha

end TruncatedDirichletConvolutionAlgebras

/-- `D_n(R)` is an associative ring with identity `e_1`. -/
noncomputable instance TruncatedDirichletConvolutionAlgebras.instRing (n : ℕ) (R : Type*)
    [CommRing R] : Ring (TruncatedDirichletConvolutionAlgebras n R) :=
  StructAlg.ring (show StructAlg _ _ from TruncatedDirichletConvolutionAlgebras.one n R)
    (StructAlg.mul_of_isLeftUnit TruncatedDirichletConvolutionAlgebras.one_isLeftUnit)
    (StructAlg.mul_of_isRightUnit TruncatedDirichletConvolutionAlgebras.one_isRightUnit)
    (StructAlg.mul_assoc_of_isAssoc TruncatedDirichletConvolutionAlgebras.tensor_assoc)

/-- `D_n(R)` is an associative unital `R`-algebra. -/
noncomputable instance TruncatedDirichletConvolutionAlgebras.instAlgebra (n : ℕ) (R : Type*)
    [CommRing R] : Algebra R (TruncatedDirichletConvolutionAlgebras n R) :=
  Algebra.ofModule smul_mul_assoc mul_smul_comm

/-- Truncated Dirichlet convolution, the multiplication `(x, y) ↦ x ∗ y` of `D_n(R)`, whose
coordinates are `z_m := ∑_{ab = m} x_a y_b` for `1 ≤ m ≤ n`. -/
noncomputable def truncatedDirichletConvolution (n : ℕ) (R : Type*) [CommRing R] :
    TruncatedDirichletConvolutionAlgebras n R →ₗ[R] TruncatedDirichletConvolutionAlgebras n R →ₗ[R]
      TruncatedDirichletConvolutionAlgebras n R :=
  LinearMap.mul R (TruncatedDirichletConvolutionAlgebras n R)

/-- Truncated Dirichlet convolution squaring `x ↦ x ∗ x`: the coordinates
`z_m := ∑_{ab = m} x_a x_b` of the square in the basis `e_1, …, e_n`, as polynomials in the
coordinates of `x`. -/
noncomputable def truncatedDirichletConvolutionSquaring (n : ℕ) (R : Type*) [CommRing R] :
    Fin n → MvPolynomial (Fin n) R :=
  diagonalPolynomial (TruncatedDirichletConvolutionAlgebras.basis n R)
    (TruncatedDirichletConvolutionAlgebras.basis n R)
    (LinearMap.mul R (TruncatedDirichletConvolutionAlgebras n R))

/-- The truncated Dirichlet inverse over a field `F`: the coordinates `y_1, …, y_n` of the inverse
of `x = ∑ x_a e_a`, as rational functions of `x_1, …, x_n`, given by the recurrence
`y_1 := x_1⁻¹` and `y_m := -x_1⁻¹ ∑_{ab = m, a > 1} x_a y_b` for `2 ≤ m ≤ n`. The coordinate
with index `m - 1` is `y_m`. -/
noncomputable def truncatedDirichletConvolutionInverse (n : ℕ) (F : Type*) [Field F] :
    Fin n → StraightLine.Division.RatFun n F :=
  fun m => TruncatedDirichletConvolutionAlgebras.inverseCoeff
    (fun a => if h : 1 ≤ a ∧ a ≤ n then StraightLine.Division.vars n F ⟨a - 1, by omega⟩ else 0)
    ((m : ℕ) + 1)

end Catalogue
