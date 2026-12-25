import Catalogue.Support.Hypercomplex
import Catalogue.Quaternions
import Catalogue.ComplexNumbers
import OpenTanuki.Standard.CayleyDickson

/-! The Cayley-Dickson algebras and their maps: O000006 (Cayley-Dickson algebras), M000013
(Cayley-Dickson multiplication), M000606 (Cayley-Dickson squaring), M000607 (Cayley-Dickson
commutator), M000608 (Cayley-Dickson associator), M000609 (Cayley-Dickson conjugation), M000610
(Cayley-Dickson norm), and M000611 (Cayley-Dickson inverse).

The algebra `A_n` over a commutative ring `R` is given by its structure constants in the basis
`e_0, …, e_{2^n - 1}`, the library's tensor `OpenTanuki.Tensor.cayleyDickson`:
`e_i e_j := s_n(i, j) e_{i ⊕ j}`, where `i ⊕ j` is the bitwise exclusive or and the sign
`s_n(i, j) := OpenTanuki.cdSign n i j` follows the doubling rule
`(a, b)(c, d) := (ac - d̄b, da + bc̄)` with `e_i ↦ (e_i, 0)` and `e_{2^m + i} ↦ (0, e_i)`. The basis
element `e_0` is a two-sided identity. For `n ≥ 3` the algebra is not associative over the integers,
so it has no `Ring` instance. For `n = 1` and `n = 2` its structure tensor is that of the complex
numbers in the basis `1, i` and of the quaternions in the basis `1, i, j, k`
(`structureTensor_complexNumbers`, `structureTensor_quaternions`). The conjugation negates the
coordinates of `e_1, …, e_{2^n - 1}`, and `x x̄ = x̄ x = N(x) e_0` with `N(x) := ∑ i, x_i^2`
(`mul_conjugation`, `conjugation_mul`).

A pure element `u_1 e_1 + ⋯ + u_{2^n - 1} e_{2^n - 1}` is given by its coordinates
`u : Fin (2^n - 1) → R`, in which `u i` is the coordinate of `e_{i + 1}`. The cross product
`u × v := Im(uv)` of two pure elements, `cayleyDicksonCrossProduct`, defines the cross products
of the octonions, the sedenions, and the trigintaduonions. Since every sign is `±1`
(`cdSign_mul_self`) and distinct imaginary basis elements anticommute, the imaginary part of the
commutator of two pure elements is twice their cross product (`imPart_commutator_ofPure`). -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- The Cayley-Dickson algebra `A_n` over a commutative ring `R`, obtained from `A_0 := R` by
`n` doublings `(a, b)(c, d) := (ac - d̄b, da + bc̄)`: the algebra with basis
`e_0, …, e_{2^n - 1}` and product `e_i e_j := s_n(i, j) e_{i ⊕ j}`. -/
abbrev CayleyDicksonAlgebras (n : ℕ) (R : Type*) [CommRing R] : Type _ :=
  StructAlg R (Tensor.cayleyDickson R n)

/-- The basis `e_0, …, e_{2^n - 1}` of `A_n`, where `e_i` and `e_{2^m + i}` of `A_{m+1}` are
the pairs `(e_i, 0)` and `(0, e_i)` of elements of `A_m`. -/
noncomputable def CayleyDicksonAlgebras.basis (n : ℕ) (R : Type*) [CommRing R] :
    Basis (Fin (2 ^ n)) R (CayleyDicksonAlgebras n R) :=
  StructAlg.basis

/-- Cayley-Dickson multiplication, the bilinear map `(x, y) ↦ xy` of `A_n`. -/
noncomputable def cayleyDicksonMultiplication (n : ℕ) (R : Type*) [CommRing R] :
    CayleyDicksonAlgebras n R →ₗ[R] CayleyDicksonAlgebras n R →ₗ[R] CayleyDicksonAlgebras n R :=
  LinearMap.mul R (CayleyDicksonAlgebras n R)

/-- Cayley-Dickson squaring `x ↦ xx`: the coordinates of `xx` in the basis `e_0, …, e_{2^n - 1}`
as polynomials in the coordinates of `x`. -/
noncomputable def cayleyDicksonSquaring (n : ℕ) (R : Type*) [CommRing R] :
    Fin (2 ^ n) → MvPolynomial (Fin (2 ^ n)) R :=
  diagonalPolynomial (CayleyDicksonAlgebras.basis n R) (CayleyDicksonAlgebras.basis n R)
    (LinearMap.mul R (CayleyDicksonAlgebras n R))

/-- The Cayley-Dickson commutator, the bilinear map `(x, y) ↦ xy - yx` of `A_n`. -/
noncomputable def cayleyDicksonCommutator (n : ℕ) (R : Type*) [CommRing R] :
    CayleyDicksonAlgebras n R →ₗ[R] CayleyDicksonAlgebras n R →ₗ[R] CayleyDicksonAlgebras n R :=
  LinearMap.mul R (CayleyDicksonAlgebras n R) - (LinearMap.mul R (CayleyDicksonAlgebras n R)).flip

/-- The Cayley-Dickson associator, the trilinear map `(x, y, z) ↦ (xy)z - x(yz)` of `A_n`. -/
noncomputable def cayleyDicksonAssociator (n : ℕ) (R : Type*) [CommRing R] :
    CayleyDicksonAlgebras n R →ₗ[R] CayleyDicksonAlgebras n R →ₗ[R]
      CayleyDicksonAlgebras n R →ₗ[R] CayleyDicksonAlgebras n R :=
  Hypercomplex.associatorMap R (CayleyDicksonAlgebras n R)

/-- Cayley-Dickson conjugation `x ↦ x̄ := x_0 e_0 - ∑_{i ≥ 1} x_i e_i`, which negates every
coordinate except that of `e_0`. -/
noncomputable def cayleyDicksonConjugation (n : ℕ) (R : Type*) [CommRing R] :
    CayleyDicksonAlgebras n R →ₗ[R] CayleyDicksonAlgebras n R :=
  Hypercomplex.diagonalMap (CayleyDicksonAlgebras.basis n R) fun i => if (i : ℕ) = 0 then 1 else -1

/-- The Cayley-Dickson norm `N(x) := x x̄ = ∑ i, x_i^2`, as a polynomial in the coordinates of
`x`. -/
noncomputable def cayleyDicksonNorm (n : ℕ) (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin (2 ^ n)) R :=
  fun _ => ∑ i, X i ^ 2

/-- The Cayley-Dickson inverse `x⁻¹ := N(x)⁻¹ x̄` with `N(x) := ∑ i, x_i^2`, as rational
functions of the coordinates of `x` over a field `F`. -/
noncomputable def cayleyDicksonInverse (n : ℕ) (F : Type*) [Field F] :
    Fin (2 ^ n) → StraightLine.Division.RatFun (2 ^ n) F :=
  let x := StraightLine.Division.vars (2 ^ n) F
  fun k => (if (k : ℕ) = 0 then x k else -x k) / ∑ i, x i ^ 2

/-! ### Pure elements and the cross product -/

/-- The pure element `u_1 e_1 + ⋯ + u_{2^n - 1} e_{2^n - 1}` of `A_n` with coordinates `u` in
`e_1, …, e_{2^n - 1}`, where `u i` is the coordinate of `e_{i + 1}`. -/
def CayleyDicksonAlgebras.ofPure (n : ℕ) (R : Type*) [CommRing R] :
    (Fin (2 ^ n - 1) → R) →ₗ[R] CayleyDicksonAlgebras n R where
  toFun u := fun k : Fin (2 ^ n) =>
    if h : (k : ℕ) = 0 then 0 else u ⟨k - 1, by have := k.isLt; omega⟩
  map_add' u v := StructAlg.ext fun k => by
    change (if h : (k : ℕ) = 0 then 0 else (u + v) _) =
      (if h : (k : ℕ) = 0 then 0 else u _) + (if h : (k : ℕ) = 0 then 0 else v _)
    split_ifs <;> simp
  map_smul' c u := StructAlg.ext fun k => by
    change (if h : (k : ℕ) = 0 then 0 else (c • u) _) = c * (if h : (k : ℕ) = 0 then 0 else u _)
    split_ifs <;> simp

/-- The imaginary part of an element of `A_n`, its coordinates in `e_1, …, e_{2^n - 1}`. -/
def CayleyDicksonAlgebras.imPart (n : ℕ) (R : Type*) [CommRing R] :
    CayleyDicksonAlgebras n R →ₗ[R] (Fin (2 ^ n - 1) → R) where
  toFun x := fun i => x ⟨i + 1, by have := i.isLt; omega⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The cross product `u × v := Im(uv)` of pure elements of `A_n` on their coordinates in
`e_1, …, e_{2^n - 1}`. -/
noncomputable def cayleyDicksonCrossProduct (n : ℕ) (R : Type*) [CommRing R] :
    (Fin (2 ^ n - 1) → R) →ₗ[R] (Fin (2 ^ n - 1) → R) →ₗ[R] (Fin (2 ^ n - 1) → R) :=
  ((LinearMap.mul R (CayleyDicksonAlgebras n R)).compl₁₂ (CayleyDicksonAlgebras.ofPure n R)
    (CayleyDicksonAlgebras.ofPure n R)).compr₂ (CayleyDicksonAlgebras.imPart n R)

/-! ### The signs `s_n(i, j)` -/

/-- Products with `e_0` on either side have the sign `1`. -/
theorem cdSign_zero : ∀ n : ℕ, (∀ j, cdSign n 0 j = 1) ∧ (∀ i, cdSign n i 0 = 1)
  | 0 => ⟨fun _ => rfl, fun _ => rfl⟩
  | n + 1 => by
    obtain ⟨hl, hr⟩ := cdSign_zero n
    refine ⟨fun j => ?_, fun i => ?_⟩
    · simp only [cdSign, ite_eq_left (Nat.two_pow_pos n)]
      split_ifs <;> simp [hl, hr]
    · simp only [cdSign, ite_eq_left (Nat.two_pow_pos n)]
      split_ifs <;> simp [hr]

/-- Every basis element other than `e_0` squares to `-e_0`. -/
theorem cdSign_self : ∀ (n i : ℕ), 0 < i → i < 2 ^ n → cdSign n i i = -1
  | 0, i, hi, hin => by simp at hin; omega
  | n + 1, i, hi, hin => by
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    by_cases hi' : i < 2 ^ n
    · simp only [cdSign, ite_eq_left hi']
      exact cdSign_self n i hi hi'
    · simp only [cdSign, ite_eq_right hi']
      by_cases h0 : i - 2 ^ n = 0
      · simp [h0, (cdSign_zero n).1]
      · rw [ite_eq_right h0, cdSign_self n (i - 2 ^ n) (Nat.pos_of_ne_zero h0) (by omega)]
        norm_num

/-- Distinct basis elements other than `e_0` anticommute. -/
theorem cdSign_anticomm : ∀ (n i j : ℕ), 0 < i → 0 < j → i ≠ j → i < 2 ^ n → j < 2 ^ n →
    cdSign n i j = -cdSign n j i
  | 0, i, _, hi, _, _, hin, _ => by simp at hin; omega
  | n + 1, i, j, hi, hj, hij, hin, hjn => by
    have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    have hl := (cdSign_zero n).1
    have hr := (cdSign_zero n).2
    by_cases hi' : i < 2 ^ n <;> by_cases hj' : j < 2 ^ n
    · simp only [cdSign, ite_eq_left hi', ite_eq_left hj']
      exact cdSign_anticomm n i j hi hj hij hi' hj'
    · simp only [cdSign, ite_eq_left hi', ite_eq_right hj', ite_eq_right hi.ne']
      ring
    · simp only [cdSign, ite_eq_right hi', ite_eq_left hj', ite_eq_right hj.ne']
      ring
    · simp only [cdSign, ite_eq_right hi', ite_eq_right hj']
      by_cases hi0 : i - 2 ^ n = 0 <;> by_cases hj0 : j - 2 ^ n = 0
      · omega
      · rw [ite_eq_left hi0, ite_eq_right hj0, hi0, hl, hr]
        ring
      · rw [ite_eq_right hi0, ite_eq_left hj0, hj0, hl, hr]
        ring
      · rw [ite_eq_right hi0, ite_eq_right hj0, cdSign_anticomm n (i - 2 ^ n) (j - 2 ^ n)
          (Nat.pos_of_ne_zero hi0) (Nat.pos_of_ne_zero hj0) (by omega) (by omega) (by omega)]
        ring

/-- Every sign is `1` or `-1`, so it squares to `1`. -/
theorem cdSign_mul_self : ∀ (n i j : ℕ), cdSign n i j * cdSign n i j = 1
  | 0, _, _ => rfl
  | n + 1, i, j => by
    have h₁ := cdSign_mul_self n i j
    have h₂ := cdSign_mul_self n (j - 2 ^ n) i
    have h₃ := cdSign_mul_self n (i - 2 ^ n) j
    have h₄ := cdSign_mul_self n (j - 2 ^ n) (i - 2 ^ n)
    simp only [cdSign]
    split_ifs <;> first | linear_combination h₁ | linear_combination h₂ |
      linear_combination h₃ | linear_combination h₄

/-! ### The identity and the norm -/

namespace CayleyDicksonAlgebras

/-- The basis element `e_0` is a left identity. -/
theorem basis_zero_mul (n : ℕ) {R : Type*} [CommRing R] (x : CayleyDicksonAlgebras n R) :
    basis n R ⟨0, Nat.two_pow_pos n⟩ * x = x :=
  StructAlg.basis_mul_of_tensor (fun j k => by
    simp [Tensor.cayleyDickson, (cdSign_zero n).1, Fin.ext_iff]) x

/-- The basis element `e_0` is a right identity. -/
theorem mul_basis_zero (n : ℕ) {R : Type*} [CommRing R] (x : CayleyDicksonAlgebras n R) :
    x * basis n R ⟨0, Nat.two_pow_pos n⟩ = x :=
  StructAlg.mul_basis_of_tensor (fun i k => by
    simp [Tensor.cayleyDickson, (cdSign_zero n).2, Fin.ext_iff]) x

/-- The product of two basis elements: `e_i e_j = s_n(i, j) e_{i ⊕ j}`. -/
theorem basis_mul_basis (n : ℕ) {R : Type*} [CommRing R] (i j : Fin (2 ^ n)) :
    basis n R i * basis n R j =
      (cdSign n i j : R) • basis n R ⟨(i : ℕ) ^^^ j, Nat.xor_lt_two_pow i.2 j.2⟩ := by
  refine StructAlg.ext fun k => ?_
  rw [basis, StructAlg.basis_mul_basis_apply, StructAlg.smul_apply, StructAlg.basis_apply]
  simp only [Tensor.cayleyDickson, Fin.ext_iff, mul_ite, mul_one, mul_zero]

/-- The coordinates of the conjugate: `x̄_i = x_i` for `i = 0` and `-x_i` otherwise. -/
theorem conjugation_apply (n : ℕ) {R : Type*} [CommRing R] (x : CayleyDicksonAlgebras n R)
    (i : Fin (2 ^ n)) :
    cayleyDicksonConjugation n R x i = if (i : ℕ) = 0 then x i else -x i := by
  rw [← StructAlg.basis_repr (cayleyDicksonConjugation n R x), cayleyDicksonConjugation,
    basis, Hypercomplex.diagonalMap_repr, StructAlg.basis_repr]
  split_ifs <;> ring

private theorem sign_sum (n : ℕ) {R : Type*} [CommRing R] (i j : Fin (2 ^ n)) (hij : i ≠ j) :
    (cdSign n i j : R) * (if (j : ℕ) = 0 then 1 else -1) +
      (cdSign n j i : R) * (if (i : ℕ) = 0 then 1 else -1) = 0 := by
  have hij' : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
  by_cases hi : (i : ℕ) = 0
  · have hj : (j : ℕ) ≠ 0 := by omega
    simp [hi, hj, (cdSign_zero n).1, (cdSign_zero n).2]
  · by_cases hj : (j : ℕ) = 0
    · simp [hi, hj, (cdSign_zero n).1, (cdSign_zero n).2]
    · rw [ite_eq_right hi, ite_eq_right hj, cdSign_anticomm n i j (Nat.pos_of_ne_zero hi)
        (Nat.pos_of_ne_zero hj) hij' i.2 j.2]
      push_cast
      ring

private theorem sign_sum' (n : ℕ) {R : Type*} [CommRing R] (i j : Fin (2 ^ n)) (hij : i ≠ j) :
    (cdSign n i j : R) * (if (i : ℕ) = 0 then 1 else -1) +
      (cdSign n j i : R) * (if (j : ℕ) = 0 then 1 else -1) = 0 := by
  have hij' : (i : ℕ) ≠ j := Fin.val_ne_of_ne hij
  by_cases hi : (i : ℕ) = 0
  · have hj : (j : ℕ) ≠ 0 := by omega
    simp [hi, hj, (cdSign_zero n).1, (cdSign_zero n).2]
  · by_cases hj : (j : ℕ) = 0
    · simp [hi, hj, (cdSign_zero n).1, (cdSign_zero n).2]
    · rw [ite_eq_right hi, ite_eq_right hj, cdSign_anticomm n i j (Nat.pos_of_ne_zero hi)
        (Nat.pos_of_ne_zero hj) hij' i.2 j.2]
      push_cast
      ring

private theorem sign_self (n : ℕ) {R : Type*} [CommRing R] (i : Fin (2 ^ n)) :
    (cdSign n i i : R) * (if (i : ℕ) = 0 then 1 else -1) = 1 := by
  by_cases hi : (i : ℕ) = 0
  · simp [hi, (cdSign_zero n).1]
  · rw [ite_eq_right hi, cdSign_self n i (Nat.pos_of_ne_zero hi) i.2]
    norm_num

/-- The product of an element with its conjugate is its norm: `x x̄ = (∑ i, x_i^2) e_0`. -/
theorem mul_conjugation (n : ℕ) {R : Type*} [CommRing R] (x : CayleyDicksonAlgebras n R) :
    x * cayleyDicksonConjugation n R x = (∑ i, x i ^ 2) • basis n R ⟨0, Nat.two_pow_pos n⟩ := by
  refine StructAlg.ext fun k => ?_
  rw [StructAlg.mul_apply, StructAlg.smul_apply, basis, StructAlg.basis_apply]
  simp only [conjugation_apply]
  have h := Hypercomplex.sum_mul_mul_of_antisymm
    (fun i j : Fin (2 ^ n) => Tensor.cayleyDickson R n i j k * (if (j : ℕ) = 0 then 1 else -1))
    x (fun i j hij => by
      simp only [Tensor.cayleyDickson, Nat.xor_comm (j : ℕ) i]
      by_cases hx : (i : ℕ) ^^^ j = k
      · simp only [hx, ite_true]
        exact sign_sum n (R := R) i j hij
      · simp only [hx, ite_false, zero_mul, add_zero])
  have e : ∀ i j : Fin (2 ^ n), Tensor.cayleyDickson R n i j k * x i *
      (if (j : ℕ) = 0 then x j else -x j) =
      Tensor.cayleyDickson R n i j k * (if (j : ℕ) = 0 then 1 else -1) * x i * x j := by
    intro i j
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e i j, h]
  by_cases hk : (k : ℕ) = 0
  · have hk' : (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) = k := Fin.ext hk.symm
    have hT : ∀ i : Fin (2 ^ n),
        Tensor.cayleyDickson R n i i k * (if (i : ℕ) = 0 then 1 else -1) = 1 := by
      intro i
      rw [Tensor.cayleyDickson, Nat.xor_self, ite_eq_left hk.symm]
      exact sign_self n i
    rw [ite_eq_left hk', mul_one]
    simp only [hT, one_mul]
  · have hk' : (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) ≠ k := fun h => hk (by rw [← h])
    have hT : ∀ i : Fin (2 ^ n), Tensor.cayleyDickson R n i i k = 0 := by
      intro i
      rw [Tensor.cayleyDickson, Nat.xor_self, ite_eq_right (Ne.symm hk)]
    rw [ite_eq_right hk', mul_zero]
    simp only [hT, zero_mul, Finset.sum_const_zero]

/-- The product of the conjugate of an element with the element is its norm:
`x̄ x = (∑ i, x_i^2) e_0`. -/
theorem conjugation_mul (n : ℕ) {R : Type*} [CommRing R] (x : CayleyDicksonAlgebras n R) :
    cayleyDicksonConjugation n R x * x = (∑ i, x i ^ 2) • basis n R ⟨0, Nat.two_pow_pos n⟩ := by
  refine StructAlg.ext fun k => ?_
  rw [StructAlg.mul_apply, StructAlg.smul_apply, basis, StructAlg.basis_apply]
  simp only [conjugation_apply]
  have h := Hypercomplex.sum_mul_mul_of_antisymm
    (fun i j : Fin (2 ^ n) => Tensor.cayleyDickson R n i j k * (if (i : ℕ) = 0 then 1 else -1))
    x (fun i j hij => by
      simp only [Tensor.cayleyDickson, Nat.xor_comm (j : ℕ) i]
      by_cases hx : (i : ℕ) ^^^ j = k
      · simp only [hx, ite_true]
        exact sign_sum' n (R := R) i j hij
      · simp only [hx, ite_false, zero_mul, add_zero])
  have e : ∀ i j : Fin (2 ^ n), Tensor.cayleyDickson R n i j k *
      (if (i : ℕ) = 0 then x i else -x i) * x j =
      Tensor.cayleyDickson R n i j k * (if (i : ℕ) = 0 then 1 else -1) * x i * x j := by
    intro i j
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => e i j, h]
  by_cases hk : (k : ℕ) = 0
  · have hk' : (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) = k := Fin.ext hk.symm
    have hT : ∀ i : Fin (2 ^ n),
        Tensor.cayleyDickson R n i i k * (if (i : ℕ) = 0 then 1 else -1) = 1 := by
      intro i
      rw [Tensor.cayleyDickson, Nat.xor_self, ite_eq_left hk.symm]
      exact sign_self n i
    rw [ite_eq_left hk', mul_one]
    simp only [hT, one_mul]
  · have hk' : (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) ≠ k := fun h => hk (by rw [← h])
    have hT : ∀ i : Fin (2 ^ n), Tensor.cayleyDickson R n i i k = 0 := by
      intro i
      rw [Tensor.cayleyDickson, Nat.xor_self, ite_eq_right (Ne.symm hk)]
    rw [ite_eq_right hk', mul_zero]
    simp only [hT, zero_mul, Finset.sum_const_zero]

/-! ### Pure elements and the cross product -/

/-- The pure element with coordinate `1` at `e_{i + 1}` and `0` elsewhere is the basis element
`e_{i + 1}`. -/
theorem ofPure_single (n : ℕ) {R : Type*} [CommRing R] (i : Fin (2 ^ n - 1)) :
    ofPure n R (Pi.single i 1) = basis n R ⟨i + 1, by have := i.isLt; omega⟩ := by
  refine StructAlg.ext fun k => ?_
  rw [basis, StructAlg.basis_apply]
  change (if h : (k : ℕ) = 0 then 0 else (Pi.single (M := fun _ => R) i 1) _) = _
  simp only [Fin.ext_iff]
  by_cases hk : (k : ℕ) = 0
  · rw [dite_eq_left hk, ite_eq_right (by omega)]
  · rw [dite_eq_right hk, Pi.single_apply]
    simp only [Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- The coordinate of the imaginary part of a basis element at `e_{i + 1}`: `1` for `e_{i + 1}`
and `0` for every other basis element, including `e_0`. -/
theorem imPart_basis (n : ℕ) {R : Type*} [CommRing R] (a : Fin (2 ^ n)) (i : Fin (2 ^ n - 1)) :
    imPart n R (basis n R a) i = if (a : ℕ) = i + 1 then 1 else 0 := by
  change (basis n R a) ⟨(i : ℕ) + 1, by have := i.isLt; omega⟩ = _
  rw [basis, StructAlg.basis_apply]
  simp only [Fin.ext_iff]

/-- The cross product of basis elements: `e_a × e_b = s_n(a, b) Im(e_{a ⊕ b})` with
`a := i + 1` and `b := j + 1`. -/
theorem crossProduct_single (n : ℕ) {R : Type*} [CommRing R] (i j : Fin (2 ^ n - 1)) :
    cayleyDicksonCrossProduct n R (Pi.single i 1) (Pi.single j 1) =
      (cdSign n (i + 1) (j + 1) : R) • imPart n R (basis n R
        ⟨((i : ℕ) + 1) ^^^ ((j : ℕ) + 1), Nat.xor_lt_two_pow (by have := i.isLt; omega)
          (by have := j.isLt; omega)⟩) := by
  rw [cayleyDicksonCrossProduct, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, ofPure_single,
    ofPure_single, LinearMap.mul_apply', basis_mul_basis, map_smul]

/-- The cross product of a basis element with itself vanishes: `e_a e_a = -e_0` is real. -/
theorem crossProduct_single_self (n : ℕ) {R : Type*} [CommRing R] (i : Fin (2 ^ n - 1)) :
    cayleyDicksonCrossProduct n R (Pi.single i 1) (Pi.single i 1) = 0 := by
  rw [crossProduct_single]
  funext k
  rw [Pi.smul_apply, imPart_basis]
  simp

/-- On pure elements the imaginary part of the commutator is twice the cross product:
`Im(uv - vu) = 2 Im(uv)`, since `Im(vu) = -Im(uv)`. -/
theorem imPart_commutator_ofPure (n : ℕ) {R : Type*} [CommRing R] :
    ((cayleyDicksonCommutator n R).compl₁₂ (ofPure n R) (ofPure n R)).compr₂ (imPart n R) =
      (2 : R) • cayleyDicksonCrossProduct n R := by
  refine LinearMap.ext_basis (Pi.basisFun R _) (Pi.basisFun R _) fun i j => ?_
  simp only [Pi.basisFun_apply, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearMap.smul_apply, cayleyDicksonCommutator, LinearMap.sub_apply, LinearMap.flip_apply,
    LinearMap.mul_apply', ofPure_single, map_sub]
  rw [basis_mul_basis, basis_mul_basis, crossProduct_single]
  simp only [map_smul]
  have hx : ((j : ℕ) + 1) ^^^ ((i : ℕ) + 1) = ((i : ℕ) + 1) ^^^ ((j : ℕ) + 1) := Nat.xor_comm _ _
  simp only [hx]
  by_cases hij : i = j
  · subst hij
    rw [sub_self]
    funext k
    simp [imPart_basis]
  · have hij' : (i : ℕ) + 1 ≠ j + 1 := fun h => hij (Fin.ext (by omega))
    rw [cdSign_anticomm n (i + 1) (j + 1) (by omega) (by omega) hij'
      (by have := i.isLt; omega) (by have := j.isLt; omega)]
    push_cast
    module

/-! ### The complex numbers and the quaternions -/

private theorem complex_root_sq (R : Type*) [CommRing R] :
    AdjoinRoot.root (Polynomial.X ^ 2 + 1 : Polynomial R) ^ 2 = -1 := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 + 1 : Polynomial R)
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_X_pow, Polynomial.eval₂_one] at h
  linear_combination h

/-- The structure tensor of the complex numbers in the basis `1, i` is that of `A_1`. -/
theorem structureTensor_complexNumbers (R : Type*) [CommRing R] :
    structureTensor (ComplexNumbers.basis R) = Tensor.cayleyDickson R 1 := by
  obtain ⟨h00, h01, h10, h11⟩ : ComplexNumbers.basis R 0 * ComplexNumbers.basis R 0 =
        ComplexNumbers.basis R 0 ∧
      ComplexNumbers.basis R 0 * ComplexNumbers.basis R 1 = ComplexNumbers.basis R 1 ∧
      ComplexNumbers.basis R 1 * ComplexNumbers.basis R 0 = ComplexNumbers.basis R 1 ∧
      ComplexNumbers.basis R 1 * ComplexNumbers.basis R 1 = -ComplexNumbers.basis R 0 := by
    simp [ComplexNumbers.basis, monicQuotientBasis_apply, ← pow_two, complex_root_sq]
  funext i j k
  rw [structureTensor_apply]
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, h00, h01, h10, h11,
    map_neg, Basis.repr_self, Finsupp.neg_apply, Finsupp.single_apply] <;> fin_cases k <;>
    simp [Tensor.cayleyDickson, cdSign]

/-- The structure tensor of the quaternions in the basis `1, i, j, k` is that of `A_2`. -/
theorem structureTensor_quaternions (R : Type*) [CommRing R] :
    structureTensor (Quaternions.basis R) = Tensor.cayleyDickson R 2 := by
  funext i j k
  rw [structureTensor_apply, Quaternions.basis, QuaternionAlgebra.coe_basisOneIJK_repr]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp [QuaternionAlgebra.basisOneIJK, Tensor.cayleyDickson, cdSign]

end CayleyDicksonAlgebras

end Catalogue
