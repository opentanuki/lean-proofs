import Catalogue.CayleyDicksonAlgebras

/-! Checks of the Cayley-Dickson definitions against the records O000006, M000013, M000606,
M000607, M000608, M000609, M000610, and M000611. The expected values come from the doubling rule
`(a, b)(c, d) := (ac - d̄b, da + bc̄)` of the record, evaluated outside Lean on nested pairs of
integers: the structure constants of `A_3`, entries of `A_5`, and the maps at sample points of
`A_3` and `A_4`. -/

namespace Catalogue.Tests.CayleyDicksonAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- Evaluating the squaring polynomials at `v` gives the coordinates of `vv`, computed from the
structure constants. -/
theorem eval_squaring (n : ℕ) (v : Fin (2 ^ n) → ℤ) (k : Fin (2 ^ n)) :
    eval v (cayleyDicksonSquaring n ℤ k) = (Tensor.cayleyDickson ℤ n).eval v v k := by
  have hT : bilinearTensor (CayleyDicksonAlgebras.basis n ℤ) (CayleyDicksonAlgebras.basis n ℤ)
      (CayleyDicksonAlgebras.basis n ℤ) (LinearMap.mul ℤ (CayleyDicksonAlgebras n ℤ)) =
      Tensor.cayleyDickson ℤ n :=
    StructAlg.structureTensor_basis
  simp only [cayleyDicksonSquaring, diagonalPolynomial, map_sum, map_mul, eval_C, eval_X,
    Tensor.eval]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (· * v i * v j) (congrFun (congrFun (congrFun hT i) j) k)

/-- The element of `A_n` with coordinates `v`. -/
def cd {R : Type*} [CommRing R] (n : ℕ) (v : Fin (2 ^ n) → R) : CayleyDicksonAlgebras n R := v

/-! The structure constants of `A_3` and entries of `A_5`. -/

example : Tensor.cayleyDickson ℤ 3 = fun a b c =>
    (![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 1, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0]], ![![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0]]] :
      Fin 8 → Fin 8 → Fin 8 → ℤ) a b c := by
  decide

example : Tensor.cayleyDickson ℤ 5 3 5 6 = -1 := by decide

example : Tensor.cayleyDickson ℤ 5 9 22 31 = -1 := by decide

example : Tensor.cayleyDickson ℤ 5 17 30 15 = -1 := by decide

example : Tensor.cayleyDickson ℤ 5 31 31 0 = -1 := by decide

example : Tensor.cayleyDickson ℤ 5 12 25 21 = -1 := by decide

/-! The identity `e_0` of `A_5` and the structure tensor of `A_2`. -/

example (x : CayleyDicksonAlgebras 5 ℤ) : CayleyDicksonAlgebras.basis 5 ℤ 0 * x = x :=
  CayleyDicksonAlgebras.basis_zero_mul 5 x

example (R : Type*) [CommRing R] :
    structureTensor (Quaternions.basis R) = Tensor.cayleyDickson R 2 :=
  CayleyDicksonAlgebras.structureTensor_quaternions R

/-! The maps at sample points of `A_3`. -/

/-- A sample element of `A_3`. -/
def x3 : CayleyDicksonAlgebras 3 ℤ := ![-2, -1, 0, 2, 3, -1, 1, 2]

/-- A sample element of `A_3`. -/
def y3 : CayleyDicksonAlgebras 3 ℤ := ![-3, 0, 3, -1, 2, -2, 1, -3]

/-- A sample element of `A_3`. -/
def z3 : CayleyDicksonAlgebras 3 ℤ := ![0, 1, 2, -1, 0, 1, 2, -1]

/-- The coordinates of `x3`. -/
def v3 : Fin (2 ^ 3) → ℤ := ![-2, -1, 0, 2, 3, -1, 1, 2]

example : (fun k => eval v3 (cayleyDicksonSquaring 3 ℤ k)) =
    ![-16, 4, 0, -8, -12, 4, -4, -8] := by
  funext k
  rw [eval_squaring]
  revert k
  decide

example : (fun k => cayleyDicksonMultiplication 3 ℤ x3 x3 k) =
    ![-16, 4, 0, -8, -12, 4, -4, -8] := by
  decide

example : (fun k => cayleyDicksonCommutator 3 ℤ x3 y3 k) =
    ![0, -10, 14, -34, 10, 14, -2, 22] := by
  decide

example : (fun k => cayleyDicksonAssociator 3 ℤ x3 y3 z3 k) =
    ![0, 86, -36, -42, 12, -58, 16, 30] := by
  decide

example : (fun k => cayleyDicksonConjugation 3 ℤ x3 k) =
    ![-2, 1, 0, -2, -3, 1, -1, -2] := by
  funext k
  rw [CayleyDicksonAlgebras.conjugation_apply]
  revert k
  decide

example : eval v3 (cayleyDicksonNorm 3 ℤ 0) = 24 := by
  simp only [cayleyDicksonNorm, map_sum, map_pow, eval_X]
  decide

/-! The maps at sample points of `A_4`. -/

/-- A sample element of `A_4`. -/
def x4 : CayleyDicksonAlgebras 4 ℤ := ![-2, -1, 0, 2, 3, -1, 1, 2, 3, 5, 1, 2, 4, 5, 6, 3]

/-- A sample element of `A_4`. -/
def y4 : CayleyDicksonAlgebras 4 ℤ := ![-3, 0, 3, -1, 2, -2, 1, -3, 0, 3, -1, 2, -2, 1, -3, 0]

/-- A sample element of `A_4`. -/
def z4 : CayleyDicksonAlgebras 4 ℤ := ![0, 1, 2, -1, 0, 1, 2, -1, 0, 1, 2, -1, 0, 1, 2, -1]

/-- The coordinates of `x4`. -/
def v4 : Fin (2 ^ 4) → ℤ := ![-2, -1, 0, 2, 3, -1, 1, 2, 3, 5, 1, 2, 4, 5, 6, 3]

example : (fun k => eval v4 (cayleyDicksonSquaring 4 ℤ k)) =
    ![-141, 4, 0, -8, -12, 4, -4, -8, -12, -20, -4, -8, -16, -20, -24, -12] := by
  funext k
  rw [eval_squaring]
  revert k
  decide

example : (fun k => cayleyDicksonMultiplication 4 ℤ x4 x4 k) =
    ![-141, 4, 0, -8, -12, 4, -4, -8, -12, -20, -4, -8, -16, -20, -24, -12] := by
  decide

example : (fun k => cayleyDicksonCommutator 4 ℤ x4 y4 k) =
    ![0, -10, 22, -60, -28, 106, -22, -32, 10, 14, 8, 40, -74, -14, 60, 68] := by
  decide +kernel

example : (fun k => cayleyDicksonAssociator 4 ℤ x4 y4 z4 k) =
    ![0, -118, -8, -330, -68, -374, -40, -46, -136, -148, 384, 136, 52, -164, 64, 236] := by
  decide +kernel

example : (fun k => cayleyDicksonConjugation 4 ℤ x4 k) =
    ![-2, 1, 0, -2, -3, 1, -1, -2, -3, -5, -1, -2, -4, -5, -6, -3] := by
  funext k
  rw [CayleyDicksonAlgebras.conjugation_apply]
  revert k
  decide

example : eval v4 (cayleyDicksonNorm 4 ℤ 0) = 149 := by
  simp only [cayleyDicksonNorm, map_sum, map_pow, eval_X]
  decide

/-! The norm is `x x̄`, and the inverse `N(x)⁻¹ x̄` of the generic element `x` over the rational
functions satisfies `x x⁻¹ = x⁻¹ x = e_0`, for every `n`. -/

example (n : ℕ) (R : Type*) [CommRing R] (x : Fin (2 ^ n) → R) :
    cd n x * cayleyDicksonConjugation n R (cd n x) =
      eval x (cayleyDicksonNorm n R 0) • CayleyDicksonAlgebras.basis n R ⟨0, Nat.two_pow_pos n⟩ := by
  refine (CayleyDicksonAlgebras.mul_conjugation n (cd n x)).trans (congrArg (· • _) ?_)
  simp only [cayleyDicksonNorm, map_sum, map_pow, MvPolynomial.eval_X (f := x)]
  rfl

open StraightLine.Division (vars RatFun) in
/-- The inverse of the generic element is `N(x)⁻¹ x̄`. -/
theorem inverse_eq (n : ℕ) (F : Type*) [Field F] :
    cd n (cayleyDicksonInverse n F) =
      (∑ i, vars (2 ^ n) F i ^ 2)⁻¹ •
        cayleyDicksonConjugation n _ (cd n (vars (2 ^ n) F)) := by
  refine StructAlg.ext fun k => ?_
  rw [StructAlg.smul_apply, CayleyDicksonAlgebras.conjugation_apply]
  simp only [cd, cayleyDicksonInverse]
  split_ifs <;> ring

open StraightLine.Division (vars RatFun) in
/-- The norm of the generic element is nonzero. -/
theorem norm_ne_zero (n : ℕ) (F : Type*) [Field F] : ∑ i, vars (2 ^ n) F i ^ 2 ≠ 0 := by
  intro h
  have h' : (∑ i, X i ^ 2 : MvPolynomial (Fin (2 ^ n)) F) = 0 := by
    apply IsFractionRing.injective (MvPolynomial (Fin (2 ^ n)) F) (RatFun (2 ^ n) F)
    simpa [StraightLine.Division.vars] using h
  have := congrArg (eval (Pi.single (⟨0, Nat.two_pow_pos n⟩ : Fin (2 ^ n)) (1 : F))) h'
  simp [Pi.single_apply] at this

open StraightLine.Division (vars RatFun) in
example (n : ℕ) (F : Type*) [Field F] :
    cd n (vars (2 ^ n) F) *
        cd n (cayleyDicksonInverse n F) =
      CayleyDicksonAlgebras.basis n _ ⟨0, Nat.two_pow_pos n⟩ := by
  rw [inverse_eq, mul_smul_comm, CayleyDicksonAlgebras.mul_conjugation, smul_smul]
  exact (congrArg (· • CayleyDicksonAlgebras.basis n (RatFun (2 ^ n) F) ⟨0, Nat.two_pow_pos n⟩)
    (inv_mul_cancel₀ (norm_ne_zero n F))).trans (one_smul _ _)

open StraightLine.Division (vars RatFun) in
example (n : ℕ) (F : Type*) [Field F] :
    cd n (cayleyDicksonInverse n F) *
        cd n (vars (2 ^ n) F) =
      CayleyDicksonAlgebras.basis n _ ⟨0, Nat.two_pow_pos n⟩ := by
  rw [inverse_eq, smul_mul_assoc, CayleyDicksonAlgebras.conjugation_mul, smul_smul]
  exact (congrArg (· • CayleyDicksonAlgebras.basis n (RatFun (2 ^ n) F) ⟨0, Nat.two_pow_pos n⟩)
    (inv_mul_cancel₀ (norm_ne_zero n F))).trans (one_smul _ _)

end Catalogue.Tests.CayleyDicksonAlgebras
