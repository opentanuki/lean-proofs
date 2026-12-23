import Catalogue.CayleyDicksonLoopAlgebras

/-! Checks of the Cayley-Dickson loop algebra definitions against the records O000008, M000014,
M000612, M000613, and M000614. The expected values come from the products of the signed basis
elements of the Cayley-Dickson algebras over the integers, computed outside Lean from the
doubling rule, with the basis `[e_0], …, [e_{2^n - 1}], [-e_0], …, [-e_{2^n - 1}]`: the structure
constants of `R[Q_2]` and the maps at sample points of `R[Q_3]`. -/

namespace Catalogue.Tests.CayleyDicksonLoopAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- Evaluating the squaring polynomials at `v` gives the coordinates of `vv`, computed from the
structure constants. -/
theorem eval_squaring (n : ℕ) (v : Fin (2 ^ (n + 1)) → ℤ) (k : Fin (2 ^ (n + 1))) :
    eval v (cayleyDicksonLoopAlgebraSquaring n ℤ k) =
      (CayleyDicksonLoopAlgebras.tensor n ℤ).eval v v k := by
  have hT : bilinearTensor (CayleyDicksonLoopAlgebras.basis n ℤ)
      (CayleyDicksonLoopAlgebras.basis n ℤ) (CayleyDicksonLoopAlgebras.basis n ℤ)
      (LinearMap.mul ℤ (CayleyDicksonLoopAlgebras n ℤ)) = CayleyDicksonLoopAlgebras.tensor n ℤ :=
    StructAlg.structureTensor_basis
  simp only [cayleyDicksonLoopAlgebraSquaring, diagonalPolynomial, map_sum, map_mul, eval_C,
    eval_X, Tensor.eval]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (· * v i * v j) (congrFun (congrFun (congrFun hT i) j) k)

/-! The structure constants of `R[Q_2]`. -/

example : CayleyDicksonLoopAlgebras.tensor 2 ℤ = fun a b c =>
    (![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0]], ![![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0]]] :
      Fin 8 → Fin 8 → Fin 8 → ℤ) a b c := by
  decide

/-! The identity `[e_0]`. -/

example (n : ℕ) (R : Type*) [CommRing R] (x : CayleyDicksonLoopAlgebras n R) :
    CayleyDicksonLoopAlgebras.basis n R ⟨0, Nat.two_pow_pos (n + 1)⟩ * x = x ∧
      x * CayleyDicksonLoopAlgebras.basis n R ⟨0, Nat.two_pow_pos (n + 1)⟩ = x :=
  ⟨CayleyDicksonLoopAlgebras.basis_zero_mul n x, CayleyDicksonLoopAlgebras.mul_basis_zero n x⟩

/-! The maps at sample points of `R[Q_3]`. -/

/-- A sample element. -/
def x : CayleyDicksonLoopAlgebras 3 ℤ := ![-2, -1, 0, 2, 3, -1, 1, 2, 3, 5, 1, 2, 4, 5, 6, 3]

/-- A sample element. -/
def y : CayleyDicksonLoopAlgebras 3 ℤ := ![-3, 0, 3, -1, 2, -2, 1, -3, 0, 3, -1, 2, -2, 1, -3, 0]

/-- A sample element. -/
def z : CayleyDicksonLoopAlgebras 3 ℤ := ![-2, 3, 1, -1, -3, 2, 0, -2, 3, 1, -1, -3, 2, 0, -2, 3]

/-- The coordinates of `x`. -/
def v : Fin (2 ^ (3 + 1)) → ℤ := ![-2, -1, 0, 2, 3, -1, 1, 2, 3, 5, 1, 2, 4, 5, 6, 3]

example : (fun k => eval v (cayleyDicksonLoopAlgebraSquaring 3 ℤ k)) =
    ![49, 101, 91, 71, 55, 95, 75, 70, 124, 41, 81, 71, 45, 35, 25, 60] := by
  funext k
  exact (eval_squaring 3 v k).trans (by revert k; decide)

example : (fun k => cayleyDicksonLoopAlgebraMultiplication 3 ℤ x y k) =
    ![-7, 3, -10, -1, -19, -1, 11, 45, -11, -41, -6, -35, 11, 15, -17, -36] := by
  decide

example : (fun k => cayleyDicksonLoopAlgebraCommutator 3 ℤ x y k) =
    ![0, 11, 13, 19, -13, -49, 33, 63, 0, -11, -13, -19, 13, 49, -33, -63] := by
  decide +kernel

example : (fun k => cayleyDicksonLoopAlgebraAssociator 3 ℤ x y z k) =
    ![0, -28, 385, 462, 252, 98, -217, 28, 0, 28, -385, -462, -252, -98, 217, -28] := by
  decide +kernel

end Catalogue.Tests.CayleyDicksonLoopAlgebras
