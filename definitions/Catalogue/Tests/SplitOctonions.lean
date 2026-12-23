import Catalogue.SplitOctonions

/-! Checks of the split octonion definitions against the records O000303, M001014, M001600,
M001601, and M001602. The expected values come from Zorn's product of the record, evaluated
outside Lean: the structure constants in the basis `e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2`, the
products in the justifications of the record, and the maps at sample points. The squaring is
compared with the record's formula `(a^2 + u ⬝ᵥ v, (a + b) u; (a + b) v, b^2 + u ⬝ᵥ v)`, and the norm
with `x x̄ = N(x) (e_1 + e_2)`. -/

namespace Catalogue.Tests.SplitOctonions

open Catalogue OpenTanuki MvPolynomial Module Matrix

/-! The structure constants. -/

example : SplitOctonions.tensor ℤ = fun a b c =>
    (![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]]] :
      Fin 8 → Fin 8 → Fin 8 → ℤ) a b c := by
  decide

/-! Products of basis elements: `e_1 u_1 = u_1`, `u_1 e_1 = 0`, `e_1 e_2 = 0`, `(e_1 u_1) u_2 = v_3`,
and `e_1 (u_1 u_2) = 0`. -/

/-- The basis element with index `i` over the integers. -/
def e (i : Fin 8) : SplitOctonions ℤ := Pi.single i 1

example : (fun k => splitOctonionMultiplication ℤ (e 0) (e 1) k) = fun k => e 1 k := by decide

example : (fun k => splitOctonionMultiplication ℤ (e 1) (e 0) k) = 0 := by decide

example : (fun k => splitOctonionMultiplication ℤ (e 0) (e 7) k) = 0 := by decide

example : (fun k => (e 0 * e 1 * e 2 : SplitOctonions ℤ) k) = fun k => e 6 k := by decide

example : (fun k => (e 0 * (e 1 * e 2) : SplitOctonions ℤ) k) = 0 := by decide

/-! The identity `e_1 + e_2`. -/

example (R : Type*) [CommRing R] (x : SplitOctonions R) :
    SplitOctonions.identity R * x = x ∧ x * SplitOctonions.identity R = x :=
  ⟨SplitOctonions.identity_mul x, SplitOctonions.mul_identity x⟩

/-! The maps at sample points. -/

/-- A sample element. -/
def x : SplitOctonions ℤ := ![2, -1, 3, 0, -2, 1, 4, -3]

/-- A sample element. -/
def y : SplitOctonions ℤ := ![-1, 2, 0, 3, 1, -2, 2, 1]

/-- A sample element. -/
def z : SplitOctonions ℤ := ![1, 0, -2, 1, 3, -1, 0, 2]

example : (fun k => splitOctonionMultiplication ℤ x y k) = ![-9, -7, -5, 3, 8, 8, -16, 5] := by decide

example : (fun k => (x * y - y * x : SplitOctonions ℤ) k) = ![-15, -12, -10, 9, 17, 14, -30, 15] := by decide

example : (fun k => (x * y * z - x * (y * z) : SplitOctonions ℤ) k) = ![-10, 24, 76, 29, 64, -10, -26, 10] := by
  decide

example : (fun k => splitOctonionConjugation ℤ x k) = ![-3, 1, -3, 0, 2, -1, -4, 2] := by decide

example : eval (![2, -1, 3, 0, -2, 1, 4, -3] : Fin 8 → ℤ) (splitOctonionNorm ℤ 0) = -11 := by
  simp [splitOctonionNorm]

/-! Squaring is the record's formula, as a polynomial identity. -/

example (R : Type*) [CommRing R] : splitOctonionSquaring R =
    ![X 0 ^ 2 + (X 1 * X 4 + X 2 * X 5 + X 3 * X 6), (X 0 + X 7) * X 1, (X 0 + X 7) * X 2,
      (X 0 + X 7) * X 3, (X 0 + X 7) * X 4, (X 0 + X 7) * X 5, (X 0 + X 7) * X 6,
      X 7 ^ 2 + (X 1 * X 4 + X 2 * X 5 + X 3 * X 6)] := by
  have hT : bilinearTensor (SplitOctonions.basis R) (SplitOctonions.basis R)
      (SplitOctonions.basis R) (LinearMap.mul R (SplitOctonions R)) = SplitOctonions.tensor R :=
    StructAlg.structureTensor_basis
  funext k
  have e : splitOctonionSquaring R k =
      ∑ i, ∑ j, C (SplitOctonions.tensor R i j k) * X i * X j := by
    simp only [splitOctonionSquaring, diagonalPolynomial]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      congrArg (fun c => C c * X i * X j) (congrFun (congrFun (congrFun hT i) j) k)
  rw [e]
  fin_cases k <;>
    simp [Fin.sum_univ_eight, SplitOctonions.tensor, Hypercomplex.tensorOfBilin,
      SplitOctonions.zornProduct, cross_apply, dotProduct, Fin.sum_univ_three, Pi.single_apply] <;>
    ring

/-! The norm: `x x̄ = x̄ x = N(x) (e_1 + e_2)` for every `x`. -/

/-- The split octonion with coordinates `v`. -/
def so {R : Type*} [CommRing R] (v : Fin 8 → R) : SplitOctonions R := v

example (R : Type*) [CommRing R] (x : Fin 8 → R) :
    so x * splitOctonionConjugation R (so x) =
      eval x (splitOctonionNorm R 0) • SplitOctonions.identity R ∧
    splitOctonionConjugation R (so x) * so x =
      eval x (splitOctonionNorm R 0) • SplitOctonions.identity R := by
  have hN : eval x (splitOctonionNorm R 0) = x 0 * x 7 - x 1 * x 4 - x 2 * x 5 - x 3 * x 6 := by
    simp [splitOctonionNorm]
  rw [hN]
  exact ⟨SplitOctonions.mul_conjugation (so x), SplitOctonions.conjugation_mul (so x)⟩

end Catalogue.Tests.SplitOctonions
