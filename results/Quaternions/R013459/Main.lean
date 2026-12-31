import Catalogue.Quaternions
import Catalogue.CayleyDicksonAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Complexity.StraightLine
import OpenTanuki.Catalogue.ProgramBuilder

/-! Squaring a quaternion `a + bi + cj + dk` takes eleven operations: the square is
`(a^2 - b^2 - c^2 - d^2) + 2ab i + 2ac j + 2ad k`, with four squares, three subtractions, the sum
`t := a + a`, and the three products `t b`, `t c`, `t d`. -/

namespace Quaternions.R013459
open OpenTanuki Catalogue MvPolynomial StraightLine

/-- The structure constants of the quaternions in the basis `1, i, j, k`. -/
def table : Fin 4 → Fin 4 → Fin 4 → ℤ :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, -1, 0]], ![![0, 0, 1, 0], ![0, 0, 0, -1], ![-1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, -1, 0, 0], ![-1, 0, 0, 0]]]

/-- The Cayley-Dickson tensor after two doublings is the cast of the table. -/
theorem cd_eq_table (R : Type) [CommRing R] :
    Tensor.cayleyDickson R 2 = fun i j o => ((table i j o : ℤ) : R) := by
  have h : ∀ i j o, Tensor.cayleyDickson ℤ 2 i j o = table i j o := by decide +kernel
  funext i j o
  rw [← h]
  simp only [Tensor.cayleyDickson]
  split_ifs <;> simp

theorem squaring_apply (R : Type) [CommRing R] (o : Fin 4) :
    quaternionSquaring R o =
      ∑ i, ∑ j, C (((table i j o : ℤ) : R)) * X i * X j := by
  simp only [quaternionSquaring, diagonalPolynomial]
  rw [show bilinearTensor (Quaternions.basis R) (Quaternions.basis R) (Quaternions.basis R)
      (LinearMap.mul R (Quaternions R)) = Tensor.cayleyDickson R 2 from
    CayleyDicksonAlgebras.structureTensor_quaternions R, cd_eq_table]

/-- The coordinates of the square of a quaternion. -/
theorem squaring_eq (R : Type) [CommRing R] :
    quaternionSquaring R = ![X 0 * X 0 - X 1 * X 1 - X 2 * X 2 - X 3 * X 3,
      (X 0 + X 0) * X 1, (X 0 + X 0) * X 2, (X 0 + X 0) * X 3] := by
  funext k
  rw [squaring_apply]
  fin_cases k <;> simp [Fin.sum_univ_succ, table] <;> ring

theorem main (R : Type) [CommRing R] :
    OpenTanuki.StraightLine.totalComplexity (Catalogue.quaternionSquaring R) ≤ 11 := by
  rw [squaring_eq]
  have h0 := Reaches.inputs (F := R) (n := 4) Costs.total
  have h1 := h0.mul (f := X 0) (g := X 0) (by simp) (by simp)
  have h2 := h1.mul (f := X 1) (g := X 1) (by simp) (by simp)
  have h3 := h2.mul (f := X 2) (g := X 2) (by simp) (by simp)
  have h4 := h3.mul (f := X 3) (g := X 3) (by simp) (by simp)
  have h5 := h4.sub (f := X 0 * X 0) (g := X 1 * X 1) (by simp) (by simp)
  have h6 := h5.sub (f := X 0 * X 0 - X 1 * X 1) (g := X 2 * X 2) (by simp) (by simp)
  have h7 := h6.sub (f := X 0 * X 0 - X 1 * X 1 - X 2 * X 2) (g := X 3 * X 3) (by simp) (by simp)
  have h8 := h7.add (f := X 0) (g := X 0) (by simp) (by simp)
  have h9 := h8.mul (f := X 0 + X 0) (g := X 1) (by simp) (by simp)
  have h10 := h9.mul (f := X 0 + X 0) (g := X 2) (by simp) (by simp)
  have h11 := h10.mul (f := X 0 + X 0) (g := X 3) (by simp) (by simp)
  refine Nat.sInf_le (h11.computableWithin fun k => ?_) |>.trans (le_of_eq (by rfl))
  fin_cases k <;> simp

end Quaternions.R013459