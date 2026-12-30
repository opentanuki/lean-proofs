import Catalogue.TruncatedUnitaryConvolutionAlgebras
import OpenTanuki.Complexity.StraightLine

/-! Squaring in the truncated unitary convolution algebra `D^*_4` takes five operations: with
`t := x_1 + x_1`, the coordinates of the square are `x_1 x_1`, `t x_2`, `t x_3`, and `t x_4`. -/

namespace TruncatedUnitaryConvolutionAlgebras.R020297
open OpenTanuki Catalogue MvPolynomial StraightLine

/-- The program: the square of `x_1`, the sum `t := x_1 + x_1`, and the products `t x_2`, `t x_3`,
`t x_4`. -/
def prog (R : Type) [CommRing R] : Program R 4 9 :=
  ((((Program.input.step (.mul 0 0)).step (.add 0 0)).step (.mul 5 1)).step (.mul 5 2)).step
    (.mul 5 3)

/-- The wires that hold the outputs. -/
def outs : Fin 4 → Fin 9 := ![4, 6, 7, 8]

theorem squaring_apply (R : Type) [CommRing R] (o : Fin 4) :
    truncatedUnitaryConvolutionSquaring 4 R o =
      ∑ i, ∑ j, C (TruncatedUnitaryConvolutionAlgebras.tensor 4 R i j o) * X i * X j := by
  simp only [truncatedUnitaryConvolutionSquaring, diagonalPolynomial]
  rw [show bilinearTensor (TruncatedUnitaryConvolutionAlgebras.basis 4 R)
      (TruncatedUnitaryConvolutionAlgebras.basis 4 R) (TruncatedUnitaryConvolutionAlgebras.basis 4 R)
      (LinearMap.mul R (TruncatedUnitaryConvolutionAlgebras 4 R)) =
      TruncatedUnitaryConvolutionAlgebras.tensor 4 R from StructAlg.structureTensor_basis]

theorem computes (R : Type) [CommRing R] :
    (prog R).Computes outs (truncatedUnitaryConvolutionSquaring 4 R) := by
  intro k
  rw [squaring_apply]
  fin_cases k <;>
    simp +decide [prog, outs, Program.run, Instr.eval, Fin.sum_univ_succ,
      TruncatedUnitaryConvolutionAlgebras.tensor, Fin.snoc, Fin.castPred, Fin.castLT] <;>
    ring

theorem cost (R : Type) [CommRing R] : (prog R).cost Costs.total = 5 := by
  rfl

theorem main (R : Type) [CommRing R] :
    OpenTanuki.StraightLine.totalComplexity (Catalogue.truncatedUnitaryConvolutionSquaring 4 R) ≤ 5 := by
  exact (complexity_le_cost (computes R)).trans (le_of_eq (cost R))

end TruncatedUnitaryConvolutionAlgebras.R020297