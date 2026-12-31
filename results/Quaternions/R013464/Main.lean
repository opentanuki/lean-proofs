import Catalogue.Quaternions
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Complexity.StraightLine

/-! The squared norm `a^2 + b^2 + c^2 + d^2` of a quaternion takes seven operations: four squares
and three additions. -/

namespace Quaternions.R013464
open OpenTanuki Catalogue MvPolynomial StraightLine

/-- The program: the squares of the four coordinates, added one after another. -/
def prog (R : Type) [CommRing R] : Program R 4 11 :=
  ((((((Program.input.step (.mul 0 0)).step (.mul 1 1)).step (.add 4 5)).step (.mul 2 2)).step
    (.add 6 7)).step (.mul 3 3)).step (.add 8 9)

/-- The wire that holds the output. -/
def outs : Fin 1 → Fin 11 := ![10]

theorem computes (R : Type) [CommRing R] : (prog R).Computes outs (quaternionNorm R) := by
  intro k
  fin_cases k
  simp [prog, outs, Program.run, Instr.eval, quaternionNorm, Fin.snoc, Fin.castPred, Fin.castLT]
  ring

theorem cost (R : Type) [CommRing R] : (prog R).cost Costs.total = 7 := by
  rfl

theorem main (R : Type) [CommRing R] :
    OpenTanuki.StraightLine.totalComplexity (Catalogue.quaternionNorm R) ≤ 7 := by
  exact (complexity_le_cost (computes R)).trans (le_of_eq (cost R))

end Quaternions.R013464