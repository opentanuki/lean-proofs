import Catalogue.ExteriorAlgebras
import Catalogue.DegenerateCliffordAlgebras

/-! Checks of the exterior algebra definitions against the records O000126, M000326, and M000690,
on `Λ(ℤ^3)`: the full table of structure constants, the product and square of sample elements,
computed outside Lean from the record's formula `e_S e_T = (-1)^N(S, T) e_{S ∪ T}` for disjoint
`S` and `T`, and the agreement with the degenerate Clifford algebra `Cl_{0,0,3}`. -/

namespace Catalogue.Tests.ExteriorAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- A sample element `x` of `Λ(ℤ^3)`. -/
abbrev x : Fin 8 → ℤ := ![1, 2, -1, 3, 2, -2, 1, 1]

/-- A sample element `y` of `Λ(ℤ^3)`. -/
abbrev y : Fin 8 → ℤ := ![2, -1, 1, 0, 3, 1, 1, -1]

example : ExteriorAlgebras.tensor 3 ℤ = fun a b c =>
    (![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]] : Fin 8 → Fin 8 → Fin 8 → ℤ) a b c := by
  decide +kernel

example : ExteriorAlgebras.tensor 3 ℤ = DegenerateCliffordAlgebras.tensor 0 0 3 ℤ := by
  decide +kernel

example : StructAlg.equivFun ((1 : ExteriorAlgebras 3 ℤ) * StructAlg.equivFun.symm x) = x := by
  have h1 : (1 : ExteriorAlgebras 3 ℤ) = StructAlg.equivFun.symm (Pi.single 0 1) :=
    StructAlg.ext fun k => by
      rw [show (1 : ExteriorAlgebras 3 ℤ) = StructAlg.basis ⟨0, Nat.two_pow_pos _⟩ from rfl,
        StructAlg.basis_apply]
      simp [Pi.single_apply, eq_comm]
  rw [h1]
  decide +kernel

example : StructAlg.equivFun (exteriorProduct 3 ℤ (StructAlg.equivFun.symm x)
    (StructAlg.equivFun.symm y)) = ![2, 3, -1, 7, 7, 5, -2, 14] := by
  decide

example : ∀ k, eval x (exteriorAlgebraSquaring 3 ℤ k) = (![1, 4, -2, 6, 4, -4, 2, 14] : Fin 8 → ℤ) k := by
  have key : ∀ k : Fin 8, (StructAlg.equivFun.symm x * StructAlg.equivFun.symm x :
      ExteriorAlgebras 3 ℤ) k = (![1, 4, -2, 6, 4, -4, 2, 14] : Fin 8 → ℤ) k := by
    decide +kernel
  intro k
  exact (eval_diagonalPolynomial (ExteriorAlgebras.basis 3 ℤ) (ExteriorAlgebras.basis 3 ℤ) (LinearMap.mul ℤ _)
    (StructAlg.equivFun.symm x : ExteriorAlgebras 3 ℤ) k).trans (key k)

end Catalogue.Tests.ExteriorAlgebras
