import Catalogue.EvenExteriorAlgebras
import Catalogue.EvenCliffordAlgebras

/-! Checks of the even exterior algebra definitions against the records O000129, M000329, and
M000699, on `Λ^even(ℤ^4)`, with basis `1, e_{12}, e_{13}, e_{23}, e_{14}, e_{24}, e_{34}, e_{1234}`:
the full table of structure constants and the product and square of sample elements, computed
outside Lean from the record's formula `e_S e_T = (-1)^N(S, T) e_{S ∪ T}` for disjoint `S` and `T`,
and the agreement with the even Clifford algebra `Cl⁺_{0,0,4}`. -/

namespace Catalogue.Tests.EvenExteriorAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- A sample element `x` of `Λ^even(ℤ^4)`. -/
abbrev x : Fin 8 → ℤ := ![1, 2, -1, 3, 2, -2, 1, 1]

/-- A sample element `y` of `Λ^even(ℤ^4)`. -/
abbrev y : Fin 8 → ℤ := ![2, -1, 1, 0, 3, 1, 1, -1]

example : EvenExteriorAlgebras.tensor 4 ℤ = fun a b c =>
    (![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]] : Fin 8 → Fin 8 → Fin 8 → ℤ) a b c := by
  decide +kernel

example : EvenExteriorAlgebras.tensor 4 ℤ = EvenCliffordAlgebras.tensor 0 0 4 ℤ := by
  decide +kernel

example : StructAlg.equivFun ((1 : EvenExteriorAlgebras 4 ℤ) * StructAlg.equivFun.symm x) = x := by
  have h1 : (1 : EvenExteriorAlgebras 4 ℤ) = StructAlg.equivFun.symm (Pi.single 0 1) :=
    StructAlg.ext fun k => by
      rw [show (1 : EvenExteriorAlgebras 4 ℤ) = StructAlg.basis ⟨0, Nat.two_pow_pos _⟩ from rfl,
        StructAlg.basis_apply]
      simp [Pi.single_apply, eq_comm]
  rw [h1]
  decide +kernel

example : StructAlg.equivFun (evenExteriorProduct 4 ℤ (StructAlg.equivFun.symm x)
    (StructAlg.equivFun.symm y)) = ![2, 3, -1, 6, 7, -3, 3, 14] := by
  decide

example : ∀ k, eval x (evenExteriorAlgebraSquaring 4 ℤ k) = (![1, 4, -2, 6, 4, -4, 2, 14] : Fin 8 → ℤ) k := by
  have key : ∀ k : Fin 8, (StructAlg.equivFun.symm x * StructAlg.equivFun.symm x :
      EvenExteriorAlgebras 4 ℤ) k = (![1, 4, -2, 6, 4, -4, 2, 14] : Fin 8 → ℤ) k := by
    decide +kernel
  intro k
  exact (eval_diagonalPolynomial (EvenExteriorAlgebras.basis 4 ℤ) (EvenExteriorAlgebras.basis 4 ℤ) (LinearMap.mul ℤ _)
    (StructAlg.equivFun.symm x : EvenExteriorAlgebras 4 ℤ) k).trans (key k)

end Catalogue.Tests.EvenExteriorAlgebras
