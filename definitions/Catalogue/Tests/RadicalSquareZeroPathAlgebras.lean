import Catalogue.RadicalSquareZeroPathAlgebras
import RadicalSquareZeroPathAlgebras.R004851.Main
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-! Checks of the radical-square-zero path algebra definitions against the records O000265,
M000515, M000816, and M000817. The structure tensor agrees, for every quiver, with the tensor
`RadicalSquareZeroPathAlgebras.R004851.pathTensor` of the proved results. The tables for the
directed two-cycle (arrows `0 → 1` and `1 → 0`) and the Kronecker quiver (two arrows `0 → 1`)
were computed outside Lean from the record's products `e_i e_i = e_i`, `e_{s(α)} α = α`, and
`α e_{t(α)} = α`; the squares and a commutator of the two-cycle follow from them. -/

namespace Catalogue.Tests.RadicalSquareZeroPathAlgebras

open Catalogue OpenTanuki MvPolynomial Module HopfQuiverLocal Catalogue.RadicalSquareZeroPathAlgebras

private instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩

/-! The structure tensor is the path tensor of the proved results, for every quiver. -/

example (F : Type*) [Field F] (v a : ℕ) (s t : Fin a → Fin v) :
    RadicalSquareZeroPathAlgebras.tensor v a s t F =
      _root_.RadicalSquareZeroPathAlgebras.R004851.pathTensor v a s t := by
  funext x y z
  refine Fin.addCases (fun i => ?_) (fun α => ?_) x <;>
    refine Fin.addCases (fun j => ?_) (fun β => ?_) y <;>
    refine Fin.addCases (fun k => ?_) (fun γ => ?_) z <;>
    simp [RadicalSquareZeroPathAlgebras.tensor, numbered, relTensor, IsProduct,
      _root_.RadicalSquareZeroPathAlgebras.R004851.pathTensor, Fin.ext_iff, eq_comm]
  all_goals omega

/-! The tables of the directed two-cycle and of the Kronecker quiver. -/

example : ∀ x y z : Fin 4, RadicalSquareZeroPathAlgebras.tensor 2 2 ![0, 1] ![1, 0] (ZMod 3) x y z =
    (![![![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1]], ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]]] : Fin 4 → Fin 4 → Fin 4 → ZMod 3) x y z := by
  decide

example : ∀ x y z : Fin 4, RadicalSquareZeroPathAlgebras.tensor 2 2 ![0, 0] ![1, 1] (ZMod 3) x y z =
    (![![![1, 0, 0, 0], ![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 0], ![0, 0, 0, 0]], ![![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0], ![0, 0, 0, 0]]] : Fin 4 → Fin 4 → Fin 4 → ZMod 3) x y z := by
  decide

/-! The identity is `e_0 + e_1`. -/

example (F : Type*) [Field F] :
    (1 : RadicalSquareZeroPathAlgebras 2 2 ![0, 1] ![1, 0] F) =
      RadicalSquareZeroPathAlgebras.basis 2 2 ![0, 1] ![1, 0] F 0 +
        RadicalSquareZeroPathAlgebras.basis 2 2 ![0, 1] ![1, 0] F 1 := by
  refine StructAlg.ext fun k => ?_
  rw [StructAlg.add_apply, RadicalSquareZeroPathAlgebras.basis, StructAlg.basis_apply, StructAlg.basis_apply]
  show RadicalSquareZeroPathAlgebras.one 2 2 F k = _
  fin_cases k <;> simp [RadicalSquareZeroPathAlgebras.one]

/-! Squaring for the two-cycle, with basis `e_0, e_1, α, β`: the coordinates of `x^2` are `x_0^2`,
`x_1^2`, `x_0 x_α + x_α x_1`, and `x_1 x_β + x_β x_0`. -/

example (F : Type*) [Field F] :
    radicalSquareZeroPathSquaring 2 2 ![0, 1] ![1, 0] F =
      ![X 0 ^ 2, X 1 ^ 2, X 0 * X 2 + X 2 * X 1, X 1 * X 3 + X 3 * X 0] := by
  funext o
  simp only [radicalSquareZeroPathSquaring, RadicalSquareZeroPathAlgebras.basis,
    diagonalPolynomial_structAlg, Fin.sum_univ_succ, Fin.sum_univ_zero]
  fin_cases o <;> simp (config := { decide := true }) [RadicalSquareZeroPathAlgebras.tensor, numbered,
    relTensor] <;> ring

/-! The commutator `[e_0, α] = α` for the arrow `α : 0 → 1` of the two-cycle. -/

example (F : Type*) [Field F] :
    radicalSquareZeroPathCommutator 2 2 ![0, 1] ![1, 0] F (RadicalSquareZeroPathAlgebras.basis 2 2 ![0, 1] ![1, 0] F 0)
      (RadicalSquareZeroPathAlgebras.basis 2 2 ![0, 1] ![1, 0] F 2) =
        RadicalSquareZeroPathAlgebras.basis 2 2 ![0, 1] ![1, 0] F 2 := by
  refine StructAlg.ext fun k => ?_
  rw [radicalSquareZeroPathCommutator, LinearMap.sub_apply, LinearMap.sub_apply,
    LinearMap.mul_apply', LinearMap.flip_apply, LinearMap.mul_apply', StructAlg.sub_apply,
    RadicalSquareZeroPathAlgebras.basis, StructAlg.basis_mul_basis_apply,
    StructAlg.basis_mul_basis_apply, StructAlg.basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [RadicalSquareZeroPathAlgebras.tensor, numbered,
    relTensor]

end Catalogue.Tests.RadicalSquareZeroPathAlgebras
