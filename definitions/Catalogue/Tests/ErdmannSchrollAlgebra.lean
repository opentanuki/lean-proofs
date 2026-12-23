import Catalogue.ErdmannSchrollAlgebra

/-! Checks of the Erdmann-Schroll definitions against the records O000270, M000520, M000826, and
M000827: in the basis `e_1, e_2, α, β, ε, αβ, βα, αβα, βαβ, (αβ)^2, (βα)^2` (indices `0, …, 10`),
the basis paths of length at least two are the products of the arrows that name them, the
defining relations `εα = 0`, `βε = 0`, and `ε^2 = (αβ)^2` hold, as do the consequences
`(αβ)^2 α = 0` and `β(αβ)^2 = 0` stated in the record, and `e_1 + e_2` is the identity. The
coordinate of `(αβ)^2` in the square of `x` and the commutator `[α, β] = αβ - βα` follow from
these products. -/

namespace Catalogue.Tests.ErdmannSchrollAlgebra

open Catalogue OpenTanuki MvPolynomial Module HopfQuiverLocal

variable (F : Type*) [Field F]

/-- The basis path with index `i`. -/
private noncomputable abbrev p (i : Fin 11) : ErdmannSchrollAlgebra F := ErdmannSchrollAlgebra.basis F i

private theorem mul_p (i j k : Fin 11) :
    (p F i * p F j) k = if ErdmannSchrollAlgebra.product i j = some k then 1 else 0 := by
  rw [p, p, ErdmannSchrollAlgebra.basis, StructAlg.basis_mul_basis_apply]
  rfl

private theorem p_apply (i k : Fin 11) : p F i k = if i = k then 1 else 0 := by
  rw [p, ErdmannSchrollAlgebra.basis, StructAlg.basis_apply]

/-! The paths of length at least two are products of arrows. -/

example : p F 2 * p F 3 = p F 5 := by
  refine StructAlg.ext fun k => ?_; rw [mul_p, p_apply]; fin_cases k <;> simp (config := { decide := true })

example : p F 3 * p F 2 = p F 6 := by
  refine StructAlg.ext fun k => ?_; rw [mul_p, p_apply]; fin_cases k <;> simp (config := { decide := true })

example : p F 5 * p F 2 = p F 7 := by
  refine StructAlg.ext fun k => ?_; rw [mul_p, p_apply]; fin_cases k <;> simp (config := { decide := true })

example : p F 6 * p F 3 = p F 8 := by
  refine StructAlg.ext fun k => ?_; rw [mul_p, p_apply]; fin_cases k <;> simp (config := { decide := true })

example : p F 5 * p F 5 = p F 9 := by
  refine StructAlg.ext fun k => ?_; rw [mul_p, p_apply]; fin_cases k <;> simp (config := { decide := true })

example : p F 6 * p F 6 = p F 10 := by
  refine StructAlg.ext fun k => ?_; rw [mul_p, p_apply]; fin_cases k <;> simp (config := { decide := true })

/-! The relations `εα = 0`, `βε = 0`, and `ε^2 = (αβ)^2`, and the consequences `(αβ)^2 α = 0` and
`β(αβ)^2 = 0`. -/

example : p F 4 * p F 2 = 0 := by
  refine StructAlg.ext fun k => ?_; rw [mul_p, StructAlg.zero_apply]; fin_cases k <;> simp (config := { decide := true })

example : p F 3 * p F 4 = 0 := by
  refine StructAlg.ext fun k => ?_; rw [mul_p, StructAlg.zero_apply]; fin_cases k <;> simp (config := { decide := true })

example : p F 4 * p F 4 = p F 9 := by
  refine StructAlg.ext fun k => ?_; rw [mul_p, p_apply]; fin_cases k <;> simp (config := { decide := true })

example : p F 9 * p F 2 = 0 := by
  refine StructAlg.ext fun k => ?_; rw [mul_p, StructAlg.zero_apply]; fin_cases k <;> simp (config := { decide := true })

example : p F 3 * p F 9 = 0 := by
  refine StructAlg.ext fun k => ?_; rw [mul_p, StructAlg.zero_apply]; fin_cases k <;> simp (config := { decide := true })

/-! The idempotents act on the paths that start or end at their vertex: `e_1 α = α`, `α e_2 = α`,
`e_2 α = 0`, `ε e_1 = ε`. -/

example : p F 0 * p F 2 = p F 2 := by
  refine StructAlg.ext fun k => ?_; rw [mul_p, p_apply]; fin_cases k <;> simp (config := { decide := true })

example : p F 2 * p F 1 = p F 2 := by
  refine StructAlg.ext fun k => ?_; rw [mul_p, p_apply]; fin_cases k <;> simp (config := { decide := true })

example : p F 1 * p F 2 = 0 := by
  refine StructAlg.ext fun k => ?_; rw [mul_p, StructAlg.zero_apply]; fin_cases k <;> simp (config := { decide := true })

example : p F 4 * p F 0 = p F 4 := by
  refine StructAlg.ext fun k => ?_; rw [mul_p, p_apply]; fin_cases k <;> simp (config := { decide := true })

/-! The identity is `e_1 + e_2`. -/

example : (1 : ErdmannSchrollAlgebra F) = p F 0 + p F 1 := by
  refine StructAlg.ext fun k => ?_
  rw [StructAlg.add_apply, p_apply, p_apply]
  show ErdmannSchrollAlgebra.one F k = _
  fin_cases k <;> simp [ErdmannSchrollAlgebra.one]

/-! The coordinate of `(αβ)^2` in `x^2` is
`2 x_{e_1} x_{(αβ)^2} + x_α x_{βαβ} + x_ε^2 + x_{αβ}^2 + x_{αβα} x_β`. -/

example : erdmannSchrollSquaring F 9 =
    2 * X 0 * X 9 + X 2 * X 8 + X 4 ^ 2 + X 5 ^ 2 + X 7 * X 3 := by
  simp only [erdmannSchrollSquaring, ErdmannSchrollAlgebra.basis, diagonalPolynomial_structAlg,
    Fin.sum_univ_succ, Fin.sum_univ_zero]
  simp (config := { decide := true }) [ErdmannSchrollAlgebra.tensor, relTensor]
  ring

/-! The commutator `[α, β] = αβ - βα`. -/

example : erdmannSchrollCommutator F (p F 2) (p F 3) = p F 5 - p F 6 := by
  refine StructAlg.ext fun k => ?_
  rw [erdmannSchrollCommutator, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.mul_apply',
    LinearMap.flip_apply, LinearMap.mul_apply', StructAlg.sub_apply, StructAlg.sub_apply, mul_p, mul_p,
    p_apply, p_apply]
  fin_cases k <;> simp (config := { decide := true })

/-! The products `αα = ββ = αε = εβ = e_2 ε = 0`, which do not compose as paths. -/

example : p F 2 * p F 2 = 0 ∧ p F 3 * p F 3 = 0 ∧ p F 2 * p F 4 = 0 ∧ p F 4 * p F 3 = 0 ∧
    p F 1 * p F 4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> refine StructAlg.ext fun k => ?_ <;>
    rw [mul_p, StructAlg.zero_apply] <;> fin_cases k <;> simp (config := { decide := true })

end Catalogue.Tests.ErdmannSchrollAlgebra
