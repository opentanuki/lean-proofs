import Catalogue.CliffordAlgebras

/-! Checks of the Clifford algebra definitions against the records O000127, M000327, M000691, and
M000693: the products of blades of `Cl_{0,2}(R)`, which is the quaternion algebra with `i = e_1`,
`j = e_2`, and `k = e_{1,2}`, and of `Cl_{1,1}(R)` and `Cl_{2,1}(R)`, computed outside Lean from
the record's formula `e_S e_T = (-1)^N(S, T) ε(S ∩ T) e_{S △ T}` on sets; squaring in `Cl_{0,1}`;
and the reversion signs `(-1)^(|S|(|S|-1)/2)`. -/

namespace Catalogue.Tests.CliffordAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-! The products of the blades of `Cl_{0,2}(R)`. -/

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 0 2 R 0 * CliffordAlgebras.basis 0 2 R 0 = CliffordAlgebras.basis 0 2 R 0 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 0 2 R 0 * CliffordAlgebras.basis 0 2 R 1 = CliffordAlgebras.basis 0 2 R 1 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 0 2 R 0 * CliffordAlgebras.basis 0 2 R 2 = CliffordAlgebras.basis 0 2 R 2 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 0 2 R 0 * CliffordAlgebras.basis 0 2 R 3 = CliffordAlgebras.basis 0 2 R 3 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 0 2 R 1 * CliffordAlgebras.basis 0 2 R 0 = CliffordAlgebras.basis 0 2 R 1 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 0 2 R 1 * CliffordAlgebras.basis 0 2 R 1 = -CliffordAlgebras.basis 0 2 R 0 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 0 2 R 1 * CliffordAlgebras.basis 0 2 R 2 = CliffordAlgebras.basis 0 2 R 3 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 0 2 R 1 * CliffordAlgebras.basis 0 2 R 3 = -CliffordAlgebras.basis 0 2 R 2 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 0 2 R 2 * CliffordAlgebras.basis 0 2 R 0 = CliffordAlgebras.basis 0 2 R 2 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 0 2 R 2 * CliffordAlgebras.basis 0 2 R 1 = -CliffordAlgebras.basis 0 2 R 3 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 0 2 R 2 * CliffordAlgebras.basis 0 2 R 2 = -CliffordAlgebras.basis 0 2 R 0 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 0 2 R 2 * CliffordAlgebras.basis 0 2 R 3 = CliffordAlgebras.basis 0 2 R 1 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 0 2 R 3 * CliffordAlgebras.basis 0 2 R 0 = CliffordAlgebras.basis 0 2 R 3 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 0 2 R 3 * CliffordAlgebras.basis 0 2 R 1 = CliffordAlgebras.basis 0 2 R 2 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 0 2 R 3 * CliffordAlgebras.basis 0 2 R 2 = -CliffordAlgebras.basis 0 2 R 1 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 0 2 R 3 * CliffordAlgebras.basis 0 2 R 3 = -CliffordAlgebras.basis 0 2 R 0 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

/-! The products of the blades of `Cl_{1,1}(R)`. -/

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 1 1 R 0 * CliffordAlgebras.basis 1 1 R 0 = CliffordAlgebras.basis 1 1 R 0 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 1 1 R 0 * CliffordAlgebras.basis 1 1 R 1 = CliffordAlgebras.basis 1 1 R 1 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 1 1 R 0 * CliffordAlgebras.basis 1 1 R 2 = CliffordAlgebras.basis 1 1 R 2 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 1 1 R 0 * CliffordAlgebras.basis 1 1 R 3 = CliffordAlgebras.basis 1 1 R 3 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 1 1 R 1 * CliffordAlgebras.basis 1 1 R 0 = CliffordAlgebras.basis 1 1 R 1 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 1 1 R 1 * CliffordAlgebras.basis 1 1 R 1 = CliffordAlgebras.basis 1 1 R 0 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 1 1 R 1 * CliffordAlgebras.basis 1 1 R 2 = CliffordAlgebras.basis 1 1 R 3 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 1 1 R 1 * CliffordAlgebras.basis 1 1 R 3 = CliffordAlgebras.basis 1 1 R 2 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 1 1 R 2 * CliffordAlgebras.basis 1 1 R 0 = CliffordAlgebras.basis 1 1 R 2 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 1 1 R 2 * CliffordAlgebras.basis 1 1 R 1 = -CliffordAlgebras.basis 1 1 R 3 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 1 1 R 2 * CliffordAlgebras.basis 1 1 R 2 = -CliffordAlgebras.basis 1 1 R 0 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 1 1 R 2 * CliffordAlgebras.basis 1 1 R 3 = CliffordAlgebras.basis 1 1 R 1 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 1 1 R 3 * CliffordAlgebras.basis 1 1 R 0 = CliffordAlgebras.basis 1 1 R 3 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 1 1 R 3 * CliffordAlgebras.basis 1 1 R 1 = -CliffordAlgebras.basis 1 1 R 2 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 1 1 R 3 * CliffordAlgebras.basis 1 1 R 2 = -CliffordAlgebras.basis 1 1 R 1 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

example (R : Type*) [CommRing R] :
    CliffordAlgebras.basis 1 1 R 3 * CliffordAlgebras.basis 1 1 R 3 = CliffordAlgebras.basis 1 1 R 0 := by
  refine StructAlg.ext fun k => ?_
  rw [CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [CliffordAlgebras.tensor,
    CliffordAlgebras.sign, StructAlg.basis_apply]

/-! The full table of structure constants of `Cl_{2,1}`, over the integers. -/

example : CliffordAlgebras.tensor 2 1 ℤ = fun a b c => (![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0]], ![![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0]]] : Fin 8 → Fin 8 → Fin 8 → ℤ) a b c := by
  decide

/-! The identity is `e_∅`, and the structure tensor in the basis of blades is the tensor of the
definition. -/

example (p q : ℕ) (R : Type*) [CommRing R] :
    (1 : CliffordAlgebras p q R) = CliffordAlgebras.basis p q R ⟨0, Nat.two_pow_pos _⟩ := rfl

example (p q : ℕ) (R : Type*) [CommRing R] :
    structureTensor (CliffordAlgebras.basis p q R) = CliffordAlgebras.tensor p q R :=
  StructAlg.structureTensor_basis

/-! Squaring in `Cl_{0,1}(R)`, the complex numbers: `(x_0^2 - x_1^2) + 2 x_0 x_1 e_1`. -/

example (R : Type*) [CommRing R] :
    cliffordSquaring 0 1 R = ![X 0 ^ 2 - X 1 ^ 2, 2 * X 0 * X 1] := by
  funext k
  fin_cases k <;>
    simp (config := { decide := true }) [cliffordSquaring, diagonalPolynomial, bilinearTensor,
      CliffordAlgebras.basis, StructAlg.basis_mul_basis_apply, Fin.sum_univ_two,
      CliffordAlgebras.tensor, CliffordAlgebras.sign] <;> ring

/-! The reversion of `Cl_{2,1}` multiplies the blades by `[1, 1, 1, -1, 1, -1, -1, -1]`. -/

example (R : Type*) [CommRing R] :
    cliffordReversion 2 1 R (CliffordAlgebras.basis 2 1 R 0) = CliffordAlgebras.basis 2 1 R 0 := by
  rw [cliffordReversion, Basis.constr_basis]
  simp (config := { decide := true })

example (R : Type*) [CommRing R] :
    cliffordReversion 2 1 R (CliffordAlgebras.basis 2 1 R 1) = CliffordAlgebras.basis 2 1 R 1 := by
  rw [cliffordReversion, Basis.constr_basis]
  simp (config := { decide := true })

example (R : Type*) [CommRing R] :
    cliffordReversion 2 1 R (CliffordAlgebras.basis 2 1 R 2) = CliffordAlgebras.basis 2 1 R 2 := by
  rw [cliffordReversion, Basis.constr_basis]
  simp (config := { decide := true })

example (R : Type*) [CommRing R] :
    cliffordReversion 2 1 R (CliffordAlgebras.basis 2 1 R 3) = -CliffordAlgebras.basis 2 1 R 3 := by
  rw [cliffordReversion, Basis.constr_basis]
  simp (config := { decide := true })

example (R : Type*) [CommRing R] :
    cliffordReversion 2 1 R (CliffordAlgebras.basis 2 1 R 4) = CliffordAlgebras.basis 2 1 R 4 := by
  rw [cliffordReversion, Basis.constr_basis]
  simp (config := { decide := true })

example (R : Type*) [CommRing R] :
    cliffordReversion 2 1 R (CliffordAlgebras.basis 2 1 R 5) = -CliffordAlgebras.basis 2 1 R 5 := by
  rw [cliffordReversion, Basis.constr_basis]
  simp (config := { decide := true })

example (R : Type*) [CommRing R] :
    cliffordReversion 2 1 R (CliffordAlgebras.basis 2 1 R 6) = -CliffordAlgebras.basis 2 1 R 6 := by
  rw [cliffordReversion, Basis.constr_basis]
  simp (config := { decide := true })

example (R : Type*) [CommRing R] :
    cliffordReversion 2 1 R (CliffordAlgebras.basis 2 1 R 7) = -CliffordAlgebras.basis 2 1 R 7 := by
  rw [cliffordReversion, Basis.constr_basis]
  simp (config := { decide := true })

end Catalogue.Tests.CliffordAlgebras
