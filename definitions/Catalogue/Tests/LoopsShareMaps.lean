import Catalogue.Maps.TruncatedFreeMagmaAlgebraMaps
import Catalogue.Maps.SemigroupAlgebraProducts
import Catalogue.Maps.CoordinateProducts
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod

/-! Checks of the maps M002252 to M002263 against their records, with values computed outside Lean
from the record formulas: the commutator and associator of the truncated free magma algebra on one
letter up to degree three, products in the dihedral quandle, Rees matrix, Brandt, and semilattice
algebras, the contracted Brandt product, the homogeneous product of the free monoid algebra, and the
box product of the bicyclic monoid algebra. -/

namespace Catalogue.Tests.LoopsShareMaps

open Catalogue OpenTanuki Structures

/-! The truncated free magma algebra on one letter with words of degree at most three has the basis
words `x`, `xx`, `x(xx)`, `(xx)x`, the standard basis of coordinates; the commutator of `x` and `xx`
is `x(xx) - (xx)x`, and the
associator of `x`, `x`, `x` is `(xx)x - x(xx)`. -/

example : TruncatedFreeMagmaAlgebras.dim 1 3 = 4 := by
  decide

example : ∀ c : Fin (TruncatedFreeMagmaAlgebras.dim 1 3),
    StructAlg.equivFun (truncatedFreeMagmaAlgebraCommutator 1 3 ℤ (fun i => if i.val = 0 then 1 else 0)
      (fun i => if i.val = 1 then 1 else 0)) c =
      if c.val = 2 then 1 else if c.val = 3 then -1 else 0 := by
  decide +kernel

example : ∀ c : Fin (TruncatedFreeMagmaAlgebras.dim 1 3),
    StructAlg.equivFun (truncatedFreeMagmaAlgebraAssociator 1 3 ℤ (fun i => if i.val = 0 then 1 else 0)
      (fun i => if i.val = 0 then 1 else 0) (fun i => if i.val = 0 then 1 else 0)) c =
      if c.val = 3 then 1 else if c.val = 2 then -1 else 0 := by
  decide +kernel

/-! Squaring in the truncated free magma algebra: the square of `x + xx` is `xx + x(xx) + (xx)x`. -/

/-- The element `x + xx` of the truncated free magma algebra. -/
def xPlusXX : TruncatedFreeMagmaAlgebras 1 3 ℤ := fun i => if i.val ≤ 1 then 1 else 0

example : ∀ c : Fin (TruncatedFreeMagmaAlgebras.dim 1 3),
    MvPolynomial.eval ((TruncatedFreeMagmaAlgebras.basis 1 3 ℤ).repr xPlusXX)
      (truncatedFreeMagmaAlgebraSquaring 1 3 ℤ c) = if c.val = 0 then 0 else 1 := by
  intro c
  rw [truncatedFreeMagmaAlgebraSquaring, eval_diagonalPolynomial]
  revert c
  decide +kernel

/-- The field with five elements. -/
instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-! In the dihedral quandle algebra of order three, `e_1 e_0 = e_2`, since `2 · 0 - 1 = 2` modulo three. -/

example : dihedralQuandleAlgebraMultiplication 3 (ZMod 5) (DihedralQuandleAlgebras.basis 3 (ZMod 5) 1)
    (DihedralQuandleAlgebras.basis 3 (ZMod 5) 0) = DihedralQuandleAlgebras.basis 3 (ZMod 5) 2 := by
  simp only [dihedralQuandleAlgebraMultiplication, LinearMap.mul_apply', DihedralQuandleAlgebras.basis,
    MagmaAlgebra.basis_mul_basis]
  congr 1

/-! In the semilattice algebra of the chain `0 < 1 < 2`, `[2][1] = [1]`. -/

example : semilatticeAlgebraMultiplication (Fin 3) ℤ (SemilatticeAlgebras.basis (Fin 3) ℤ (Equiv.refl _) 2)
    (SemilatticeAlgebras.basis (Fin 3) ℤ (Equiv.refl _) 1) = SemilatticeAlgebras.basis (Fin 3) ℤ (Equiv.refl _) 1 := by
  simp only [semilatticeAlgebraMultiplication, LinearMap.mul_apply', SemilatticeAlgebras.basis,
    MagmaAlgebra.basis_mul_basis]
  congr 1

/-- The group of order two, written multiplicatively, numbered `1, a`. -/
def e2 : Multiplicative (ZMod 2) ≃ Fin 2 := Equiv.refl _

/-! The contracted Brandt product for the group of order two and `n = 2`: `[(1, a, 2)][(2, a, 1)] =
[(1, 1, 1)]` (indices `3`, `6`, and `0`), and `[(1, 1, 1)][(2, a, 1)] = 0` (indices `0` and `6`). -/

example : brandtSemigroupContractedMultiplication (Multiplicative (ZMod 2)) e2 2 ℤ (Pi.single 3 1)
    (Pi.single 6 1) = Pi.single 0 1 := by
  decide +kernel

example : brandtSemigroupContractedMultiplication (Multiplicative (ZMod 2)) e2 2 ℤ (Pi.single 0 1)
    (Pi.single 6 1) = 0 := by
  decide +kernel

/-! The homogeneous product of the free monoid algebra on two letters in degrees one and two is the
Kronecker product: `(1, 2) ⊗ (1, 2, 3, 4) = (1, 2, 3, 4, 2, 4, 6, 8)`. -/

example : freeMonoidAlgebraHomogeneousProduct 2 1 2 ℤ ![1, 2] ![1, 2, 3, 4] = ![1, 2, 3, 4, 2, 4, 6, 8] := by
  decide +kernel

/-! The box product of the bicyclic monoid algebra for `n = 2`: `[p][q] = [1]` and `[q][p] = [qp]`, with
`p = q^0 p^1` numbered `1`, `q = q^1 p^0` numbered `2`, and `qp = q^1 p^1` numbered `4` in the output. -/

example : bicyclicMonoidAlgebraBoxProduct 2 ℤ (Pi.single 1 1) (Pi.single 2 1) = Pi.single 0 1 := by
  decide +kernel

example : bicyclicMonoidAlgebraBoxProduct 2 ℤ (Pi.single 2 1) (Pi.single 1 1) = Pi.single 4 1 := by
  decide +kernel

/-! Products with `a < b` and with `d < c`: `[p][1] = [p]`, numbered `1` in the output, and
`[1][q] = [q]`, numbered `3` in the output. -/

example : bicyclicMonoidAlgebraBoxProduct 2 ℤ (Pi.single 1 1) (Pi.single 0 1) = Pi.single 1 1 := by
  decide +kernel

example : bicyclicMonoidAlgebraBoxProduct 2 ℤ (Pi.single 0 1) (Pi.single 2 1) = Pi.single 3 1 := by
  decide +kernel

/-! In the Rees matrix semigroup algebra over the group of order two with the all-ones sandwich
matrix and `m = n = 2`, products of basis elements follow `(i, g, λ)(j, h, μ) = (i, gh, μ)`. -/

example (R : Type*) [CommRing R] : ∀ i j : Fin (2 * 2 * 2),
    reesMatrixSemigroupAlgebraMultiplication (Multiplicative (ZMod 2)) 2 2 (fun _ _ => 1) R
      (ReesMatrixSemigroupAlgebras.basis (Multiplicative (ZMod 2)) 2 2 (fun _ _ => 1) R e2 i)
      (ReesMatrixSemigroupAlgebras.basis (Multiplicative (ZMod 2)) 2 2 (fun _ _ => 1) R e2 j) =
    ReesMatrixSemigroupAlgebras.basis (Multiplicative (ZMod 2)) 2 2 (fun _ _ => 1) R e2
      ⟨(i.val / 4) * 4 + ((i.val / 2 % 2 + j.val / 2 % 2) % 2) * 2 + j.val % 2, by omega⟩ := by
  intro i j
  simp only [reesMatrixSemigroupAlgebraMultiplication, LinearMap.mul_apply', ReesMatrixSemigroupAlgebras.basis,
    MagmaAlgebra.basis_mul_basis]
  congr 1
  revert i j
  decide +kernel

/-! In the Brandt semigroup algebra over the group of order two with `n = 2`, the basis element `[0]`,
numbered `8` after the eight elements `(i, g, j)`, absorbs every basis element. -/

example (R : Type*) [CommRing R] : ∀ i : Fin (2 * 2 * 2 + 1),
    brandtSemigroupAlgebraMultiplication (Multiplicative (ZMod 2)) 2 R
      (BrandtSemigroupAlgebras.basis (Multiplicative (ZMod 2)) 2 R e2 8)
      (BrandtSemigroupAlgebras.basis (Multiplicative (ZMod 2)) 2 R e2 i) =
    BrandtSemigroupAlgebras.basis (Multiplicative (ZMod 2)) 2 R e2 8 := by
  intro i
  simp only [brandtSemigroupAlgebraMultiplication, LinearMap.mul_apply', BrandtSemigroupAlgebras.basis,
    MagmaAlgebra.basis_mul_basis]
  congr 1

end Catalogue.Tests.LoopsShareMaps
