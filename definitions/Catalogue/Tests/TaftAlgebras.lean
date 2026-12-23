import Catalogue.TaftAlgebras
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-! Checks of the Taft algebra definitions against the records O000278, M000528, M000848, M000849,
M000850, and M000851, for `n = 3` and the primitive cube root of unity `ζ = 2` in `ZMod 7`. The
expected values were computed outside Lean: the structure constants by moving each `x` past each
`g` with `xg = ζ gx`; the comultiplication as the product of the factors `Δ(g) = g ⊗ g` and
`Δ(x) = 1 ⊗ x + x ⊗ g` in `T_3(ζ) ⊗ T_3(ζ)`; and the antipode as the product
`S(x)^j S(g)^i` with `S(g) = g^{-1}` and `S(x) = -x g^{-1}`. Over a general field, `xg = ζ gx`
and the squares of `T_2(-1)`, Sweedler's algebra, are checked as well. -/

namespace Catalogue.Tests.TaftAlgebras

open Catalogue OpenTanuki MvPolynomial Module HopfQuiverLocal TaftAlgebras

private instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private theorem hζ : IsPrimitiveRoot (2 : ZMod 7) 3 :=
  IsPrimitiveRoot.mk_of_lt 2 (by norm_num) (by decide) (fun l hl hl3 => by
    interval_cases l <;> decide)

/-! The structure constants. -/

example : ∀ a b c : Fin 9, TaftAlgebras.tensor 3 (ZMod 7) 2 a b c =
    (![![![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 4, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 4], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 4, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 2, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 2], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 4, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 4, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 4], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 2, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 4, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 4, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 4, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 2, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]]] : Fin 9 → Fin 9 → Fin 9 → ZMod 7) a b c := by
  decide

/-! The identity is `g^0 x^0`. -/

example : (1 : TaftAlgebras 3 (ZMod 7) 2 hζ) = TaftAlgebras.basis 3 (ZMod 7) 2 hζ 0 := by
  refine StructAlg.ext fun k => ?_
  rw [TaftAlgebras.basis, StructAlg.basis_apply]
  revert k
  decide

/-! The comultiplication: the coefficient of `b ⊗ c` in `Δ(a)` for all basis elements. -/

example : ∀ a b c : Fin 9, (tensorSquareBasis (TaftAlgebras.basis 3 (ZMod 7) 2 hζ)).repr
    (taftComultiplication 3 (ZMod 7) 2 hζ (TaftAlgebras.basis 3 (ZMod 7) 2 hζ a)) (finProdFinEquiv (b, c)) =
      (![![![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 3, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 3, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1, 0], ![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 1], ![0, 3, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0]]] : Fin 9 → Fin 9 → Fin 9 → ZMod 7) a b c := by
  intro a b c
  rw [taftComultiplication, tensorSquareMap_repr]
  revert a b c
  decide +kernel

/-! The antipode: the coordinates of `S(a)` for all basis elements `a`. -/

example : ∀ a k : Fin 9, (taftAntipode 3 (ZMod 7) 2 hζ (TaftAlgebras.basis 3 (ZMod 7) 2 hζ a)) k =
    (![![1, 0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 3, 0], ![0, 0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 5, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0, 0], ![0, 6, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0, 4]] : Fin 9 → Fin 9 → ZMod 7) a k := by
  intro a k
  rw [taftAntipode, Basis.constr_basis]
  simp only [StructAlg.smul_apply, TaftAlgebras.basis, StructAlg.basis_apply]
  revert a k
  decide +kernel

/-! Over any field with a primitive `n`-th root of unity `ζ`, `xg = ζ gx` for `n = 3`: the
basis elements `x` (index `1`), `g` (index `3`), and `gx` (index `4`). -/

example (F : Type*) [Field F] (ζ : F) (h : IsPrimitiveRoot ζ 3) :
    TaftAlgebras.basis 3 F ζ h 1 * TaftAlgebras.basis 3 F ζ h 3 = ζ • TaftAlgebras.basis 3 F ζ h 4 := by
  refine StructAlg.ext fun k => ?_
  rw [TaftAlgebras.basis, StructAlg.basis_mul_basis_apply, StructAlg.smul_apply, StructAlg.basis_apply]
  fin_cases k <;> simp (config := { decide := true }) [TaftAlgebras.tensor, numbered, relTensor,
    finProdFinEquiv]

/-! Squaring in Sweedler's algebra `T_2(-1)`, with basis `1, x, g, gx`:
`(a + bx + cg + dgx)^2 = (a^2 + c^2) + (2ab - cd + dc) x + 2ac g + (2ad + bc - cb) gx`, so the
coordinates are `a^2 + c^2`, `2ab`, `2ac`, and `2ad`. -/

example (F : Type*) [Field F] (h : IsPrimitiveRoot (-1 : F) 2) :
    taftSquaring 2 F (-1) h = ![X 0 ^ 2 + X 2 ^ 2, 2 * X 0 * X 1, 2 * X 0 * X 2, 2 * X 0 * X 3] := by
  funext o
  simp only [taftSquaring, TaftAlgebras.basis, diagonalPolynomial_structAlg, Fin.sum_univ_succ,
    Fin.sum_univ_zero]
  fin_cases o <;> simp (config := { decide := true }) [TaftAlgebras.tensor, numbered, relTensor,
    finProdFinEquiv] <;> ring

/-! The commutator `[x, g] = xg - gx = (ζ - 1) gx`, with `x`, `g`, `gx` of indices `1`, `3`, `4`, and a square,
for `n = 3` and `ζ = 2` over `ZMod 7`; the square of the element with coordinates `![1, 2, 0, 3, 1, 0, 0, 5, 1]`, computed
outside Lean by moving the letters, has coordinates `![1, 0, 0, 6, 6, 1, 2, 5, 5]`. -/

/-- The coordinates of an element. -/
private def coords (u : TaftAlgebras 3 (ZMod 7) 2 hζ) : Fin 9 → ZMod 7 := u

example : ∀ k, coords (taftCommutator 3 (ZMod 7) 2 hζ (show TaftAlgebras 3 (ZMod 7) 2 hζ from fun i => if i = 1 then 1 else 0)
    (show TaftAlgebras 3 (ZMod 7) 2 hζ from fun i => if i = 3 then 1 else 0)) k = if k = 4 then 1 else 0 := by
  intro k
  rw [taftCommutator, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.mul_apply',
    LinearMap.flip_apply, LinearMap.mul_apply']
  revert k
  decide +kernel

example : ∀ o : Fin 9, MvPolynomial.eval (![1, 2, 0, 3, 1, 0, 0, 5, 1] : Fin 9 → ZMod 7) (taftSquaring 3 (ZMod 7) 2 hζ o) =
    (![1, 0, 0, 6, 6, 1, 2, 5, 5] : Fin 9 → ZMod 7) o := by
  intro o
  rw [taftSquaring, TaftAlgebras.basis, eval_diagonalPolynomial_structAlg (T := TaftAlgebras.tensor 3 (ZMod 7) 2)
    (![1, 2, 0, 3, 1, 0, 0, 5, 1] : Fin 9 → ZMod 7)]
  revert o
  decide +kernel

end Catalogue.Tests.TaftAlgebras
