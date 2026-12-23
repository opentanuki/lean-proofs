import Catalogue.OrthogonalLieAlgebras
import Mathlib.Algebra.Field.ZMod

/-! Checks of the orthogonal Lie algebra definitions against the records O000201, M000451, M000701,
and M000951. The structure constants of `so_4` and the bracket of two sample elements of `so_4(ℚ)`
are compared with commutators of the basis matrices `A_ij = E_ij - E_ji`, `i < j`, whose
coordinates are found outside Lean by solving linear systems. The Killing form is compared with
`tr(ad_x ad_y)` computed outside Lean, which equals `(n - 2) tr(xy)`, for `n = 3` and `n = 4`, and
the `p`-map with matrix powers over `ZMod 3` for `n = 3` and `n = 4`. -/

namespace Catalogue.Tests.OrthogonalLieAlgebras

open Catalogue OpenTanuki MvPolynomial

example : OrthogonalLieAlgebras.tensor 4 ℤ = fun a b c =>
    (![![![0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, -1, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1], ![-1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0]], ![![0, -1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 1, 0]], ![![0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0]], ![![0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0], ![0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0], ![0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0]]] : Fin 6 → Fin 6 → Fin 6 → ℤ) a b c := by
  decide +kernel

/-- A sample element of `so_4(ℚ)`. -/
abbrev x : OrthogonalLieAlgebras 4 ℚ := StructAlg.equivFun.symm fun k => ((![1, 2, -1, 3, 2, -2] : Fin 6 → ℤ) k : ℚ)

/-- A sample element of `so_4(ℚ)`. -/
abbrev y : OrthogonalLieAlgebras 4 ℚ := StructAlg.equivFun.symm fun k => ((![2, -1, 1, 0, 3, 1] : Fin 6 → ℤ) k : ℚ)

example : (StructAlg.equivFun (orthogonalLieBracket 4 ℚ x y) : Fin 6 → ℚ) =
    fun k => ((![2, -7, -1, -3, 0, -10] : Fin 6 → ℤ) k : ℚ) := by
  decide +kernel

/-! The Killing form. -/

example : orthogonalLieKillingForm 4 ℚ x y 0 = -12 := by
  rw [orthogonalLieKillingForm_apply]
  decide +kernel

example : orthogonalLieKillingForm 3 ℚ (StructAlg.equivFun.symm fun k => ((![1, 2, -1] : Fin 3 → ℤ) k : ℚ))
    (StructAlg.equivFun.symm fun k => ((![3, -1, 2] : Fin 3 → ℤ) k : ℚ)) 0 = 2 := by
  rw [orthogonalLieKillingForm_apply]
  decide +kernel

/-! The `p`-map over `ZMod 3`. -/

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

example : ∀ k, eval (![0, 2, 0] : Fin 3 → ZMod 3) (orthogonalLiePMap 3 3 (by decide) (ZMod 3) k) =
    (![0, 1, 0] : Fin 3 → ZMod 3) k := by
  intro k
  refine (eval_orthogonalLiePMap _ k).trans ?_
  revert k
  decide +kernel

example : ∀ k, eval (![1, 0, 2, 1, 1, 0] : Fin 6 → ZMod 3) (orthogonalLiePMap 4 3 (by decide) (ZMod 3) k) =
    (![2, 1, 0, 0, 2, 2] : Fin 6 → ZMod 3) k := by
  intro k
  refine (eval_orthogonalLiePMap _ k).trans ?_
  revert k
  decide +kernel

end Catalogue.Tests.OrthogonalLieAlgebras
