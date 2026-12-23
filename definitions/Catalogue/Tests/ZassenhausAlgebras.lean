import Catalogue.ZassenhausAlgebras
import Catalogue.Tests.Support.LeibnizNilpotent
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.QuadraticAlgebra.Basic

/-! Checks of the definitions of the Zassenhaus algebras against the records O000216 and M000466,
with values computed outside Lean from the record's brackets `[e_α, e_β] = (β - α) e_{α+β}`: all
structure constants and a bracket at a sample point of the Witt algebra `W(1; 1)` over the field
with five elements, and of `W(1; 2)` over the field with four elements in the listing
`0, 1, ω, 1 + ω`. -/

namespace Catalogue.Tests.ZassenhausAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- The field with five elements. -/
instance : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩

/-- The listing of `𝔽_5 = ZMod 5` by its values `0, …, 4`. -/
def e : ZMod 5 ≃ Fin (5 ^ 1) := Equiv.refl (Fin 5)

/-- The structure constants of `W(1; 1)` over `𝔽_5`, entries `(a, b, c, v)`:
`[e_α, e_β] = (β - α) e_{α+β}`. -/
example : ∀ a b c : Fin 5, ZassenhausAlgebras.tensor e (ZMod 5) a b c =
    tableEntry [(0, 1, 1, 1), (0, 2, 2, 2), (0, 3, 3, 3), (0, 4, 4, 4), (1, 0, 1, 4), (1, 2, 3, 1),
      (1, 3, 4, 2), (1, 4, 0, 3), (2, 0, 2, 3), (2, 1, 3, 4), (2, 3, 0, 1), (2, 4, 1, 2),
      (3, 0, 3, 2), (3, 1, 4, 3), (3, 2, 0, 4), (3, 4, 2, 1), (4, 0, 4, 1), (4, 1, 0, 2),
      (4, 2, 1, 3), (4, 3, 2, 4)] a b c := by
  decide

/-- A bracket in `W(1; 1)` over `𝔽_5`. -/
example : StructAlg.equivFun (zassenhausBracket 5 1 e (ZMod 5)
    (StructAlg.equivFun.symm ![1, 2, 3, 4, 2]) (StructAlg.equivFun.symm ![3, 1, 4, 1, 1])) = ![2, 0, 2, 2, 1] := by
  decide

/-- The field `𝔽_4 = 𝔽_2[ω]/(ω^2 + ω + 1)`, as Mathlib's `QuadraticAlgebra (ZMod 2) 1 1` with
`ω^2 = 1 + ω`. -/
abbrev F4 : Type := QuadraticAlgebra (ZMod 2) 1 1

/-- The polynomial `X^2 - X - 1` has no root in `𝔽_2`, which makes `F4` a field. -/
instance : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) := ⟨by decide⟩

/-- The listing `0, 1, ω, 1 + ω` of `𝔽_4`: `r + iω` has the index `r + 2i`. -/
def e4 : F4 ≃ Fin (2 ^ 2) where
  toFun z := ⟨ZMod.val z.re + 2 * ZMod.val z.im, by
    have := ZMod.val_lt z.re; have := ZMod.val_lt z.im; norm_num; omega⟩
  invFun k := ⟨((k : ℕ) % 2 : ℕ), ((k : ℕ) / 2 : ℕ)⟩
  left_inv z := by
    obtain ⟨r, i⟩ := z
    revert r i
    decide
  right_inv k := by
    revert k
    decide

/-- The structure constants of `W(1; 2)` over `𝔽_4` in the listing `e4`, entries `(a, b, c, v)` with
`v ∈ 𝔽_4`: `[e_α, e_β] = (β - α) e_{α+β}`. -/
example : ∀ a b c : Fin (2 ^ 2), ZassenhausAlgebras.tensor e4 F4 a b c =
    tableEntry [(0, 1, 1, (⟨1, 0⟩ : F4)), (0, 2, 2, (⟨0, 1⟩ : F4)), (0, 3, 3, (⟨1, 1⟩ : F4)), (1, 0, 1, (⟨1, 0⟩ : F4)), (1, 2, 3, (⟨1, 1⟩ : F4)), (1, 3, 2, (⟨0, 1⟩ : F4)), (2, 0, 2, (⟨0, 1⟩ : F4)), (2, 1, 3, (⟨1, 1⟩ : F4)), (2, 3, 1, (⟨1, 0⟩ : F4)), (3, 0, 3, (⟨1, 1⟩ : F4)), (3, 1, 2, (⟨0, 1⟩ : F4)), (3, 2, 1, (⟨1, 0⟩ : F4))] a b c := by
  decide

/-- A bracket in `W(1; 2)` over `𝔽_4`. -/
example : StructAlg.equivFun (zassenhausBracket 2 2 e4 F4
    (StructAlg.equivFun.symm ![(⟨1, 0⟩ : F4), (⟨0, 1⟩ : F4), (⟨1, 1⟩ : F4), (⟨1, 0⟩ : F4)])
    (StructAlg.equivFun.symm ![(⟨0, 1⟩ : F4), (⟨1, 1⟩ : F4), (⟨1, 0⟩ : F4), (⟨0, 1⟩ : F4)])) = ![(⟨0, 0⟩ : F4), (⟨0, 0⟩ : F4), (⟨0, 0⟩ : F4), (⟨0, 0⟩ : F4)] := by
  decide

end Catalogue.Tests.ZassenhausAlgebras
