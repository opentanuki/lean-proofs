import Catalogue.FominKirillovE3Deformations
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-! The structure constants of `D_3(α_1, α_2)` (record O000274) satisfy the associativity equations
over `ZMod 7` at `(α_1, α_2) = (2, 3)` and `(1, 0)`, checked for each first index by evaluation.
Outside Lean they were also checked to satisfy them at random values modulo `1000003`. -/

namespace Catalogue.Tests.FominKirillovE3DeformationsAssociativity

open Catalogue OpenTanuki HopfQuiverLocal

private instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

private theorem rowA0 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 2 3) 0 = true := by
  decide +kernel

private theorem rowA1 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 2 3) 1 = true := by
  decide +kernel

private theorem rowA2 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 2 3) 2 = true := by
  decide +kernel

private theorem rowA3 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 2 3) 3 = true := by
  decide +kernel

private theorem rowA4 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 2 3) 4 = true := by
  decide +kernel

private theorem rowA5 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 2 3) 5 = true := by
  decide +kernel

private theorem rowA6 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 2 3) 6 = true := by
  decide +kernel

private theorem rowA7 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 2 3) 7 = true := by
  decide +kernel

private theorem rowA8 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 2 3) 8 = true := by
  decide +kernel

private theorem rowA9 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 2 3) 9 = true := by
  decide +kernel

private theorem rowA10 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 2 3) 10 = true := by
  decide +kernel

private theorem rowA11 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 2 3) 11 = true := by
  decide +kernel

private theorem rowB0 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 1 0) 0 = true := by
  decide +kernel

private theorem rowB1 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 1 0) 1 = true := by
  decide +kernel

private theorem rowB2 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 1 0) 2 = true := by
  decide +kernel

private theorem rowB3 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 1 0) 3 = true := by
  decide +kernel

private theorem rowB4 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 1 0) 4 = true := by
  decide +kernel

private theorem rowB5 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 1 0) 5 = true := by
  decide +kernel

private theorem rowB6 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 1 0) 6 = true := by
  decide +kernel

private theorem rowB7 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 1 0) 7 = true := by
  decide +kernel

private theorem rowB8 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 1 0) 8 = true := by
  decide +kernel

private theorem rowB9 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 1 0) 9 = true := by
  decide +kernel

private theorem rowB10 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 1 0) 10 = true := by
  decide +kernel

private theorem rowB11 : assocCheck (FominKirillovE3Deformations.tensor (ZMod 7) 1 0) 11 = true := by
  decide +kernel

example : IsAssoc (FominKirillovE3Deformations.tensor (ZMod 7) 2 3) :=
  isAssoc_of_assocCheck fun i => by
    fin_cases i
    exacts [rowA0, rowA1, rowA2, rowA3, rowA4, rowA5, rowA6, rowA7, rowA8, rowA9, rowA10, rowA11]

example : IsAssoc (FominKirillovE3Deformations.tensor (ZMod 7) 1 0) :=
  isAssoc_of_assocCheck fun i => by
    fin_cases i
    exacts [rowB0, rowB1, rowB2, rowB3, rowB4, rowB5, rowB6, rowB7, rowB8, rowB9, rowB10, rowB11]

end Catalogue.Tests.FominKirillovE3DeformationsAssociativity
