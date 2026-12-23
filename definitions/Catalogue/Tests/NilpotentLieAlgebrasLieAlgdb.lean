import Catalogue.NilpotentLieAlgebrasLieAlgdb
import Catalogue.Tests.Support.LeibnizNilpotent

/-! Checks of the definitions of the classified nilpotent Lie algebras against the records O000213
and M000463: the structure constants of `L_{5,6}` against the record's brackets and a bracket at a
sample point, the structure constants of every other table of de Graaf's list, with `ε = 2` for the
families, against the list as transcribed outside Lean, and the Jacobi identity on basis elements
for every table of dimension at most five and for `L_{6,14}`, `L_{6,16}`, `L_{6,19}(2)`,
`L_{6,21}(2)`, `L_{6,22}(2)`, and `L_{6,24}(2)`; outside Lean, it was checked for every table of the
list with `ε ∈ {0, 1, -1, 2}`. -/

namespace Catalogue.Tests.NilpotentLieAlgebrasLieAlgdb

open Catalogue OpenTanuki MvPolynomial Module

/-- The structure constants of `L_{5,6}` from the record's brackets `[x_1, x_2] = x_3`,
`[x_1, x_3] = x_4`, `[x_1, x_4] = x_5`, and `[x_2, x_3] = x_5`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 5, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 6 (0 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 4, 1), (1, 0, 2, -1), (1, 2, 4, 1), (2, 0, 3, -1),
      (2, 1, 4, -1), (3, 0, 4, -1)] a b c := by
  decide

/-- A bracket in `L_{5,6}(ℚ)`. -/
example : nilpotentLieAlgdbBracket 5 ℚ (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 6 0)
    (StructAlg.equivFun.symm ![1, -2, 3, 5, 2])
    (StructAlg.equivFun.symm ![2, 5, -1, 3, 1/2]) =
      StructAlg.equivFun.symm ![0, 0, 9, -7, -20] := by
  refine StructAlg.ext fun k => ?_
  simp only [nilpotentLieAlgdbBracket, LinearMap.mul_apply', StructAlg.mul_apply,
    StructAlg.equivFun_symm_apply']
  fin_cases k <;> norm_num [Fin.sum_univ_succ, NilpotentLieAlgebrasLieAlgdb.tensor, NilpotentLieAlgebrasLieAlgdb.lookup, NilpotentLieAlgebrasLieAlgdb.deGraaf]

/-- The structure constants of `L_{1,1}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 1, NilpotentLieAlgebrasLieAlgdb.tensor 1 (NilpotentLieAlgebrasLieAlgdb.deGraaf 1 1 (2 : ℤ)) a b c =
    tableEntry [] a b c := by
  decide

/-- The structure constants of `L_{2,1}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 2, NilpotentLieAlgebrasLieAlgdb.tensor 2 (NilpotentLieAlgebrasLieAlgdb.deGraaf 2 1 (2 : ℤ)) a b c =
    tableEntry [] a b c := by
  decide

/-- The structure constants of `L_{3,1}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 3, NilpotentLieAlgebrasLieAlgdb.tensor 3 (NilpotentLieAlgebrasLieAlgdb.deGraaf 3 1 (2 : ℤ)) a b c =
    tableEntry [] a b c := by
  decide

/-- The structure constants of `L_{3,2}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 3, NilpotentLieAlgebrasLieAlgdb.tensor 3 (NilpotentLieAlgebrasLieAlgdb.deGraaf 3 2 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (1, 0, 2, -1)] a b c := by
  decide

/-- The structure constants of `L_{4,1}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 4, NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 1 (2 : ℤ)) a b c =
    tableEntry [] a b c := by
  decide

/-- The structure constants of `L_{4,2}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 4, NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 2 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (1, 0, 2, -1)] a b c := by
  decide

/-- The structure constants of `L_{4,3}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 4, NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 3 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (1, 0, 2, -1), (2, 0, 3, -1)] a b c := by
  decide

/-- The structure constants of `L_{5,1}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 5, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 1 (2 : ℤ)) a b c =
    tableEntry [] a b c := by
  decide

/-- The structure constants of `L_{5,2}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 5, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 2 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (1, 0, 2, -1)] a b c := by
  decide

/-- The structure constants of `L_{5,3}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 5, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 3 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (1, 0, 2, -1), (2, 0, 3, -1)] a b c := by
  decide

/-- The structure constants of `L_{5,4}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 5, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 4 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 4, 1), (1, 0, 4, -1), (2, 3, 4, 1), (3, 2, 4, -1)] a b c := by
  decide

/-- The structure constants of `L_{5,5}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 5, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 5 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 4, 1), (1, 0, 2, -1), (1, 3, 4, 1), (2, 0, 4, -1), (3, 1, 4, -1)] a b c := by
  decide

/-- The structure constants of `L_{5,7}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 5, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 7 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 4, 1), (1, 0, 2, -1), (2, 0, 3, -1), (3, 0, 4, -1)] a b c := by
  decide

/-- The structure constants of `L_{5,8}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 5, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 8 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 3, 1), (0, 2, 4, 1), (1, 0, 3, -1), (2, 0, 4, -1)] a b c := by
  decide

/-- The structure constants of `L_{5,9}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 5, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 9 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (1, 0, 2, -1), (1, 2, 4, 1), (2, 0, 3, -1), (2, 1, 4, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,1}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 1 (2 : ℤ)) a b c =
    tableEntry [] a b c := by
  decide

/-- The structure constants of `L_{6,2}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 2 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (1, 0, 2, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,3}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 3 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (1, 0, 2, -1), (2, 0, 3, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,4}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 4 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 4, 1), (1, 0, 4, -1), (2, 3, 4, 1), (3, 2, 4, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,5}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 5 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 4, 1), (1, 0, 2, -1), (1, 3, 4, 1), (2, 0, 4, -1), (3, 1, 4, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,6}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 6 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 4, 1), (1, 0, 2, -1), (1, 2, 4, 1), (2, 0, 3, -1),
      (2, 1, 4, -1), (3, 0, 4, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,7}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 7 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 4, 1), (1, 0, 2, -1), (2, 0, 3, -1), (3, 0, 4, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,8}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 8 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 3, 1), (0, 2, 4, 1), (1, 0, 3, -1), (2, 0, 4, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,9}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 9 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (1, 0, 2, -1), (1, 2, 4, 1), (2, 0, 3, -1), (2, 1, 4, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,10}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 10 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 5, 1), (1, 0, 2, -1), (2, 0, 5, -1), (3, 4, 5, 1), (4, 3, 5, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,11}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 11 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 5, 1), (1, 0, 2, -1), (1, 2, 5, 1), (1, 4, 5, 1),
      (2, 0, 3, -1), (2, 1, 5, -1), (3, 0, 5, -1), (4, 1, 5, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,12}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 12 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 5, 1), (1, 0, 2, -1), (1, 4, 5, 1), (2, 0, 3, -1),
      (3, 0, 5, -1), (4, 1, 5, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,13}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 13 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 4, 1), (0, 4, 5, 1), (1, 0, 2, -1), (1, 3, 4, 1), (2, 0, 4, -1),
      (2, 3, 5, 1), (3, 1, 4, -1), (3, 2, 5, -1), (4, 0, 5, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,14}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 14 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 4, 1), (1, 0, 2, -1), (1, 2, 4, 1), (1, 4, 5, 1),
      (2, 0, 3, -1), (2, 1, 4, -1), (2, 3, 5, -1), (3, 0, 4, -1), (3, 2, 5, 1),
      (4, 1, 5, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,15}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 15 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 4, 1), (0, 4, 5, 1), (1, 0, 2, -1), (1, 2, 4, 1),
      (1, 3, 5, 1), (2, 0, 3, -1), (2, 1, 4, -1), (3, 0, 4, -1), (3, 1, 5, -1),
      (4, 0, 5, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,16}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 16 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 4, 1), (1, 0, 2, -1), (1, 4, 5, 1), (2, 0, 3, -1),
      (2, 3, 5, -1), (3, 0, 4, -1), (3, 2, 5, 1), (4, 1, 5, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,17}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 17 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 4, 1), (0, 4, 5, 1), (1, 0, 2, -1), (1, 2, 5, 1),
      (2, 0, 3, -1), (2, 1, 5, -1), (3, 0, 4, -1), (4, 0, 5, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,18}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 18 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 4, 1), (0, 4, 5, 1), (1, 0, 2, -1), (2, 0, 3, -1),
      (3, 0, 4, -1), (4, 0, 5, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,19}` with `ε = 2`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 19 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 3, 1), (0, 2, 4, 1), (1, 0, 3, -1), (1, 3, 5, 1), (2, 0, 4, -1), (2, 4, 5, 2),
      (3, 1, 5, -1), (4, 2, 5, -2)] a b c := by
  decide

/-- The structure constants of `L_{6,20}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 20 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 3, 1), (0, 2, 4, 1), (0, 4, 5, 1), (1, 0, 3, -1), (1, 3, 5, 1), (2, 0, 4, -1),
      (3, 1, 5, -1), (4, 0, 5, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,21}` with `ε = 2`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 21 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 3, 1), (0, 3, 5, 1), (1, 0, 2, -1), (1, 2, 4, 1), (1, 4, 5, 2),
      (2, 0, 3, -1), (2, 1, 4, -1), (3, 0, 5, -1), (4, 1, 5, -2)] a b c := by
  decide

/-- The structure constants of `L_{6,22}` with `ε = 2`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 22 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 4, 1), (0, 2, 5, 1), (1, 0, 4, -1), (1, 3, 5, 2), (2, 0, 5, -1), (2, 3, 4, 1),
      (3, 1, 5, -2), (3, 2, 4, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,23}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 23 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 4, 1), (0, 3, 5, 1), (1, 0, 2, -1), (1, 3, 4, 1), (2, 0, 4, -1),
      (3, 0, 5, -1), (3, 1, 4, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,24}` with `ε = 2`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 24 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 4, 1), (0, 3, 5, 2), (1, 0, 2, -1), (1, 2, 5, 1), (1, 3, 4, 1),
      (2, 0, 4, -1), (2, 1, 5, -1), (3, 0, 5, -2), (3, 1, 4, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,25}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 25 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 2, 1), (0, 2, 4, 1), (0, 3, 5, 1), (1, 0, 2, -1), (2, 0, 4, -1), (3, 0, 5, -1)] a b c := by
  decide

/-- The structure constants of `L_{6,26}`, entries `(a, b, c, v)`. -/
example : ∀ a b c : Fin 6, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 26 (2 : ℤ)) a b c =
    tableEntry [(0, 1, 3, 1), (0, 2, 4, 1), (1, 0, 3, -1), (1, 2, 5, 1), (2, 0, 4, -1), (2, 1, 5, -1)] a b c := by
  decide

/-- The Jacobi identity on basis elements of `L_{1,1}`. -/
example : ∀ i j k l : Fin 1, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 1 (NilpotentLieAlgebrasLieAlgdb.deGraaf 1 1 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 1 (NilpotentLieAlgebrasLieAlgdb.deGraaf 1 1 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 1 (NilpotentLieAlgebrasLieAlgdb.deGraaf 1 1 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 1 (NilpotentLieAlgebrasLieAlgdb.deGraaf 1 1 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 1 (NilpotentLieAlgebrasLieAlgdb.deGraaf 1 1 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 1 (NilpotentLieAlgebrasLieAlgdb.deGraaf 1 1 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{2,1}`. -/
example : ∀ i j k l : Fin 2, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 2 (NilpotentLieAlgebrasLieAlgdb.deGraaf 2 1 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 2 (NilpotentLieAlgebrasLieAlgdb.deGraaf 2 1 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 2 (NilpotentLieAlgebrasLieAlgdb.deGraaf 2 1 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 2 (NilpotentLieAlgebrasLieAlgdb.deGraaf 2 1 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 2 (NilpotentLieAlgebrasLieAlgdb.deGraaf 2 1 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 2 (NilpotentLieAlgebrasLieAlgdb.deGraaf 2 1 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{3,1}`. -/
example : ∀ i j k l : Fin 3, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 3 (NilpotentLieAlgebrasLieAlgdb.deGraaf 3 1 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 3 (NilpotentLieAlgebrasLieAlgdb.deGraaf 3 1 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 3 (NilpotentLieAlgebrasLieAlgdb.deGraaf 3 1 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 3 (NilpotentLieAlgebrasLieAlgdb.deGraaf 3 1 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 3 (NilpotentLieAlgebrasLieAlgdb.deGraaf 3 1 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 3 (NilpotentLieAlgebrasLieAlgdb.deGraaf 3 1 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{3,2}`. -/
example : ∀ i j k l : Fin 3, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 3 (NilpotentLieAlgebrasLieAlgdb.deGraaf 3 2 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 3 (NilpotentLieAlgebrasLieAlgdb.deGraaf 3 2 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 3 (NilpotentLieAlgebrasLieAlgdb.deGraaf 3 2 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 3 (NilpotentLieAlgebrasLieAlgdb.deGraaf 3 2 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 3 (NilpotentLieAlgebrasLieAlgdb.deGraaf 3 2 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 3 (NilpotentLieAlgebrasLieAlgdb.deGraaf 3 2 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{4,1}`. -/
example : ∀ i j k l : Fin 4, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 1 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 1 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 1 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 1 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 1 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 1 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{4,2}`. -/
example : ∀ i j k l : Fin 4, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 2 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 2 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 2 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 2 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 2 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 2 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{4,3}`. -/
example : ∀ i j k l : Fin 4, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 3 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 3 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 3 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 3 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 3 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 4 (NilpotentLieAlgebrasLieAlgdb.deGraaf 4 3 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{5,1}`. -/
example : ∀ i j k l : Fin 5, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 1 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 1 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 1 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 1 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 1 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 1 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{5,2}`. -/
example : ∀ i j k l : Fin 5, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 2 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 2 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 2 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 2 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 2 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 2 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{5,3}`. -/
example : ∀ i j k l : Fin 5, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 3 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 3 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 3 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 3 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 3 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 3 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{5,4}`. -/
example : ∀ i j k l : Fin 5, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 4 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 4 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 4 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 4 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 4 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 4 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{5,5}`. -/
example : ∀ i j k l : Fin 5, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 5 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 5 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 5 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 5 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 5 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 5 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{5,6}`. -/
example : ∀ i j k l : Fin 5, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 6 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 6 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 6 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 6 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 6 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 6 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{5,7}`. -/
example : ∀ i j k l : Fin 5, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 7 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 7 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 7 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 7 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 7 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 7 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{5,8}`. -/
example : ∀ i j k l : Fin 5, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 8 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 8 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 8 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 8 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 8 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 8 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{5,9}`. -/
example : ∀ i j k l : Fin 5, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 9 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 9 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 9 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 9 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 9 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 5 (NilpotentLieAlgebrasLieAlgdb.deGraaf 5 9 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{6,14}`. -/
example : ∀ i j k l : Fin 6, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 14 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 14 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 14 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 14 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 14 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 14 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{6,16}`. -/
example : ∀ i j k l : Fin 6, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 16 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 16 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 16 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 16 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 16 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 16 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{6,19}` with `ε = 2`. -/
example : ∀ i j k l : Fin 6, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 19 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 19 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 19 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 19 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 19 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 19 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{6,21}` with `ε = 2`. -/
example : ∀ i j k l : Fin 6, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 21 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 21 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 21 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 21 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 21 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 21 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{6,22}` with `ε = 2`. -/
example : ∀ i j k l : Fin 6, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 22 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 22 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 22 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 22 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 22 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 22 (2 : ℤ)) j m l := by
  decide

/-- The Jacobi identity on basis elements of `L_{6,24}` with `ε = 2`. -/
example : ∀ i j k l : Fin 6, ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 24 (2 : ℤ)) j k m * NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 24 (2 : ℤ)) i m l =
    ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 24 (2 : ℤ)) i j m * NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 24 (2 : ℤ)) m k l + ∑ m, NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 24 (2 : ℤ)) i k m * NilpotentLieAlgebrasLieAlgdb.tensor 6 (NilpotentLieAlgebrasLieAlgdb.deGraaf 6 24 (2 : ℤ)) j m l := by
  decide

end Catalogue.Tests.NilpotentLieAlgebrasLieAlgdb
