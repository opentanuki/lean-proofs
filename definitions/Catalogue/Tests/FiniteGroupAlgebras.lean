import Catalogue.MetacyclicGroupAlgebras
import Catalogue.ExtraspecialGroupAlgebras
import Catalogue.GeneralizedDihedralGroupAlgebras
import Catalogue.ExceptionalCoxeterGroupAlgebras
import Catalogue.GeneralLinearGroupAlgebrasOverFiniteFields
import Catalogue.FinitelyGeneratedAbelianGroupAlgebras

/-! Checks of the group algebra records O000761-O000777 and O000760 and of their maps M002400-M002501,
with values computed by hand from the records. For the metacyclic group with `m = 6`, `n = 2`,
`r = 5`, `t = 3`, the dicyclic group `Dic_3`, they check the products, the involution, the
conjugation action, and the group commutator on basis elements and the basis order `i + m j`; for
the extraspecial and generalized dihedral groups they check the basis orders of the records. -/

namespace Catalogue.Tests.FiniteGroupAlgebras

open Catalogue

instance : Fact (((5 : ℕ) : ZMod 6) ^ 2 = 1) := ⟨by decide⟩
instance : Fact (((3 : ℕ) : ZMod 6) * ((5 : ℕ) : ZMod 6) = ((3 : ℕ) : ZMod 6)) := ⟨by decide⟩

/-- The element `a b` has the position `1 + 6 · 1 = 7` and `a^3` the position `3`. -/
example : MetacyclicGroupAlgebras.order 6 2 5 3 ⟨1, 1⟩ = 7 ∧ MetacyclicGroupAlgebras.order 6 2 5 3 ⟨3, 0⟩ = 3 := by
  decide

/-- In `ℤ[Dic_3]`, `e_b e_b = e_{a^3}`. -/
example : metacyclicGroupAlgebraMultiplication 6 2 5 3 ℤ (MonoidAlgebra.single ⟨0, 1⟩ 1) (MonoidAlgebra.single ⟨0, 1⟩ 1) =
    MonoidAlgebra.single ⟨3, 0⟩ 1 := by
  simp only [metacyclicGroupAlgebraMultiplication, LinearMap.mul_apply', MonoidAlgebra.single_mul_single, mul_one]
  congr 1

/-- The involution sends `e_b` to `e_{b⁻¹} = e_{a^3 b}`. -/
example : metacyclicGroupAlgebraInvolution 6 2 5 3 ℤ (MonoidAlgebra.single ⟨0, 1⟩ 1) = MonoidAlgebra.single ⟨3, 1⟩ 1 := by
  simp only [metacyclicGroupAlgebraInvolution, OpenTanuki.GroupTheory.invol_apply]
  congr 1

/-- The conjugation action sends `(e_b, e_a)` to `e_{b a b⁻¹} = e_{a^5}`. -/
example : metacyclicGroupAlgebraConjugationAction 6 2 5 3 ℤ (MonoidAlgebra.single ⟨0, 1⟩ 1) (MonoidAlgebra.single ⟨1, 0⟩ 1) =
    MonoidAlgebra.single ⟨5, 0⟩ 1 := by
  simp only [metacyclicGroupAlgebraConjugationAction, OpenTanuki.GroupTheory.conjAction_apply]
  congr 1

/-- The group commutator map sends `(e_a, e_b)` to `e_{a⁻¹ b⁻¹ a b} = e_{a^4}`. -/
example : metacyclicGroupAlgebraGroupCommutator 6 2 5 3 ℤ (MonoidAlgebra.single ⟨1, 0⟩ 1) (MonoidAlgebra.single ⟨0, 1⟩ 1) =
    MonoidAlgebra.single ⟨4, 0⟩ 1 := by
  simp only [metacyclicGroupAlgebraGroupCommutator, SimpleGroupAlgebras.groupCommutatorMap_single]
  congr 1

/-- The commutator of `e_a` and `e_b` is `e_{ab} - e_{ba} = e_{ab} - e_{a^5 b}`. -/
example : metacyclicGroupAlgebraCommutator 6 2 5 3 ℤ (MonoidAlgebra.single ⟨1, 0⟩ 1) (MonoidAlgebra.single ⟨0, 1⟩ 1) =
    MonoidAlgebra.single ⟨1, 1⟩ 1 - MonoidAlgebra.single ⟨5, 1⟩ 1 := by
  simp only [metacyclicGroupAlgebraCommutator, OpenTanuki.GroupTheory.commutatorMap_apply]
  congr 2

/-- In the lexicographic order of `(a_1, b_1, c)` for `3^{1+2}_±`, the triple `(1, 0, 0)` has the position
`9` and `(0, 1, 2)` the position `5`. -/
example : ExtraspecialGroupAlgebras.order 3 1 false ⟨![1], ![0], 0⟩ = 9 ∧
    ExtraspecialGroupAlgebras.order 3 1 true ⟨![0], ![1], 2⟩ = 5 := by decide

/-- For `A = ℤ/4` in its natural order, the element `(1, 1)` of `Dih(A)` has the position `1 + 4 · 1 = 5`
and `(3, 0)` the position `3`. -/
example : GeneralizedDihedralGroupAlgebras.order (ZMod 4) (ZMod.finEquiv 4).symm.toEquiv ⟨1, 1⟩ = 5 ∧
    GeneralizedDihedralGroupAlgebras.order (ZMod 4) (ZMod.finEquiv 4).symm.toEquiv ⟨3, 0⟩ = 3 := by decide

/-- The algebra with the parameter `E6` is the group algebra of the Coxeter group `W(E_6)`. -/
example : ExceptionalCoxeterGroupAlgebras .E6 ℤ = MonoidAlgebra ℤ CoxeterGroupE6 := rfl

end Catalogue.Tests.FiniteGroupAlgebras
