import Catalogue.Properties.Support.GroupFamilies
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-! Helpers for the properties of the finite matrix groups of the area `groups`: the transvections
`1 + c e_{ij}` as elements of `GL_n(K)`, and the two transvections `1 + e_{ij}` and `1 + e_{ji}` that
do not commute. -/

namespace Catalogue.Properties.GroupFamiliesMatrices

open Matrix

variable {n : Type*} [Fintype n] [DecidableEq n] {K : Type*} [CommRing K]

/-- The transvection `1 + c e_{ij}` for `i ≠ j` as an element of `GL_n(K)`, with inverse
`1 - c e_{ij}`. -/
def transvectionGL (i j : n) (h : i ≠ j) (c : K) : GL n K :=
  ⟨transvection i j c, transvection i j (-c),
    by rw [transvection_mul_transvection_same i j h, add_neg_cancel, transvection_zero],
    by rw [transvection_mul_transvection_same i j h, neg_add_cancel, transvection_zero]⟩

/-- The matrix of the transvection `1 + c e_{ij}`. -/
@[simp] theorem transvectionGL_val (i j : n) (h : i ≠ j) (c : K) :
    (transvectionGL i j h c).val = transvection i j c := rfl

omit [Fintype n] in
/-- The entries of a transvection: `(1 + c e_{ij})_{kl} = δ_{kl} + c δ_{ki} δ_{lj}`. -/
theorem transvection_apply (i j : n) (c : K) (k l : n) :
    transvection i j c k l = (if k = l then 1 else 0) + (if i = k ∧ j = l then c else 0) := by
  simp [transvection, Matrix.one_apply, Matrix.single_apply]

/-- Let `i ≠ j` and let `K` be a nontrivial commutative ring. Then the transvections `1 + e_{ij}` and
`1 + e_{ji}` do not commute: the entries `(i, i)` of their products in the two orders are `2` and
`1`. -/
theorem transvection_mul_ne [Nontrivial K] (i j : n) (h : i ≠ j) :
    transvection i j (1 : K) * transvection j i 1 ≠ transvection j i 1 * transvection i j 1 := by
  intro e
  have e' := congrFun (congrFun e i) i
  simp only [Matrix.mul_apply, transvection_apply] at e'
  simp [Finset.sum_add_distrib, mul_add, Finset.sum_ite_eq', h, h.symm] at e'

/-- Let `i ≠ j` and let `K` be a nontrivial commutative ring. Then the elements `1 + e_{ij}` and
`1 + e_{ji}` of `GL_n(K)` do not commute. -/
theorem transvectionGL_mul_ne [Nontrivial K] (i j : n) (h : i ≠ j) :
    transvectionGL i j h (1 : K) * transvectionGL j i h.symm 1 ≠
      transvectionGL j i h.symm 1 * transvectionGL i j h 1 := fun e =>
  transvection_mul_ne i j h (congrArg Units.val e)

end Catalogue.Properties.GroupFamiliesMatrices
