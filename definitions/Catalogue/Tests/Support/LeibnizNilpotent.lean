import Catalogue.Support.LeibnizNilpotent

/-! Helpers for the checks of the share's definitions: a table of nonzero structure constants,
computed outside Lean from the records, as a list of entries `(a, b, c, v)`, and its lookup; and
the coordinates of a product of elements given by their coordinate vectors. -/

namespace Catalogue.Tests

open OpenTanuki

/-- The entry at `(a, b, c)` of a table given by its nonzero entries `(a, b, c, v)`, and zero at
the indices that do not occur. -/
def tableEntry {R : Type*} [AddCommMonoid R] (t : List (ℕ × ℕ × ℕ × R)) (a b c : ℕ) : R :=
  ((t.filter fun e => e.1 = a ∧ e.2.1 = b ∧ e.2.2.1 = c).map fun e => e.2.2.2).sum

variable {R : Type*} [CommRing R] {d : ℕ} {T : Tensor d d d R}

/-- The coordinates of the product of the elements with coordinate vectors `v` and `w`. -/
theorem mul_equivFun_symm_apply (v w : Fin d → R) (k : Fin d) :
    ((StructAlg.equivFun.symm v : StructAlg R T) * (StructAlg.equivFun.symm w : StructAlg R T) :
      StructAlg R T) k =
      ∑ i, ∑ j, T i j k * v i * w j := rfl

/-- The coordinates of the element with coordinate vector `v` in a basis `b` are the entries of
`v`. -/
theorem repr_equivFun_symm {M : Type*} [AddCommGroup M] [Module R M] (b : Module.Basis (Fin d) R M)
    (v : Fin d → R) (k : Fin d) : b.repr (b.equivFun.symm v) k = v k := by
  rw [← b.equivFun_apply, LinearEquiv.apply_symm_apply]

end Catalogue.Tests
