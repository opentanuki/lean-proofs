import Catalogue.Basic

/-! Generic forms of the natural maps that every algebra with a basis has: the addition
`(x, y) ↦ x + y` as polynomial coordinates. The definitions of the individual addition maps of the
catalogue apply it to the basis of their algebra. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {d : ℕ}

/-- The coordinates of `x + y` in a basis `b` indexed by `Fin d`, as polynomials in the coordinates
`x_0, …, x_(d-1)` of `x` followed by the coordinates `y_0, …, y_(d-1)` of `y`: output coordinate `k`
is `x_k + y_k`. Coordinates in a basis are linear, so these polynomials are the same for every basis
of the same size, as `eval_basisAddition` shows. -/
noncomputable def basisAddition (_b : Basis (Fin d) R M) : Fin d → MvPolynomial (Fin (d + d)) R :=
  fun k => X (Fin.castAdd d k) + X (Fin.natAdd d k)

/-- Evaluated at the coordinates of `x` followed by those of `y`, the addition polynomials give
the coordinates of `x + y`. -/
theorem eval_basisAddition (b : Basis (Fin d) R M) (x y : M) (k : Fin d) :
    eval (Fin.append (b.repr x) (b.repr y)) (basisAddition b k) = b.repr (x + y) k := by
  rw [basisAddition, eval_add, eval_X, eval_X, Fin.append_left, Fin.append_right, map_add,
    Finsupp.add_apply]

end Catalogue
