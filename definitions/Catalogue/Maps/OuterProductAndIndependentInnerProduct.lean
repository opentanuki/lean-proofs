import Catalogue.MatrixAlgebras

/-! The outer product and an independent inner product: M000220 (Outer product and an independent
inner product). The first input lists `x_1, …, x_a` and then `u_1, …, u_d`, the second lists
`y_1, …, y_c` and then `v_1, …, v_d`, and the output lists the entries of `xyᵀ` in row-major order
and then `u · v`. -/

namespace Catalogue

/-- The map `((x, u), (y, v)) ↦ (xyᵀ, u · v)` for `x ∈ R^a`, `y ∈ R^c`, and `u, v ∈ R^d`: the
entries `(xyᵀ)_ik := x_i y_k` in row-major order, followed by `u · v := ∑ j, u_j v_j`. -/
def outerProductAndIndependentInnerProduct (R : Type*) [CommRing R] (a c d : ℕ) :
    (Fin (a + d) → R) →ₗ[R] (Fin (c + d) → R) →ₗ[R] (Fin (a * c + 1) → R) :=
  LinearMap.mk₂ R
    (fun xu yv => Fin.snoc (α := fun _ => R)
      (fun o : Fin (a * c) => xu (Fin.castAdd d (finProdFinEquiv.symm o).1) *
        yv (Fin.castAdd d (finProdFinEquiv.symm o).2))
      (∑ j : Fin d, xu (Fin.natAdd a j) * yv (Fin.natAdd c j)))
    (fun xu xu' yv => by
      funext o
      induction o using Fin.lastCases <;>
        simp [Fin.snoc_last, Fin.snoc_castSucc, add_mul, Finset.sum_add_distrib])
    (fun r xu yv => by
      funext o
      induction o using Fin.lastCases <;>
        simp [Fin.snoc_last, Fin.snoc_castSucc, Finset.mul_sum, mul_assoc])
    (fun xu yv yv' => by
      funext o
      induction o using Fin.lastCases <;>
        simp [Fin.snoc_last, Fin.snoc_castSucc, mul_add, Finset.sum_add_distrib])
    (fun r xu yv => by
      funext o
      induction o using Fin.lastCases <;>
        simp [Fin.snoc_last, Fin.snoc_castSucc, Finset.mul_sum, mul_left_comm])

end Catalogue
