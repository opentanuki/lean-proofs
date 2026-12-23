import OpenTanuki.Catalogue.StructuredProducts

/-! Quadratic maps given by an integer table of coefficients, where output `o` is
`∑ u v, Q u v o · x_u x_v`. Each product `x_u x_v` with a nonzero coefficient in some output is
computed once, and the outputs are linear combinations of these products, so the number of such
pairs `(u, v)` bounds the multiplicative complexity. The file defines the Gram products `AAᵀ` of a
dense and of an upper triangular matrix, with outputs on and above the diagonal. -/

namespace OpenTanuki

open Finset MvPolynomial StraightLine

namespace Quadratic

variable {N k : ℕ}

/-- The quadratic map with integer coefficient table `Q`. -/
noncomputable def polynomial (R : Type*) [CommRing R] (Q : Fin N → Fin N → Fin k → ℤ) :
    Fin k → MvPolynomial (Fin N) R :=
  fun o => ∑ u, ∑ v, (Q u v o : R) • (X u * X v)

/-- The multiplicative complexity of a quadratic map is at most the number of pairs `(u, v)`
whose coefficient is nonzero in some output. -/
theorem multiplicativeComplexity_polynomial_le (R : Type*) [CommRing R]
    (Q : Fin N → Fin N → Fin k → ℤ) :
    multiplicativeComplexity (polynomial R Q) ≤
      (univ.filter fun uv : Fin N × Fin N => ∃ o, Q uv.1 uv.2 o ≠ 0).card := by
  classical
  let S := univ.filter fun uv : Fin N × Fin N => ∃ o, Q uv.1 uv.2 o ≠ 0
  let P : Program R N N := .input
  have hX (u : Fin N) : (X u : MvPolynomial (Fin N) R) ∈ P.valueSpan :=
    Submodule.subset_span ⟨u, rfl⟩
  obtain ⟨l, Q', hc, -, hprod⟩ := Program.exists_products S P (fun uv => X uv.1)
    (fun uv => X uv.2) (fun uv _ => hX uv.1) (fun uv _ => hX uv.2)
  have hout (o : Fin k) : polynomial R Q o ∈ Q'.valueSpan := by
    refine Q'.valueSpan.sum_mem fun u _ => Q'.valueSpan.sum_mem fun v _ => ?_
    by_cases h : Q u v o = 0
    · rw [h, Int.cast_zero, zero_smul]
      exact Q'.valueSpan.zero_mem
    · exact Q'.valueSpan.smul_mem _ (hprod (u, v) (mem_filter.mpr ⟨mem_univ _, o, h⟩))
  obtain ⟨l', T, outs, hT, hcomp⟩ := Q'.exists_append_outputs (polynomial R Q) hout
  refine (complexity_le_cost hcomp).trans ?_
  rw [Program.cost_append, hT, Nat.add_zero]
  simpa only [P, Program.cost, Nat.zero_add] using hc

/-- The Gram product `AAᵀ` of a dense `n × p` matrix with entries in row-major order, with
output `o` the entry at the `o`-th position on or above the diagonal in row-major order. -/
def gramDense (n p : ℕ) : Fin (n * p) → Fin (n * p) → Fin (Structured.upperPositions n).length → ℤ :=
  fun u v o =>
    if (finProdFinEquiv.symm u).2 = (finProdFinEquiv.symm v).2 ∧
        (finProdFinEquiv.symm u).1 = (Structured.upperPositions n)[o].1 ∧
        (finProdFinEquiv.symm v).1 = (Structured.upperPositions n)[o].2 then 1 else 0

/-- The Gram product `UUᵀ` of an upper triangular `n × n` matrix with entries on and above the
diagonal in row-major order, with outputs on and above the diagonal in row-major order. -/
def gramUpper (n : ℕ) :
    Fin (Structured.upperPositions n).length → Fin (Structured.upperPositions n).length →
      Fin (Structured.upperPositions n).length → ℤ :=
  fun u v o =>
    if (Structured.upperPositions n)[u].2 = (Structured.upperPositions n)[v].2 ∧
        (Structured.upperPositions n)[u].1 = (Structured.upperPositions n)[o].1 ∧
        (Structured.upperPositions n)[v].1 = (Structured.upperPositions n)[o].2 then 1 else 0

end Quadratic

end OpenTanuki
