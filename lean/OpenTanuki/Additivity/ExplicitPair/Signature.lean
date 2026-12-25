import OpenTanuki.Additivity.ExplicitPair.Reduction
import OpenTanuki.Algebra.VandermondeRows

/-!
# The explicit pair: rows of the signature matrices

The signature matrix of attachment `i` has `t_i` rows and `p = n_i` columns, with entries
`V_bg = ζ_b^g` at the distinct integer nodes `ζ_b = B_sig^{E_sig^b}`. The graph agreement lemma
uses that any `p` rows of `V` are linearly independent. Over a field of characteristic zero the
cast nodes stay distinct, so this follows from the general fact for Vandermonde matrices: any
`m ≤ p` rows are linearly independent, and any `p` rows form a square matrix with nonzero
determinant.
-/

namespace OpenTanuki.Additivity.ExplicitPair

open Matrix

namespace Explicit

/-- Over a field of characteristic zero, the cast signature nodes `ζ_b` of attachment `i` are
distinct. -/
theorem sigNode_cast_injective (K : Type*) [Field K] [CharZero K] (i : Fin 3) :
    Function.Injective fun b : Fin (explicitShape.t i) => ((sigNode i b : ℕ) : K) :=
  fun _ _ h => Fin.ext (sigNode_injective i (Nat.cast_injective h))

/-- Any `m ≤ n_i` rows of the signature matrix of attachment `i` are linearly independent. Let `K`
be a field of characteristic zero, `i` an attachment, and `e` an injective choice of `m` rows of
the signature matrix `V_bg = ζ_b^g`, with `m` at most the number `n_i` of columns. Then the chosen
rows are linearly independent over `K`. -/
theorem sig_rows_linearIndependent (K : Type*) [Field K] [CharZero K] (i : Fin 3) {m : ℕ}
    {e : Fin m → Fin (explicitShape.t i)} (he : Function.Injective e) (hm : m ≤ explicitShape.n i) :
    LinearIndependent K fun a => (explicitParamsIn K).V i (e a) := by
  have h := linearIndependent_vandermonde_rows (sigNode_cast_injective K i) he hm
  convert h using 1
  funext a g
  exact explicitParamsIn_V K i (e a) g

/-- Any `n_i` rows of the signature matrix of attachment `i` form a square matrix with nonzero
determinant. Let `K` be a field of characteristic zero and `e` an injective choice of `n_i` rows of
the signature matrix of attachment `i`. Then the `n_i × n_i` matrix of the chosen rows has nonzero
determinant over `K`. -/
theorem sig_rows_det_ne_zero (K : Type*) [Field K] [CharZero K] (i : Fin 3)
    {e : Fin (explicitShape.n i) → Fin (explicitShape.t i)} (he : Function.Injective e) :
    (((explicitParamsIn K).V i).submatrix e id).det ≠ 0 := by
  have hV : (explicitParamsIn K).V i = Matrix.of fun (b : Fin (explicitShape.t i))
      (g : Fin (explicitShape.n i)) => ((sigNode i b : ℕ) : K) ^ (g : ℕ) := by
    ext b g
    exact explicitParamsIn_V K i b g
  rw [hV]
  exact det_vandermonde_rows_ne_zero (sigNode_cast_injective K i) he

end Explicit

end OpenTanuki.Additivity.ExplicitPair
