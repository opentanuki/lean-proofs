import Mathlib.Data.ZMod.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi

/-! Vectorial Boolean functions in algebraic normal form: M001397 (Vectorial Boolean function). -/

namespace Catalogue

/-- The coefficient `a_{j,u} := ∑_{v ⪯ u} S(v)_j` of the monomial `x^u` in the algebraic normal
form of coordinate `j` of `S`, where `v ⪯ u` when `v_i ≤ u_i` for every `i`. -/
def anfCoeff {n m : ℕ} (S : (Fin n → ZMod 2) → (Fin m → ZMod 2)) (j : Fin m)
    (u : Fin n → ZMod 2) : ZMod 2 :=
  ∑ v ∈ Finset.univ.filter (fun v : Fin n → ZMod 2 => ∀ i, (v i).val ≤ (u i).val), S v j

/-- The vectorial Boolean function `S : K^n → K^m` over the field `K` with two elements, given by
its table, as the function computed by its algebraic normal form: coordinate `j` is
`S(x)_j := ∑_u a_{j,u} x^u` with `x^u := x_1^{u_1} ⋯ x_n^{u_n}` and
`a_{j,u} := ∑_{v ⪯ u} S(v)_j`. The record asks for `n, m ≥ 1`; the definition also accepts `0`. -/
def vectorialBooleanFunction (n m : ℕ) (S : (Fin n → ZMod 2) → (Fin m → ZMod 2)) :
    (Fin n → ZMod 2) → (Fin m → ZMod 2) :=
  fun x j => ∑ u : Fin n → ZMod 2, anfCoeff S j u * ∏ i, x i ^ (u i).val

end Catalogue
