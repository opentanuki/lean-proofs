import Catalogue.TetrahedralNicholsAlgebra
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime

/-! Checks of the definitions of the Nichols algebra of the tetrahedral rack against the records
O000275, M000525, M000837, M000838, and M000839, over `ZMod 5`. With `a`, `c`, `d` the basis
elements of indices `12`, `6`, `1` and `b = a + (b - a)`, the quadratic defining relations hold in
the structure constants, and every basis element other than `1` is the product of the basis
element obtained by removing its last factor and that factor (`d`, `y`, `c`, `a`, or `b - a`), so
that the basis elements are the record's products `(b - a)^{n_1} a^{n_2} c^{n_3} y^{n_4} d^{n_5}`,
bracketed from the left. The commutator `[d, a] = da - ad` was computed outside Lean from the
degree-two words modulo the quadratic relations. The chain `s^(k+1) = s^k s` for `s = a + b + c` checks
`(a + b + c)^6 = 0`. For the comultiplication, the twisting follows the record's example
`g_a · b = -c`; the terms of `Δ(ba)`, the expansion of `y`, and the value of `Δ(ac)`, computed outside
Lean in the braided tensor product, are checked. -/

namespace Catalogue.Tests.TetrahedralNicholsAlgebra

open Catalogue OpenTanuki MvPolynomial Module HopfQuiverLocal TetrahedralNicholsAlgebra

private instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

/-- The relation `a^2 = 0`. -/
example : ∀ k : Fin 72, 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 12 12 k = 0 := by
  decide +kernel

/-- The relation `b^2 = 0`. -/
example : ∀ k : Fin 72, 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 12 12 k + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 12 24 k + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 24 12 k + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 24 24 k = 0 := by
  decide +kernel

/-- The relation `c^2 = 0`. -/
example : ∀ k : Fin 72, 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 6 6 k = 0 := by
  decide +kernel

/-- The relation `d^2 = 0`. -/
example : ∀ k : Fin 72, 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 1 1 k = 0 := by
  decide +kernel

/-- The relation `ab+bc+ca = 0`. -/
example : ∀ k : Fin 72, 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 12 12 k + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 12 24 k + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 12 6 k + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 24 6 k + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 6 12 k = 0 := by
  decide +kernel

/-- The relation `ac+cd+da = 0`. -/
example : ∀ k : Fin 72, 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 12 6 k + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 6 1 k + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 1 12 k = 0 := by
  decide +kernel

/-- The relation `ad+ba+db = 0`. -/
example : ∀ k : Fin 72, 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 12 1 k + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 12 12 k + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 24 12 k + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 1 12 k + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 1 24 k = 0 := by
  decide +kernel

/-- The relation `bd+cb+dc = 0`. -/
example : ∀ k : Fin 72, 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 12 1 k + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 24 1 k + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 6 12 k + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 6 24 k + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 1 6 k = 0 := by
  decide +kernel

/-- The index of the basis element obtained by removing the last factor of the basis element with
index `t + 1`. -/
private def prefixIndex : List ℕ := [0, 0, 2, 2, 4, 0, 6, 6, 8, 8, 10, 0, 12, 12, 14, 14, 16, 12, 18, 18, 20, 20, 22, 0, 24, 24, 26, 26, 28, 24, 30, 30, 32, 32, 34, 24, 36, 36, 38, 38, 40, 36, 42, 42, 44, 44, 46, 24, 48, 48, 50, 50, 52, 48, 54, 54, 56, 56, 58, 48, 60, 60, 62, 62, 64, 60, 66, 66, 68, 68, 70]

/-- The index of the last factor of the basis element with index `t + 1`. -/
private def factorIndex : List ℕ := [1, 2, 1, 2, 1, 6, 1, 2, 1, 2, 1, 12, 1, 2, 1, 2, 1, 6, 1, 2, 1, 2, 1, 24, 1, 2, 1, 2, 1, 6, 1, 2, 1, 2, 1, 12, 1, 2, 1, 2, 1, 6, 1, 2, 1, 2, 1, 24, 1, 2, 1, 2, 1, 6, 1, 2, 1, 2, 1, 12, 1, 2, 1, 2, 1, 6, 1, 2, 1, 2, 1]

example : ∀ t : Fin 71, ∀ k : Fin 72,
    TetrahedralNicholsAlgebra.tensor (ZMod 5) (Fin.ofNat 72 (prefixIndex.getD t 0)) (Fin.ofNat 72 (factorIndex.getD t 0)) k =
      if (k : ℕ) = t + 1 then 1 else 0 := by
  decide +kernel

/-! The commutator `[d, a] = da - ad = -(cd + ad + ac)` (indices `7`, `13`, `18`): computed outside Lean by
linear algebra on the words of length two modulo the quadratic relations, independently of the
table. -/

example : ∀ k : Fin 72, TetrahedralNicholsAlgebra.tensor (ZMod 5) 1 12 k - TetrahedralNicholsAlgebra.tensor (ZMod 5) 12 1 k =
    if (k : ℕ) = 7 ∨ (k : ℕ) = 13 ∨ (k : ℕ) = 18 then -1 else 0 := by
  decide +kernel

/-! The comultiplication: `g_a · b = -c` as in the record, the terms of `Δ(ba)`
(`ba ⊗ 1 + b ⊗ a - (g_b · a) ⊗ b … `, with `g_b · a = -d`), and the expansion of `y`. -/

example : act [0] 1 = (-1, 2) := by decide

example : coprodTerms [] [1, 0] = [(1, [], [1, 0]), (-1, [3], [1]), (1, [1], [0]), (1, [1, 0], [])] := by
  decide

example : expansion 0 0 0 1 0 = [(1, [0, 2]), (1, [2, 1]), (1, [1, 0])] := by decide

example : expansion 1 1 0 0 0 = [(1, [1, 0]), (-1, [0, 0])] := by decide

/-! The relation `(a + b + c)^6 = 0`, bracketed from the left: with `s = a + b + c = 2a + (b - a) + c`, the
coordinates of `s^(k+1) = s^k s` for `k = 1, …, 5` are those computed outside Lean, the last being `0`. -/

example : ∀ o : Fin 72, 4 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 12 12 o + 2 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 12 24 o + 2 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 12 6 o + 2 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 24 12 o + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 24 24 o + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 24 6 o + 2 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 6 12 o + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 6 24 o + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 6 6 o =
    if o = 2 then 1 else 0 := by
  decide +kernel

example : ∀ o : Fin 72, 2 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 2 12 o + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 2 24 o + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 2 6 o =
    if o = 8 then 1 else if o = 14 then 2 else if o = 26 then 1 else 0 := by
  decide +kernel

example : ∀ o : Fin 72, 2 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 8 12 o + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 8 24 o + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 8 6 o + 4 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 14 12 o + 2 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 14 24 o + 2 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 14 6 o + 2 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 26 12 o + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 26 24 o + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 26 6 o =
    if o = 4 then 1 else 0 := by
  decide +kernel

example : ∀ o : Fin 72, 2 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 4 12 o + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 4 24 o + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 4 6 o =
    if o = 16 then 2 else if o = 28 then 1 else if o = 10 then 1 else 0 := by
  decide +kernel

example : ∀ o : Fin 72, 4 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 16 12 o + 2 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 16 24 o + 2 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 16 6 o + 2 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 28 12 o + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 28 24 o + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 28 6 o + 2 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 10 12 o + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 10 24 o + 1 * TetrahedralNicholsAlgebra.tensor (ZMod 5) 10 6 o =
    0 := by
  decide +kernel

/-! The identity `1` is a left identity, and `a · c` is the basis element `ac` (index `18`). -/

private theorem one_mul' (x : TetrahedralNicholsAlgebra (ZMod 5)) :
    TetrahedralNicholsAlgebra.basis (ZMod 5) 0 * x = x := by
  rw [TetrahedralNicholsAlgebra.basis]
  exact StructAlg.basis_mul_of_tensor (T := TetrahedralNicholsAlgebra.tensor (ZMod 5)) (by decide +kernel) x

private theorem a_mul_c : TetrahedralNicholsAlgebra.basis (ZMod 5) 12 * TetrahedralNicholsAlgebra.basis (ZMod 5) 6 =
    TetrahedralNicholsAlgebra.basis (ZMod 5) 18 := by
  refine StructAlg.ext fun k => ?_
  rw [TetrahedralNicholsAlgebra.basis, StructAlg.basis_mul_basis_apply, StructAlg.basis_apply]
  revert k
  decide +kernel

/-! The multiplication map on `a` and `c`. -/

example : tetrahedralNicholsMultiplication (ZMod 5) (TetrahedralNicholsAlgebra.basis (ZMod 5) 12)
    (TetrahedralNicholsAlgebra.basis (ZMod 5) 6) = TetrahedralNicholsAlgebra.basis (ZMod 5) 18 := by
  rw [tetrahedralNicholsMultiplication, LinearMap.mul_apply', a_mul_c]

/-! The comultiplication applied to `ac`: in the braided tensor product
`(a ⊗ 1 + 1 ⊗ a)(c ⊗ 1 + 1 ⊗ c) = ac ⊗ 1 + a ⊗ c + (g_a · c) ⊗ a + 1 ⊗ ac` with `g_a · c = -d`, so the
coefficients of `ac ⊗ 1`, `a ⊗ c`, `d ⊗ a`, and `1 ⊗ ac` are `1`, `1`, `-1`, and `1`. -/

example : ∀ j k : Fin 72, (tensorSquareBasis (TetrahedralNicholsAlgebra.basis (ZMod 5))).repr
    (tetrahedralNicholsComultiplication (ZMod 5) (TetrahedralNicholsAlgebra.basis (ZMod 5) 18))
      (finProdFinEquiv (j, k)) =
      if (j, k) = (18, 0) ∨ (j, k) = (12, 6) ∨ (j, k) = (0, 18) then 1 else if (j, k) = (1, 12) then -1 else 0 := by
  have hn : exponents ((18 : Fin 72) : ℕ) = (0, 1, 1, 0, 0) := by decide
  have he : expansion 0 1 1 0 0 = [(1, [0, 2])] := by decide
  have ht : coprodTerms [] [0, 2] = [(1, [], [0, 2]), (-1, [3], [0]), (1, [0], [2]), (1, [0, 2], [])] := by decide
  have hw : ∀ w : List (Fin 4), evalWord (ZMod 5) w = w.foldl (fun x l => x * letter (ZMod 5) l)
      (TetrahedralNicholsAlgebra.basis (ZMod 5) 0) := fun _ => rfl
  have hl0 : letter (ZMod 5) 0 = TetrahedralNicholsAlgebra.basis (ZMod 5) 12 := rfl
  have hl2 : letter (ZMod 5) 2 = TetrahedralNicholsAlgebra.basis (ZMod 5) 6 := rfl
  have hl3 : letter (ZMod 5) 3 = TetrahedralNicholsAlgebra.basis (ZMod 5) 1 := rfl
  intro j k
  rw [← Basis.coord_apply, tetrahedralNicholsComultiplication, Basis.constr_basis]
  simp only [hn, he, ht, hw, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.foldl_cons,
    List.foldl_nil, hl0, hl2, hl3, one_mul', a_mul_c, add_zero, map_add, map_smul]
  simp only [Basis.coord_apply, tensorSquareBasis_repr_tmul, Basis.repr_self, Finsupp.single_apply, smul_eq_mul]
  revert j k
  decide +kernel

/-! Squaring: the coordinate at `y^2` (index `4`) of the square of `y` (index `2`) is `1`. -/

example : MvPolynomial.eval (fun i : Fin 72 => if i = 2 then (1 : ZMod 5) else 0)
    (tetrahedralNicholsSquaring (ZMod 5) 4) = 1 := by
  rw [tetrahedralNicholsSquaring, TetrahedralNicholsAlgebra.basis,
    eval_diagonalPolynomial_structAlg (T := TetrahedralNicholsAlgebra.tensor (ZMod 5))
      (fun i : Fin 72 => if i = 2 then (1 : ZMod 5) else 0)]
  decide +kernel

end Catalogue.Tests.TetrahedralNicholsAlgebra
