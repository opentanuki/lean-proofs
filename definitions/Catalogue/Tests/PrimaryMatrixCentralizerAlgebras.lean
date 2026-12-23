import Catalogue.PrimaryMatrixCentralizerAlgebras

/-! Checks against the records O000107 (Centralizer algebras of primary matrices), M000306, M000657,
and M000658 for `K = ℚ`, `g = y² + 1` (`d = 2`), and the exponents `(2, 1)`: the order of the ten
basis elements `y^a φ^k_ij`, and structure constants computed outside Lean from the record's rule
`(y^a φ^k_ij)(y^b φ^l_st) = δ_js y^{a+b} φ^{k+l}_it`, among them products that vanish because
`k + l ≥ λ_i` or `j ≠ s` and products reduced with `y² = -1`; the multiplication, the commutator,
and squaring on basis elements. -/

namespace Catalogue.Tests.PrimaryMatrixCentralizerAlgebras

open Catalogue OpenTanuki Polynomial Module

/-- The polynomial `y² + 1` over `ℚ`. -/
noncomputable abbrev g : ℚ[X] := X ^ 2 + 1

/-- `y² + 1` is monic. -/
theorem g_monic : g.Monic := by
  unfold g
  monicity!

/-- `1 mod (y² + 1) = 1`. -/
theorem mod_zero : (1 : ℚ[X]) %ₘ g = 1 := by
  rw [(modByMonic_eq_self_iff g_monic).mpr]
  rw [degree_one, show g.degree = 2 by unfold g; compute_degree!]
  norm_num

/-- `y² mod (y² + 1) = -1`. -/
theorem mod_two : (X ^ 2 : ℚ[X]) %ₘ g = -1 :=
  (div_modByMonic_unique 1 (-1) g_monic ⟨by ring, by
    rw [degree_neg, degree_one, show g.degree = 2 by unfold g; compute_degree!]; norm_num⟩).2

/-- The basis of the algebra for `d = 2` and the exponents `(2, 1)` (from `0`): `y^a φ^k_ij` in the
order of `a`, then `(i, j)`, then `k`. -/
example : PrimaryMatrixCentralizerAlgebras.indices 2 2 ![2, 1] =
    [(0, 0, 0, 0), (0, 0, 0, 1), (0, 0, 1, 1), (0, 1, 0, 0), (0, 1, 1, 0),
      (1, 0, 0, 0), (1, 0, 0, 1), (1, 0, 1, 1), (1, 1, 0, 0), (1, 1, 1, 0)] := by
  decide

instance : NeZero (PrimaryMatrixCentralizerAlgebras.indices 2 2 ![2, 1]).length := ⟨by decide⟩

/-- The structure constant of the basis elements with the indices `x`, `y`, `z`. -/
noncomputable abbrev T (x y z : Fin (PrimaryMatrixCentralizerAlgebras.indices 2 2 ![2, 1]).length) :
    ℚ :=
  PrimaryMatrixCentralizerAlgebras.tensor ℚ g 2 2 ![2, 1] x y z

/-- `φ^1_12 φ^0_21 = φ^1_11` (indices from `1`). -/
theorem t231 : T 2 3 1 = 1 := by
  have h1 : (PrimaryMatrixCentralizerAlgebras.indices 2 2 ![2, 1]).get 1 = (0, 0, 0, 1) := by decide
  have h2 : (PrimaryMatrixCentralizerAlgebras.indices 2 2 ![2, 1]).get 2 = (0, 0, 1, 1) := by decide
  have h3 : (PrimaryMatrixCentralizerAlgebras.indices 2 2 ![2, 1]).get 3 = (0, 1, 0, 0) := by decide
  simp only [T, PrimaryMatrixCentralizerAlgebras.tensor, h1, h2, h3]
  simp [mod_zero]

/-- The conditions `j = s`, `u = i`, `v = t`, and `m = k + l` for the indices `x`, `y`, `z`. -/
abbrev cond (x y z : Fin (PrimaryMatrixCentralizerAlgebras.indices 2 2 ![2, 1]).length) : Prop :=
  let p := (PrimaryMatrixCentralizerAlgebras.indices 2 2 ![2, 1]).get x
  let q := (PrimaryMatrixCentralizerAlgebras.indices 2 2 ![2, 1]).get y
  let o := (PrimaryMatrixCentralizerAlgebras.indices 2 2 ![2, 1]).get z
  p.2.2.1 = q.2.1 ∧ o.2.1 = p.2.1 ∧ o.2.2.1 = q.2.2.1 ∧ o.2.2.2 = p.2.2.2 + q.2.2.2

/-- `φ^0_21 φ^1_12 = φ^1_22 = 0`, since `λ_2 = 1` (indices from `1`). -/
example : ∀ z, T 3 2 z = 0 := by
  have hc : ∀ z, ¬cond 3 2 z := by decide
  intro z
  exact ite_eq_right_iff.mpr fun h => absurd h (hc z)

/-- `φ^1_11 φ^1_11 = φ^2_11 = 0`, since `λ_1 = 2`. -/
example : ∀ z, T 1 1 z = 0 := by
  have hc : ∀ z, ¬cond 1 1 z := by decide
  intro z
  exact ite_eq_right_iff.mpr fun h => absurd h (hc z)

/-- `(y φ^0_22)(y φ^0_22) = y² φ^0_22 = -φ^0_22`: the coefficients of `φ^0_22` and of `y φ^0_22`. -/
theorem t994 : T 9 9 4 = -1 ∧ T 9 9 9 = 0 := by
  have h4 : (PrimaryMatrixCentralizerAlgebras.indices 2 2 ![2, 1]).get 4 = (0, 1, 1, 0) := by decide
  have h9 : (PrimaryMatrixCentralizerAlgebras.indices 2 2 ![2, 1]).get 9 = (1, 1, 1, 0) := by decide
  simp only [T, PrimaryMatrixCentralizerAlgebras.tensor, h4, h9]
  simp [mod_two, Polynomial.coeff_one]

/-- `(y φ^1_12)(y φ^0_21) = y² φ^1_11 = -φ^1_11`. -/
example : T 7 8 1 = -1 := by
  have h1 : (PrimaryMatrixCentralizerAlgebras.indices 2 2 ![2, 1]).get 1 = (0, 0, 0, 1) := by decide
  have h7 : (PrimaryMatrixCentralizerAlgebras.indices 2 2 ![2, 1]).get 7 = (1, 0, 1, 1) := by decide
  have h8 : (PrimaryMatrixCentralizerAlgebras.indices 2 2 ![2, 1]).get 8 = (1, 1, 0, 0) := by decide
  simp only [T, PrimaryMatrixCentralizerAlgebras.tensor, h1, h7, h8]
  simp [mod_two]

/-! The maps on basis elements: the product `φ^1_12 φ^0_21` and the commutator
`[φ^1_12, φ^0_21] = φ^1_11`, at the coordinate of `φ^1_11`. -/

example : primaryMatrixCentralizerMultiplication ℚ g 2 2 ![2, 1] (StructAlg.basis 2)
    (StructAlg.basis 3) 1 = 1 := by
  rw [primaryMatrixCentralizerMultiplication, LinearMap.mul_apply', StructAlg.basis_mul_basis_apply]
  exact t231

example : primaryMatrixCentralizerCommutator ℚ g 2 2 ![2, 1] (StructAlg.basis 2)
    (StructAlg.basis 3) 1 = 1 := by
  have hc : ¬cond 3 2 1 := by decide
  have h0 : T 3 2 1 = 0 := ite_eq_right_iff.mpr fun h => absurd h hc
  simp only [primaryMatrixCentralizerCommutator, LinearMap.mk₂_apply, StructAlg.sub_apply,
    StructAlg.basis_mul_basis_apply]
  exact (congrArg₂ (· - ·) t231 h0).trans (sub_zero 1)


/-- The index in the basis of the object of the element with index `k` in the list. -/
abbrev idx (k : Fin (PrimaryMatrixCentralizerAlgebras.indices 2 2 ![2, 1]).length) :
    Fin (2 * ∑ i, ∑ j, min (![2, 1] i) (![2, 1] j)) :=
  Fin.cast (PrimaryMatrixCentralizerAlgebras.length_indices 2 2 ![2, 1]) k

/-- Squaring at the coordinates of `y φ^0_22` gives the coordinate `-1` at `φ^0_22`. -/
example : MvPolynomial.eval (Pi.single (idx 9) 1)
    (primaryMatrixCentralizerSquaring ℚ g 2 2 ![2, 1] (idx 4)) = -1 := by
  have h := eval_diagonalPolynomial (PrimaryMatrixCentralizerAlgebras.basis ℚ g 2 2 ![2, 1])
    (PrimaryMatrixCentralizerAlgebras.basis ℚ g 2 2 ![2, 1])
    (LinearMap.mul ℚ (PrimaryMatrixCentralizerAlgebras ℚ g 2 2 ![2, 1]))
    (PrimaryMatrixCentralizerAlgebras.basis ℚ g 2 2 ![2, 1] (idx 9)) (idx 4)
  rw [Basis.repr_self, Finsupp.single_eq_pi_single, LinearMap.mul_apply',
    PrimaryMatrixCentralizerAlgebras.basis, Basis.reindex_apply, Basis.repr_reindex_apply,
    StructAlg.basis_repr] at h
  rw [primaryMatrixCentralizerSquaring, PrimaryMatrixCentralizerAlgebras.basis, h]
  exact (StructAlg.basis_mul_basis_apply _ _ _).trans t994.1

end Catalogue.Tests.PrimaryMatrixCentralizerAlgebras
