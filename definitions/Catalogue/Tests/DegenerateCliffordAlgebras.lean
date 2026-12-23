import Catalogue.DegenerateCliffordAlgebras

/-! Checks of the degenerate Clifford algebra definitions against the records O000340, M001200,
M001201, M001202, M001203, M001204, M001205, M001606, and M001607, on `Cl_{1,1,1}`, whose first
generator squares to `0`, second to `1`, and third to `-1`. The expected values are computed
outside Lean from the records' formulas on subsets: the full table of structure constants, the
product, square, outer product, and inner product of two sample elements, the reversion signs, the
sandwich product of a sample even element and vector, and the squared bulk norm. The inverse is
checked on the dual numbers `Cl_{0,0,1}`, where `(a + b e_1)⁻¹ = a⁻¹ - b a⁻² e_1`, and on
`Cl_{0,1,1}`, whose blades anticommute. -/

namespace Catalogue.Tests.DegenerateCliffordAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- A sample element `x` of `Cl_{1,1,1}(ℤ)`. -/
abbrev x : Fin 8 → ℤ := ![1, 2, -1, 3, 0, 2, -2, 1]

/-- A sample element `y` of `Cl_{1,1,1}(ℤ)`. -/
abbrev y : Fin 8 → ℤ := ![2, -1, 1, 0, 3, 1, 1, -1]

/-! The structure constants of `Cl_{1,1,1}(ℤ)`. -/

example : DegenerateCliffordAlgebras.tensor 1 1 1 ℤ = fun a b c =>
    (![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0]], ![![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]] : Fin 8 → Fin 8 → Fin 8 → ℤ) a b c := by
  decide +kernel

/-! The identity `1 = e_∅` acts as the identity on `x`, and for `r = 0` the algebra is `Cl_{p,q}`. -/

example : StructAlg.equivFun ((1 : DegenerateCliffordAlgebras 1 1 1 ℤ) * StructAlg.equivFun.symm x) = x := by
  have h1 : (1 : DegenerateCliffordAlgebras 1 1 1 ℤ) = StructAlg.equivFun.symm (Pi.single 0 1) :=
    StructAlg.ext fun k => by
      rw [show (1 : DegenerateCliffordAlgebras 1 1 1 ℤ) = StructAlg.basis ⟨0, Nat.two_pow_pos _⟩ from rfl,
        StructAlg.basis_apply]
      simp [Pi.single_apply, eq_comm]
  rw [h1]
  decide +kernel

example : DegenerateCliffordAlgebras.tensor 2 1 0 ℤ = CliffordAlgebras.tensor 2 1 ℤ := by
  decide

/-! The product, squaring, outer product, and inner product of `x` and `y`. -/

example : StructAlg.equivFun (degenerateCliffordProduct 1 1 1 ℤ (StructAlg.equivFun.symm x)
    (StructAlg.equivFun.symm y)) = ![-1, 3, 5, 8, 4, 12, -6, 13] := by
  decide

example : ∀ k, eval x (degenerateCliffordSquaring 1 1 1 ℤ k) = (![6, 0, -2, 6, 0, 6, -4, -2] : Fin 8 → ℤ) k := by
  have key : ∀ k : Fin 8, (StructAlg.equivFun.symm x * StructAlg.equivFun.symm x :
      DegenerateCliffordAlgebras 1 1 1 ℤ) k = (![6, 0, -2, 6, 0, 6, -4, -2] : Fin 8 → ℤ) k := by
    decide +kernel
  intro k
  exact (eval_diagonalPolynomial (DegenerateCliffordAlgebras.basis 1 1 1 ℤ)
    (DegenerateCliffordAlgebras.basis 1 1 1 ℤ) (LinearMap.mul ℤ _) (StructAlg.equivFun.symm x) k).trans
    (key k)

example : StructAlg.equivFun (degenerateCliffordOuterProduct 1 1 1 ℤ (StructAlg.equivFun.symm x)
    (StructAlg.equivFun.symm y)) = ![2, 3, -1, 7, 3, 11, -6, 13] := by
  decide

example : StructAlg.equivFun (degenerateCliffordInnerProduct 1 1 1 ℤ (StructAlg.equivFun.symm x)
    (StructAlg.equivFun.symm y)) = ![-1, 3, 5, 3, 4, 3, -3, 1] := by
  decide

/-! The reversion multiplies the blades by `![1, 1, 1, -1, 1, -1, -1, -1]`. -/

example (z : DegenerateCliffordAlgebras 1 1 1 ℤ) (a : Fin 8) :
    degenerateCliffordReversion 1 1 1 ℤ z a = (![1, 1, 1, -1, 1, -1, -1, -1] : Fin 8 → ℤ) a * z a := by
  rw [degenerateCliffordReversion_apply]
  congr 1
  revert a
  decide

/-! The sandwich product of `V = 2 + e_{12} - e_{13} + 3 e_{23}` and `v = e_1 - 2 e_2 + 3 e_3`. -/

example : ∀ i, eval (![2, 1, -1, 3, 1, -2, 3] : Fin 7 → ℤ) (degenerateCliffordSandwichProduct 1 1 1 ℤ i) =
    (![-7, -62, 63] : Fin 3 → ℤ) i := by
  intro i
  refine (eval_degenerateCliffordSandwichProduct _ i).trans ?_
  revert i
  decide +kernel

/-! The squared bulk norm of `x`. -/

example : eval x (degenerateCliffordSquaredBulkNorm 1 1 1 ℤ 0) = -2 := by
  simp only [degenerateCliffordSquaredBulkNorm, map_sum, apply_ite (eval x), map_mul, eval_C,
    map_pow, eval_X, map_zero]
  decide

/-! The inverse in the dual numbers `Cl_{0,0,1}(F)`: `(a + b e_1)⁻¹ = a⁻¹ - b a⁻² e_1`. -/

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    degenerateCliffordInverse 0 0 1 F = ![(vars 2 F 0)⁻¹, -vars 2 F 1 / vars 2 F 0 ^ 2] := by
  have hZ : ∀ a b c, DegenerateCliffordAlgebras.tensor 0 0 1 ℤ a b c =
      (![![![1, 0], ![0, 1]], ![![0, 1], ![0, 0]]] : Fin 2 → Fin 2 → Fin 2 → ℤ) a b c := by
    decide
  have hT : ∀ a b c, DegenerateCliffordAlgebras.tensor 0 0 1 F a b c =
      ((![![![1, 0], ![0, 1]], ![![0, 1], ![0, 0]]] : Fin 2 → Fin 2 → Fin 2 → ℤ) a b c : F) := by
    intro a b c
    rw [← DegenerateCliffordAlgebras.map_tensor (Int.castRingHom F), hZ, eq_intCast]
  have h1 : ∀ a, (DegenerateCliffordAlgebras.basis 0 0 1 F).repr 1 a = ![1, 0] a := by
    intro a
    rw [DegenerateCliffordAlgebras.basis_repr]
    fin_cases a <;> simp [StructAlg.basis_apply, show (1 : DegenerateCliffordAlgebras 0 0 1 F) =
      StructAlg.basis ⟨0, Nat.two_pow_pos _⟩ from rfl]
  have hv : vars 2 F 0 ≠ 0 := by
    intro h
    simp [StraightLine.Division.vars] at h
  funext o
  simp only [degenerateCliffordInverse, inverseRational,
    DegenerateCliffordAlgebras.structureTensor_basis, hT, h1]
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two]
  fin_cases o <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp

/-! The inverse in `Cl_{0,1,1}(F)`, with `e_1^2 = 0`, `e_2^2 = -1`, and anticommuting blades: `(a + b e_1 + c e_2 + d e_{12})⁻¹ = (a - b e_1 - c e_2 - d e_{12}) / (a^2 + c^2)`, computed outside Lean by solving `L_x y = u`. -/

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    degenerateCliffordInverse 0 1 1 F = ![vars 4 F 0 / (vars 4 F 0 ^ 2 + vars 4 F 2 ^ 2), -vars 4 F 1 / (vars 4 F 0 ^ 2 + vars 4 F 2 ^ 2),
      -vars 4 F 2 / (vars 4 F 0 ^ 2 + vars 4 F 2 ^ 2), -vars 4 F 3 / (vars 4 F 0 ^ 2 + vars 4 F 2 ^ 2)] := by
  have hZ : ∀ a b c, DegenerateCliffordAlgebras.tensor 0 1 1 ℤ a b c =
      (![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 0, 0, -1], ![-1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 0]]] : Fin 4 → Fin 4 → Fin 4 → ℤ) a b c := by
    decide
  have hT : ∀ a b c, DegenerateCliffordAlgebras.tensor 0 1 1 F a b c =
      ((![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, 0], ![0, 0, 0, 0], ![0, 0, 0, 1], ![0, 0, 0, 0]], ![![0, 0, 1, 0], ![0, 0, 0, -1], ![-1, 0, 0, 0], ![0, 1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, 0, 0], ![0, -1, 0, 0], ![0, 0, 0, 0]]] : Fin 4 → Fin 4 → Fin 4 → ℤ) a b c : F) := by
    intro a b c
    rw [← DegenerateCliffordAlgebras.map_tensor (Int.castRingHom F), hZ, eq_intCast]
  have h1 : ∀ a, (DegenerateCliffordAlgebras.basis 0 1 1 F).repr 1 a = ![1, 0, 0, 0] a := by
    intro a
    rw [DegenerateCliffordAlgebras.basis_repr]
    fin_cases a <;> simp [StructAlg.basis_apply, show (1 : DegenerateCliffordAlgebras 0 1 1 F) =
      StructAlg.basis ⟨0, Nat.two_pow_pos _⟩ from rfl]
  have hN : vars 4 F 0 ^ 2 + vars 4 F 2 ^ 2 ≠ 0 := by
    intro h
    have h' : (X 0 ^ 2 + X 2 ^ 2 : MvPolynomial (Fin 4) F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 4) F) (RatFun 4 F)
      simpa [StraightLine.Division.vars] using h
    have := congrArg (eval ![1, 0, 0, 0]) h'
    simp at this
  refine inverseRational_eq_of_mulVec _ _ ?_
  funext o
  simp only [DegenerateCliffordAlgebras.structureTensor_basis, hT, h1]
  fin_cases o <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> field_simp <;> ring

end Catalogue.Tests.DegenerateCliffordAlgebras
