import Catalogue.EvenCliffordAlgebras

/-! Checks of the even Clifford algebra definitions against the records O000341, M001206, M001207,
M001208, M001608, and M001609, on `Cl⁺_{2,1,1}`, whose first generator squares to `0`, next two
to `1`, and last to `-1`. Its basis is `1, e_{12}, e_{13}, e_{23}, e_{14}, e_{24}, e_{34}, e_{1234}`,
whose indices among all blades are `0, 3, 5, 6, 9, 10, 12, 15`. The expected values are computed
outside Lean from the records' formulas on subsets: the full table of structure constants, the
product and square of sample elements, the reversion signs, and the squared norm. The inverse is
checked on `Cl⁺_{0,2,0}`, the complex numbers with `i = e_{12}`, and on `Cl⁺_{3,0,0}`, the
quaternions. -/

namespace Catalogue.Tests.EvenCliffordAlgebras

open Catalogue OpenTanuki MvPolynomial Module

/-- A sample element `x` of `Cl⁺_{2,1,1}(ℤ)`. -/
abbrev x : Fin 8 → ℤ := ![1, 2, -1, 3, 2, -2, 1, 1]

/-- A sample element `y` of `Cl⁺_{2,1,1}(ℤ)`. -/
abbrev y : Fin 8 → ℤ := ![2, -1, 1, 0, 3, 1, 1, -1]

/-! The indices of the blades of even grade of `Cl_{2,1,1}`. -/

example : (List.finRange 8).map (fun k => Blade.even 4 k) = [0, 3, 5, 6, 9, 10, 12, 15] := by
  decide

/-! The structure constants of `Cl⁺_{2,1,1}(ℤ)`. -/

example : EvenCliffordAlgebras.tensor 2 1 1 ℤ = fun a b c =>
    (![![![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1]], ![![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![-1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, -1, 0], ![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0]], ![![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 1, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 1, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -1], ![0, 0, 0, 0, 0, 0, 1, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 1, 0], ![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 0, 0, -1, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0]], ![![0, 0, 0, 0, 0, 0, 0, 1], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, -1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0], ![0, 1, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 0]]] : Fin 8 → Fin 8 → Fin 8 → ℤ) a b c := by
  decide +kernel

/-! The identity `1 = e_∅` acts as the identity on `x`. -/

example : StructAlg.equivFun ((1 : EvenCliffordAlgebras 2 1 1 ℤ) * StructAlg.equivFun.symm x) = x := by
  have h1 : (1 : EvenCliffordAlgebras 2 1 1 ℤ) = StructAlg.equivFun.symm (Pi.single 0 1) :=
    StructAlg.ext fun k => by
      rw [show (1 : EvenCliffordAlgebras 2 1 1 ℤ) = StructAlg.basis ⟨0, Nat.two_pow_pos _⟩ from rfl,
        StructAlg.basis_apply]
      simp [Pi.single_apply, eq_comm]
  rw [h1]
  decide +kernel

/-! The product and the square. -/

example : StructAlg.equivFun (evenCliffordProduct 2 1 1 ℤ (StructAlg.equivFun.symm x)
    (StructAlg.equivFun.symm y)) = ![1, 14, -2, 3, 8, 0, 0, 14] := by
  decide

example : ∀ k, eval x (evenCliffordSquaring 2 1 1 ℤ k) = (![-3, 6, 2, 6, -2, -4, 2, 14] : Fin 8 → ℤ) k := by
  have key : ∀ k : Fin 8, (StructAlg.equivFun.symm x * StructAlg.equivFun.symm x :
      EvenCliffordAlgebras 2 1 1 ℤ) k = (![-3, 6, 2, 6, -2, -4, 2, 14] : Fin 8 → ℤ) k := by
    decide +kernel
  intro k
  exact (eval_diagonalPolynomial (EvenCliffordAlgebras.basis 2 1 1 ℤ)
    (EvenCliffordAlgebras.basis 2 1 1 ℤ) (LinearMap.mul ℤ _) (StructAlg.equivFun.symm x) k).trans
    (key k)

/-! The reversion multiplies the blades by `![1, -1, -1, -1, -1, -1, -1, 1]`. -/

example (z : EvenCliffordAlgebras 2 1 1 ℤ) (a : Fin 8) :
    evenCliffordReversion 2 1 1 ℤ z a = (![1, -1, -1, -1, -1, -1, -1, 1] : Fin 8 → ℤ) a * z a := by
  rw [evenCliffordReversion_apply]
  congr 1
  revert a
  decide

/-! The squared norm of `x`. -/

example : eval x (evenCliffordSquaredNorm 2 1 1 ℤ 0) = 5 := by
  simp only [evenCliffordSquaredNorm, map_sum, map_mul, eval_C, map_pow, eval_X]
  decide

/-! The inverse in `Cl⁺_{0,2,0}(F)`: `(a + b e_{12})⁻¹ = (a - b e_{12}) / (a^2 + b^2)`. -/

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    evenCliffordInverse 0 2 0 F = ![vars 2 F 0 / (vars 2 F 0 ^ 2 + vars 2 F 1 ^ 2),
      -vars 2 F 1 / (vars 2 F 0 ^ 2 + vars 2 F 1 ^ 2)] := by
  have hZ : ∀ a b c, EvenCliffordAlgebras.tensor 0 2 0 ℤ a b c =
      (![![![1, 0], ![0, 1]], ![![0, 1], ![-1, 0]]] : Fin 2 → Fin 2 → Fin 2 → ℤ) a b c := by
    decide
  have hT : ∀ a b c, EvenCliffordAlgebras.tensor 0 2 0 F a b c =
      ((![![![1, 0], ![0, 1]], ![![0, 1], ![-1, 0]]] : Fin 2 → Fin 2 → Fin 2 → ℤ) a b c : F) := by
    intro a b c
    rw [← EvenCliffordAlgebras.map_tensor (Int.castRingHom F), hZ, eq_intCast]
  have h1 : ∀ a, (EvenCliffordAlgebras.basis 0 2 0 F).repr 1 a = ![1, 0] a := by
    intro a
    rw [EvenCliffordAlgebras.basis_repr]
    fin_cases a <;> simp [StructAlg.basis_apply, show (1 : EvenCliffordAlgebras 0 2 0 F) =
      StructAlg.basis ⟨0, Nat.two_pow_pos _⟩ from rfl]
  have hN : vars 2 F 0 ^ 2 + vars 2 F 1 ^ 2 ≠ 0 := by
    intro h
    have h' : (X 0 ^ 2 + X 1 ^ 2 : MvPolynomial (Fin 2) F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 2) F) (RatFun 2 F)
      simpa [StraightLine.Division.vars] using h
    have := congrArg (eval ![1, 0]) h'
    simp at this
  funext o
  simp only [evenCliffordInverse, inverseRational, EvenCliffordAlgebras.structureTensor_basis, hT,
    h1]
  rw [Matrix.inv_def, Matrix.adjugate_fin_two, Matrix.det_fin_two]
  fin_cases o <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> field_simp

/-! The inverse in `Cl⁺_{3,0,0}(F)`, the quaternions with basis `1, e_{12}, e_{13}, e_{23}`: `x⁻¹ = (a - b e_{12} - c e_{13} - d e_{23}) / (a^2 + b^2 + c^2 + d^2)`, computed outside Lean by solving `L_x y = u`. -/

open StraightLine.Division (vars RatFun) in
example (F : Type*) [Field F] :
    evenCliffordInverse 3 0 0 F = ![vars 4 F 0 / (vars 4 F 0 ^ 2 + vars 4 F 1 ^ 2 + vars 4 F 2 ^ 2 + vars 4 F 3 ^ 2), -vars 4 F 1 / (vars 4 F 0 ^ 2 + vars 4 F 1 ^ 2 + vars 4 F 2 ^ 2 + vars 4 F 3 ^ 2),
      -vars 4 F 2 / (vars 4 F 0 ^ 2 + vars 4 F 1 ^ 2 + vars 4 F 2 ^ 2 + vars 4 F 3 ^ 2), -vars 4 F 3 / (vars 4 F 0 ^ 2 + vars 4 F 1 ^ 2 + vars 4 F 2 ^ 2 + vars 4 F 3 ^ 2)] := by
  have hZ : ∀ a b c, EvenCliffordAlgebras.tensor 3 0 0 ℤ a b c =
      (![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]], ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0]]] : Fin 4 → Fin 4 → Fin 4 → ℤ) a b c := by
    decide
  have hT : ∀ a b c, EvenCliffordAlgebras.tensor 3 0 0 F a b c =
      ((![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]], ![![0, 1, 0, 0], ![-1, 0, 0, 0], ![0, 0, 0, -1], ![0, 0, 1, 0]], ![![0, 0, 1, 0], ![0, 0, 0, 1], ![-1, 0, 0, 0], ![0, -1, 0, 0]], ![![0, 0, 0, 1], ![0, 0, -1, 0], ![0, 1, 0, 0], ![-1, 0, 0, 0]]] : Fin 4 → Fin 4 → Fin 4 → ℤ) a b c : F) := by
    intro a b c
    rw [← EvenCliffordAlgebras.map_tensor (Int.castRingHom F), hZ, eq_intCast]
  have h1 : ∀ a, (EvenCliffordAlgebras.basis 3 0 0 F).repr 1 a = ![1, 0, 0, 0] a := by
    intro a
    rw [EvenCliffordAlgebras.basis_repr]
    fin_cases a <;> simp [StructAlg.basis_apply, show (1 : EvenCliffordAlgebras 3 0 0 F) =
      StructAlg.basis ⟨0, Nat.two_pow_pos _⟩ from rfl]
  have hN : vars 4 F 0 ^ 2 + vars 4 F 1 ^ 2 + vars 4 F 2 ^ 2 + vars 4 F 3 ^ 2 ≠ 0 := by
    intro h
    have h' : (X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2 + X 3 ^ 2 : MvPolynomial (Fin 4) F) = 0 := by
      apply IsFractionRing.injective (MvPolynomial (Fin 4) F) (RatFun 4 F)
      simpa [StraightLine.Division.vars] using h
    have := congrArg (eval ![1, 0, 0, 0]) h'
    simp at this
  refine inverseRational_eq_of_mulVec _ _ ?_
  funext o
  simp only [EvenCliffordAlgebras.structureTensor_basis, hT, h1]
  fin_cases o <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four] <;> field_simp <;> ring

end Catalogue.Tests.EvenCliffordAlgebras
