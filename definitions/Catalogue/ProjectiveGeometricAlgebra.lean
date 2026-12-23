import Catalogue.DegenerateCliffordAlgebras

/-! Projective geometric algebra and its maps: O000345 (Projective geometric algebra), M001231
(product), M001232 (squaring), M001233 (reversion), M001234 (outer product), M001235 (inner
product), M001236 (regressive product), M001237 (Motor sandwich product on planes), M001238 (Motor
sandwich product on points), M001616 (squared bulk norm), and M001617 (inverse).

Projective geometric algebra is the degenerate Clifford algebra `Cl_{3,0,1}(R)` of
`Catalogue.DegenerateCliffordAlgebras`, whose null generator comes first: the generator `e_s` of
the record, `s ∈ {0, 1, 2, 3}`, is the generator `e_{s+1}` there, so that the blade `e_S` has the
same index `∑ s ∈ S, 2^s`. Its structure constants are `e_S e_T = (-1)^N(S, T) ε(S ∩ T) e_{S △ T}`
with `ε_0 = 0` and `ε_1 = ε_2 = ε_3 = 1` (`ProjectiveGeometricAlgebra.structureTensor_basis`), and
its product, squaring, reversion, outer and inner products, squared bulk norm, and the sandwich
product on planes are those of `Cl_{3,0,1}(R)`. A motor is given by its coordinates in the even
blades `1, e_{01}, e_{02}, e_{12}, e_{03}, e_{13}, e_{23}, e_{0123}`, a plane by its coordinates in
`e_0, e_1, e_2, e_3`, and a point by its coordinates in the trivectors `e_{012}, e_{013}, e_{023},
e_{123}`, whose indices are `7, 11, 13, 14`. The inverse, over a field, is the record's formula
`D(x)⁻¹ x̄ m(x x̄)` applied to the generic element. -/

namespace Catalogue

open OpenTanuki Finset MvPolynomial Module

/-- Projective geometric algebra `Cl_{3,0,1}(R)` over a commutative ring `R`: the free `R`-module
with basis `e_S`, `S ⊆ {0, 1, 2, 3}`, and the product `e_S e_T := (-1)^N(S, T) ε(S ∩ T) e_{S △ T}`,
where `e_0^2 = 0` and `e_1^2 = e_2^2 = e_3^2 = 1`. -/
abbrev ProjectiveGeometricAlgebra (R : Type*) [CommRing R] : Type _ :=
  DegenerateCliffordAlgebras 3 0 1 R

/-- The basis `e_S` of projective geometric algebra, `S ⊆ {0, 1, 2, 3}`, ordered by
`∑ s ∈ S, 2^s`: `1, e_0, e_1, e_{01}, e_2, e_{02}, e_{12}, e_{012}, e_3, e_{03}, e_{13}, e_{013},
e_{23}, e_{023}, e_{123}, e_{0123}`. -/
noncomputable def ProjectiveGeometricAlgebra.basis (R : Type*) [CommRing R] :
    Basis (Fin 16) R (ProjectiveGeometricAlgebra R) :=
  DegenerateCliffordAlgebras.basis 3 0 1 R

/-- The structure constants of projective geometric algebra in the basis `e_S` are those of the
Clifford algebra whose generators `e_0, e_1, e_2, e_3` square to `0, 1, 1, 1`:
`e_S e_T = (-1)^N(S, T) ε(S ∩ T) e_{S △ T}`. -/
theorem ProjectiveGeometricAlgebra.structureTensor_basis (R : Type*) [CommRing R] :
    structureTensor (ProjectiveGeometricAlgebra.basis R) = Blade.tensor ![(0 : R), 1, 1, 1] := by
  rw [ProjectiveGeometricAlgebra.basis, DegenerateCliffordAlgebras.structureTensor_basis,
    DegenerateCliffordAlgebras.tensor_eq]
  congr 1
  funext i
  fin_cases i <;> simp [DegenerateCliffordAlgebras.square]

/-- The product of projective geometric algebra, the bilinear map `(x, y) ↦ xy`, whose coordinates
are `z_U := ∑_{S △ T = U} (-1)^N(S, T) ε(S ∩ T) x_S y_T`. -/
noncomputable def projectiveGeometricAlgebraProduct (R : Type*) [CommRing R] :
    ProjectiveGeometricAlgebra R →ₗ[R] ProjectiveGeometricAlgebra R →ₗ[R]
      ProjectiveGeometricAlgebra R :=
  LinearMap.mul R (ProjectiveGeometricAlgebra R)

/-- Squaring in projective geometric algebra, `x ↦ x^2 := xx`: the coordinates of `x^2` in the
basis `e_S` as polynomials in the coordinates of `x`. -/
noncomputable def projectiveGeometricAlgebraSquaring (R : Type*) [CommRing R] :
    Fin 16 → MvPolynomial (Fin 16) R :=
  diagonalPolynomial (ProjectiveGeometricAlgebra.basis R) (ProjectiveGeometricAlgebra.basis R)
    (LinearMap.mul R (ProjectiveGeometricAlgebra R))

/-- The reversion `x̃ := ∑_S (-1)^(|S|(|S|-1)/2) x_S e_S` of projective geometric algebra, the
reversion of `Cl_{3,0,1}(R)`, which negates the bivectors and trivectors. -/
noncomputable def projectiveGeometricAlgebraReversion (R : Type*) [CommRing R] :
    ProjectiveGeometricAlgebra R →ₗ[R] ProjectiveGeometricAlgebra R :=
  degenerateCliffordReversion 3 0 1 R

/-- The outer product of projective geometric algebra, with coordinates
`z_U := ∑_{S ∪ T = U, S ∩ T = ∅} (-1)^N(S, T) x_S y_T`: the outer product of `Cl_{3,0,1}(R)`. -/
noncomputable def projectiveGeometricAlgebraOuterProduct (R : Type*) [CommRing R] :
    ProjectiveGeometricAlgebra R →ₗ[R] ProjectiveGeometricAlgebra R →ₗ[R]
      ProjectiveGeometricAlgebra R :=
  degenerateCliffordOuterProduct 3 0 1 R

/-- The inner product of projective geometric algebra, with coordinates
`z_U := ∑_{S △ T = U, S ⊆ T or T ⊆ S} (-1)^N(S, T) ε(S ∩ T) x_S y_T`: the inner product of
`Cl_{3,0,1}(R)`. -/
noncomputable def projectiveGeometricAlgebraInnerProduct (R : Type*) [CommRing R] :
    ProjectiveGeometricAlgebra R →ₗ[R] ProjectiveGeometricAlgebra R →ₗ[R]
      ProjectiveGeometricAlgebra R :=
  degenerateCliffordInnerProduct 3 0 1 R

/-- The index `15 - a` of the complement `S^c` of the blade `e_S` with index `a`. -/
def ProjectiveGeometricAlgebra.complementIndex (a : Fin 16) : Fin 16 :=
  ⟨15 - a, by omega⟩

/-- The linear map `J` with `J(e_S) := (-1)^N(S, S^c) e_{S^c}`, where `S^c` is the complement of
`S` in `{0, 1, 2, 3}`, so that the outer product of `e_S` and `J(e_S)` is `e_{0123}`. -/
noncomputable def ProjectiveGeometricAlgebra.complement (R : Type*) [CommRing R] :
    ProjectiveGeometricAlgebra R →ₗ[R] ProjectiveGeometricAlgebra R :=
  (ProjectiveGeometricAlgebra.basis R).constr R fun a =>
    (-1 : R) ^ (univ.filter fun st : Fin 4 × Fin 4 =>
      st.2 < st.1 ∧ (a : ℕ).testBit st.1 ∧ (15 - (a : ℕ)).testBit st.2).card •
    ProjectiveGeometricAlgebra.basis R (ProjectiveGeometricAlgebra.complementIndex a)

/-- The inverse `J⁻¹` of the complement map, with `J⁻¹(e_U) := (-1)^N(U^c, U) e_{U^c}`. -/
noncomputable def ProjectiveGeometricAlgebra.complementInv (R : Type*) [CommRing R] :
    ProjectiveGeometricAlgebra R →ₗ[R] ProjectiveGeometricAlgebra R :=
  (ProjectiveGeometricAlgebra.basis R).constr R fun a =>
    (-1 : R) ^ (univ.filter fun st : Fin 4 × Fin 4 =>
      st.2 < st.1 ∧ (15 - (a : ℕ)).testBit st.1 ∧ (a : ℕ).testBit st.2).card •
    ProjectiveGeometricAlgebra.basis R (ProjectiveGeometricAlgebra.complementIndex a)

/-- The regressive product `x ∨ y := J⁻¹(J(x) ∧ J(y))` of projective geometric algebra, the outer
product transported by the complement map `J`. -/
noncomputable def projectiveGeometricAlgebraRegressiveProduct (R : Type*) [CommRing R] :
    ProjectiveGeometricAlgebra R →ₗ[R] ProjectiveGeometricAlgebra R →ₗ[R]
      ProjectiveGeometricAlgebra R :=
  ((projectiveGeometricAlgebraOuterProduct R).compl₁₂ (ProjectiveGeometricAlgebra.complement R)
    (ProjectiveGeometricAlgebra.complement R)).compr₂ (ProjectiveGeometricAlgebra.complementInv R)

/-- The motor sandwich product on planes, `w := M x M̃` for an even element `M`, given by its
coordinates in `1, e_{01}, e_{02}, e_{12}, e_{03}, e_{13}, e_{23}, e_{0123}`, and a plane
`x = d e_0 + a e_1 + b e_2 + c e_3`: the coordinates in `e_0, …, e_3` of the part of grade one
`⟨M x M̃⟩_1`, as polynomials in the coordinates of `M` followed by those of `x`, the sandwich
product of `Cl_{3,0,1}(R)`. The definition keeps the part of grade one; that the other parts of
`M x M̃` vanish is as checked symbolically outside Lean, not in Lean. -/
noncomputable def motorSandwichProductOnPlanes (R : Type*) [CommRing R] :
    Fin 4 → MvPolynomial (Fin 12) R :=
  degenerateCliffordSandwichProduct 3 0 1 R

/-- The indices `7, 11, 13, 14` of the trivectors `e_{012}, e_{013}, e_{023}, e_{123}`. -/
def ProjectiveGeometricAlgebra.trivectorIndex : Fin 4 → Fin 16 :=
  ![7, 11, 13, 14]

/-- The motor sandwich product on points, `w := M P M̃` for an even element `M`, given by its
coordinates in `1, e_{01}, e_{02}, e_{12}, e_{03}, e_{13}, e_{23}, e_{0123}`, and a trivector `P`,
given by its coordinates in `e_{012}, e_{013}, e_{023}, e_{123}`: the coordinates in these
trivectors of the part of grade three `⟨M P M̃⟩_3`, as polynomials in the coordinates of `M`
followed by those of `P`. The product is computed in projective geometric algebra over the
polynomial ring. The definition keeps the part of grade three; that the other parts of `M P M̃`
vanish is as checked symbolically outside Lean, not in Lean. -/
noncomputable def motorSandwichProductOnPoints (R : Type*) [CommRing R] :
    Fin 4 → MvPolynomial (Fin 12) R :=
  let S := MvPolynomial (Fin 12) R
  let M : ProjectiveGeometricAlgebra S := ∑ k : Fin 8, (X (Fin.castAdd 4 k) : S) •
    ProjectiveGeometricAlgebra.basis S (Blade.evenIndex 4 k)
  let P : ProjectiveGeometricAlgebra S := ∑ j : Fin 4, (X (Fin.natAdd 8 j) : S) •
    ProjectiveGeometricAlgebra.basis S (ProjectiveGeometricAlgebra.trivectorIndex j)
  fun i => (ProjectiveGeometricAlgebra.basis S).repr
    (M * P * projectiveGeometricAlgebraReversion S M) (ProjectiveGeometricAlgebra.trivectorIndex i)

/-- The squared bulk norm `‖x‖² := ⟨x x̃⟩_0 = ∑_{S ⊆ {1, 2, 3}} x_S^2` of projective geometric
algebra, as a polynomial in the coordinates of `x`: the squared bulk norm of `Cl_{3,0,1}(R)`. -/
noncomputable def projectiveGeometricAlgebraSquaredBulkNorm (R : Type*) [CommRing R] :
    Fin 1 → MvPolynomial (Fin 16) R :=
  degenerateCliffordSquaredBulkNorm 3 0 1 R

/-- The inverse formula of projective geometric algebra over a field `K`: `D(x)⁻¹ x̄ m(x x̄)`,
where `x̄ := ∑_S (-1)^(|S|(|S|+1)/2) x_S e_S` is the Clifford conjugate of `x`, `m` negates the
parts of grades `3` and `4`, and `D(x)` is the coefficient of `1` in `x x̄ m(x x̄)`. -/
noncomputable def ProjectiveGeometricAlgebra.inverseFormula (K : Type*) [Field K]
    (x : ProjectiveGeometricAlgebra K) : ProjectiveGeometricAlgebra K :=
  let grade : Fin 16 → ℕ := fun a => (univ.filter fun s : Fin 4 => (a : ℕ).testBit s).card
  let xbar := StructAlg.diagMap (fun a => (-1 : K) ^ (grade a * (grade a + 1) / 2)) x
  let y := x * xbar
  let my := StructAlg.diagMap (fun a => if grade a = 3 ∨ grade a = 4 then (-1 : K) else 1) y
  ((y * my) 0)⁻¹ • (xbar * my)

/-- The inverse `x⁻¹ := D(x)⁻¹ x̄ m(x x̄)` in projective geometric algebra over a field `F`, where
`D(x)` is the coefficient of `1` in `x x̄ m(x x̄)`: its coordinates as rational functions of the
coordinates of `x`, the formula `ProjectiveGeometricAlgebra.inverseFormula` at the generic element.
That `x x̄ m(x x̄)` has no other part is as checked symbolically outside Lean, not in Lean. -/
noncomputable def projectiveGeometricAlgebraInverse (F : Type*) [Field F] :
    Fin 16 → StraightLine.Division.RatFun 16 F :=
  ProjectiveGeometricAlgebra.inverseFormula _
    (StructAlg.equivFun.symm (StraightLine.Division.vars 16 F))

namespace ProjectiveGeometricAlgebra

variable {R : Type*} [CommRing R]

/-- The coordinates in the basis `e_S` are the entries. -/
@[simp] theorem basis_repr (x : ProjectiveGeometricAlgebra R) (k : Fin 16) :
    (basis R).repr x k = x k := rfl

/-- Taking complements is an involution on the indices. -/
theorem complementIndex_involutive : Function.Involutive complementIndex := fun a => by
  simp only [complementIndex, Fin.ext_iff]
  omega

/-- The coordinates of `J(x)`: `J(x)_U = (-1)^N(U^c, U) x_{U^c}`. -/
theorem complement_apply (x : ProjectiveGeometricAlgebra R) (u : Fin 16) :
    complement R x u = (-1) ^ (univ.filter fun st : Fin 4 × Fin 4 =>
      st.2 < st.1 ∧ (complementIndex u : ℕ).testBit st.1 ∧
        (15 - (complementIndex u : ℕ)).testBit st.2).card * x (complementIndex u) :=
  StructAlg.constr_smul_basis_involutive_apply _ complementIndex_involutive _ x u

/-- The coordinates of `J⁻¹(x)`: `J⁻¹(x)_V = (-1)^N(V, V^c) x_{V^c}`. -/
theorem complementInv_apply (x : ProjectiveGeometricAlgebra R) (u : Fin 16) :
    complementInv R x u = (-1) ^ (univ.filter fun st : Fin 4 × Fin 4 =>
      st.2 < st.1 ∧ (15 - (complementIndex u : ℕ)).testBit st.1 ∧
        (complementIndex u : ℕ).testBit st.2).card * x (complementIndex u) :=
  StructAlg.constr_smul_basis_involutive_apply _ complementIndex_involutive _ x u

/-- `J⁻¹` is the inverse of the complement map `J`. -/
theorem complementInv_complement (x : ProjectiveGeometricAlgebra R) :
    complementInv R (complement R x) = x := by
  refine StructAlg.ext fun u => ?_
  rw [complementInv_apply, complement_apply, complementIndex_involutive, ← mul_assoc]
  have key : ∀ u : Fin 16, (univ.filter fun st : Fin 4 × Fin 4 =>
      st.2 < st.1 ∧ (15 - (complementIndex u : ℕ)).testBit st.1 ∧
        (complementIndex u : ℕ).testBit st.2).card = (univ.filter fun st : Fin 4 × Fin 4 =>
      st.2 < st.1 ∧ (u : ℕ).testBit st.1 ∧ (15 - (u : ℕ)).testBit st.2).card := by decide
  rw [key, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- The coordinates of the reversion of `x`: the coordinate at `e_S` is multiplied by
`(-1)^(|S|(|S|-1)/2)`. -/
theorem reversion_apply (x : ProjectiveGeometricAlgebra R) (a : Fin 16) :
    projectiveGeometricAlgebraReversion R x a =
      (-1) ^ ((univ.filter fun s : Fin 4 => (a : ℕ).testBit s).card *
        ((univ.filter fun s : Fin 4 => (a : ℕ).testBit s).card - 1) / 2) * x a :=
  degenerateCliffordReversion_apply x a

end ProjectiveGeometricAlgebra

/-- Evaluating the motor sandwich product on points at the coordinates `v` of `M` and `P` over `R`
gives the trivector coordinates of `M P M̃` computed in projective geometric algebra over `R`, where
`M` and `P` are given by their coordinates in the basis of blades and `M̃` multiplies the coordinate
of `M` at `e_S` by `(-1)^(|S|(|S|-1)/2)`. -/
theorem eval_motorSandwichProductOnPoints {R : Type*} [CommRing R] (v : Fin 12 → R)
    (i : Fin 4) :
    eval v (motorSandwichProductOnPoints R i) =
      let M : ProjectiveGeometricAlgebra R := StructAlg.equivFun.symm fun a =>
        ∑ k : Fin 8, if Blade.evenIndex 4 k = a then v (Fin.castAdd 4 k) else 0
      let P : ProjectiveGeometricAlgebra R := StructAlg.equivFun.symm fun a =>
        ∑ j : Fin 4, if ProjectiveGeometricAlgebra.trivectorIndex j = a then
          v (Fin.natAdd 8 j) else 0
      let W : ProjectiveGeometricAlgebra R := StructAlg.equivFun.symm fun a =>
        (-1) ^ ((univ.filter fun s : Fin 4 => (a : ℕ).testBit s).card *
          ((univ.filter fun s : Fin 4 => (a : ℕ).testBit s).card - 1) / 2) * M a
      (M * P * W) (ProjectiveGeometricAlgebra.trivectorIndex i) := by
  have hT := DegenerateCliffordAlgebras.map_tensor (p := 3) (q := 0) (r := 1) (eval v)
  have hsum : ∀ {ι : Type} [Fintype ι] (c : ι → MvPolynomial (Fin 12) R) (c' : ι → R)
      (e : ι → Fin 16), (∀ j, eval v (c j) = c' j) → ∀ k : Fin 16,
      eval v ((∑ j, c j • ProjectiveGeometricAlgebra.basis _ (e j) :
        ProjectiveGeometricAlgebra _) k) = ∑ j, if e j = k then c' j else 0 := by
    intro ι _ c c' e hc k
    simp only [StructAlg.sum_apply, StructAlg.smul_apply, ProjectiveGeometricAlgebra.basis,
      DegenerateCliffordAlgebras.basis, StructAlg.basis_apply, map_sum, apply_ite (eval v),
      map_zero, hc, mul_ite, mul_one, mul_zero]
  have hM := hsum (fun k : Fin 8 => X (Fin.castAdd 4 k)) (fun k => v (Fin.castAdd 4 k))
    (fun k => Blade.evenIndex 4 k) (fun _ => eval_X _)
  have hP := hsum (fun k : Fin 4 => X (Fin.natAdd 8 k)) (fun k => v (Fin.natAdd 8 k))
    (fun k => ProjectiveGeometricAlgebra.trivectorIndex k) (fun _ => eval_X _)
  simp only [motorSandwichProductOnPoints, ProjectiveGeometricAlgebra.basis_repr]
  refine StructAlg.map_mul_apply _ hT (StructAlg.map_mul_apply _ hT hM hP) (fun k => ?_) _
  rw [ProjectiveGeometricAlgebra.reversion_apply, map_mul, hM]
  simp only [map_pow, map_neg, map_one]
  rfl

end Catalogue
