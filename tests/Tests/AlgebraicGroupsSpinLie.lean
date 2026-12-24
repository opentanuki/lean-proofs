import OpenTanuki.AlgebraicGroups.SpinLie
import OpenTanuki.AlgebraicGroups.Coverings

/-! Tests of the Lie algebra of the Spin group and of the coordinate map `Sp(1) → Spin(3)` against
values computed independently in Python by reducing words of generators with
`e_i e_j = -e_j e_i` and `e_i^2 = ε_i`. For the form `v₁² - v₂² + 2v₃²`, the commutator matrix of
`ξ = 3 e₁e₂ - e₁e₃ + 5/2 e₂e₃` is `[[0, -6, -4], [-6, 0, 10], [2, 5, 0]]`, which is skew-adjoint
for `diag(1, -1, 2)`; the bivector `¼ ∑ M_ab ε_b⁻¹ e_a e_b` of this matrix is `ξ` again; so the
isomorphism of Lie algebras sends `L_ξ` to the matrix and back. The element `1 + e₁e₂` is not in the
Lie algebra, since its conjugate is `1 - e₁e₂`. For `v₁² + v₂² + v₃²`, the element of `so_3(ℚ)`
with coordinates `(2, 0, 6)` in the basis `A₁₂, A₁₃, A₂₃` comes from `L_{e₁e₂ + 3e₂e₃}`. At the unit
quaternion `j`, whose image is `e₁e₃`, the coordinate polynomials of `Sp(1) → Spin(3)` evaluate to
the entries of the signed permutation matrix of the left multiplication by `e₁e₃`. -/

namespace Tests.AlgebraicGroupsSpinLie

open OpenTanuki OpenTanuki.AlgebraicGroups OpenTanuki.AlgebraicGroups.MatrixAlgGroup Catalogue
  Clifford Matrix MvPolynomial Quaternion

noncomputable instance : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-! ### The form `v₁² - v₂² + 2v₃²` -/

/-- The coefficients `(1, -1, 2)`. -/
abbrev ε : Fin 3 → ℚ := ![1, -1, 2]

theorem hε : ∀ i, IsUnit (ε i) := fun i => by
  fin_cases i <;> norm_num

/-- The Clifford algebra of `v₁² - v₂² + 2v₃²` over `ℚ`, with the coefficients of the Lie algebra
of the Spin group. -/
abbrev Cl := StructAlg ℚ (Blade.tensor (algebraMap ℚ ℚ ∘ ε))

/-- The coordinates of `3 e₁e₂ - e₁e₃ + 5/2 e₂e₃` in the basis of blades. -/
def ξf : Fin (2 ^ 3) → ℚ := ![0, 0, 0, 3, 0, -1, 5/2, 0]

/-- The element `3 e₁e₂ - e₁e₃ + 5/2 e₂e₃`. -/
def ξ : Cl := ξf

/-- The entries of the commutator matrix of `ξ`, computed in Python. -/
def Mf : Fin 3 → Fin 3 → ℚ := ![![0, -6, -4], ![-6, 0, 10], ![2, 5, 0]]

/-- The commutator matrix of `ξ`. -/
def M : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of Mf

/-- The inverses `(1, -1, 1/2)` of the coefficients. -/
def ε' : Fin 3 → ℚ := ![1, -1, 1/2]

theorem adMatrix_eq_of {ε₀ : Fin 3 → ℚ} (z : StructAlg ℚ (Blade.tensor ε₀))
    (N : Fin 3 → Fin 3 → ℚ)
    (h : ∀ j k : Fin 3, (z * vec (Pi.single k 1) - vec (Pi.single k 1) * z :
      StructAlg ℚ (Blade.tensor ε₀)) (Blade.vector 3 j) = N j k) : adMatrix z = Matrix.of N := by
  ext j k
  change (z * gen k - gen k * z : StructAlg ℚ (Blade.tensor ε₀)) (Blade.vector 3 j) = N j k
  rw [gen_eq_vec, h]

theorem adMatrix_ξ : adMatrix ξ = M := adMatrix_eq_of ξ Mf (by decide +kernel)

theorem isSkewAdjoint_M : (Matrix.diagonal (algebraMap ℚ ℚ ∘ ε)).IsSkewAdjoint M := by
  change Mᵀ * Matrix.diagonal (algebraMap ℚ ℚ ∘ ε) = Matrix.diagonal (algebraMap ℚ ℚ ∘ ε) * -M
  decide +kernel

theorem inv_mul_ε : ∀ i, ε' i * (algebraMap ℚ ℚ ∘ ε) i = 1 := fun i => by
  fin_cases i <;> norm_num [ε']

theorem bivectorOf_M : (bivectorOf ε' M : Cl) = ξ := by
  refine StructAlg.ext fun k => ?_
  change StructAlg.equivFun (bivectorOf ε' M : Cl) k = ξf k
  simp only [bivectorOf, gen_eq_vec]
  revert k
  decide +kernel

theorem mem_ξ : leftMatrix ξ ∈ (spinGroup ε hε).lieAlgebra ℚ := by
  rw [mem_lieAlgebra_spinGroup, matrixFirstColumn_leftMatrix]
  refine ⟨rfl, ?_⟩
  rw [← bivectorOf_M]
  exact isSpinLie_bivectorOf inv_mul_ε isSkewAdjoint_M

/-- `M` as an element of the Lie algebra of the isometry group of `diag(1, -1, 2)`. -/
def Y : (formIsometry.{0, 0} (Matrix.diagonal ε)).lieAlgebra ℚ :=
  ⟨M, by
    rw [lieAlgebra_formIsometry, Matrix.diagonal_map (map_zero _),
      mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule]
    exact isSkewAdjoint_M⟩

theorem spinLieEquiv_ξ :
    (spinLieEquiv hε ℚ ⟨leftMatrix ξ, mem_ξ⟩ : Matrix (Fin 3) (Fin 3) ℚ) = M := by
  rw [spinLieEquiv_apply, matrixFirstColumn_leftMatrix, adMatrix_ξ]

theorem inv_eq : (fun i => algebraMap ℚ ℚ ↑(hε i).unit⁻¹) = ε' := by
  funext i
  rw [Algebra.algebraMap_self_apply, Units.inv_eq_of_mul_eq_one_left (inv_mul_ε i)]

theorem spinLieEquiv_symm_Y :
    (((spinLieEquiv hε ℚ).symm Y : (spinGroup ε hε).lieAlgebra ℚ) :
      Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ) = leftMatrix ξ := by
  rw [spinLieEquiv_symm_apply, inv_eq]
  exact congrArg leftMatrix bivectorOf_M

/-- The element `1 + e₁e₂`. -/
def ζ : Cl := ![1, 0, 0, 1, 0, 0, 0, 0]

theorem not_mem_ζ : leftMatrix ζ ∉ (spinGroup ε hε).lieAlgebra ℚ := by
  rw [mem_lieAlgebra_spinGroup, matrixFirstColumn_leftMatrix]
  rintro ⟨-, -, h, -⟩
  have e := congrFun h ⟨0, by norm_num⟩
  revert e
  decide +kernel

/-! ### The catalogue's `so_3(ℚ)` -/

/-- The coordinates of `e₁e₂ + 3 e₂e₃` in the basis of blades. -/
def ξ₁f : Fin (2 ^ 3) → ℚ := ![0, 0, 0, 1, 0, 0, 3, 0]

/-- The element `e₁e₂ + 3 e₂e₃` of the Clifford algebra of `v₁² + v₂² + v₃²`. -/
def ξ₁ : StructAlg ℚ (Blade.tensor (algebraMap ℚ ℚ ∘ (1 : Fin 3 → ℚ))) := ξ₁f

theorem lieAlgebraEquiv_Spin_symm_coords :
    (((lieAlgebraEquiv_Spin 3 ℚ).symm ((2 : ℚ) • OrthogonalLieAlgebras.basis 3 ℚ 0 +
      (6 : ℚ) • OrthogonalLieAlgebras.basis 3 ℚ 2) :
        (spinGroup.{0, 0} (1 : Fin 3 → ℚ) fun _ => isUnit_one).lieAlgebra ℚ) :
          Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ) = leftMatrix ξ₁ := by
  have h0 : OrthogonalLieAlgebras.pair 3 0 = (0, 1) := by decide
  have h2 : OrthogonalLieAlgebras.pair 3 2 = (1, 2) := by decide
  rw [map_add, map_smul, map_smul]
  change (2 : ℚ) • (((lieAlgebraEquiv_Spin 3 ℚ).symm (OrthogonalLieAlgebras.basis 3 ℚ 0) :
      (spinGroup.{0, 0} (1 : Fin 3 → ℚ) fun _ => isUnit_one).lieAlgebra ℚ) :
        Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ) +
    (6 : ℚ) • (((lieAlgebraEquiv_Spin 3 ℚ).symm (OrthogonalLieAlgebras.basis 3 ℚ 2) :
      (spinGroup.{0, 0} (1 : Fin 3 → ℚ) fun _ => isUnit_one).lieAlgebra ℚ) :
        Matrix (Fin (2 ^ 3)) (Fin (2 ^ 3)) ℚ) = _
  rw [lieAlgebraEquiv_Spin_symm_basis, lieAlgebraEquiv_Spin_symm_basis, h0, h2, ← leftMatrix_smul,
    ← leftMatrix_smul, ← leftMatrix_add]
  congr 1
  refine StructAlg.ext fun k => ?_
  change StructAlg.equivFun ((2 : ℚ) • ((⅟2 : ℚ) • (gen 0 * gen 1)) +
    (6 : ℚ) • ((⅟2 : ℚ) • (gen 1 * gen 2)) :
      StructAlg ℚ (Blade.tensor (algebraMap ℚ ℚ ∘ (1 : Fin 3 → ℚ)))) k = ξ₁f k
  simp only [gen_eq_vec]
  revert k
  decide +kernel

/-! ### The coordinate map `Sp(1) → Spin(3)` -/

/-- The unit quaternion `j`. -/
noncomputable def qj : unitary ℍ[ℝ] :=
  ⟨⟨0, 0, 1, 0⟩, by
    rw [Unitary.mem_iff]
    constructor <;> ext <;> simp⟩

/-- The point `L_j` of `Sp(1)` over `ℝ`. -/
noncomputable def gj : (compactSymplectic.{0} 1).points ℝ := (compactSymplecticOneEquiv ℝ).symm qj

/-- The signed permutation matrix of the left multiplication by `e₁e₃` in the basis of blades,
computed in Python. -/
def Le13 : Fin (2 ^ 3) → Fin (2 ^ 3) → ℤ :=
  ![![0, 0, 0, 0, 0, -1, 0, 0], ![0, 0, 0, 0, 1, 0, 0, 0], ![0, 0, 0, 0, 0, 0, 0, 1],
    ![0, 0, 0, 0, 0, 0, -1, 0], ![0, -1, 0, 0, 0, 0, 0, 0], ![1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0], ![0, 0, -1, 0, 0, 0, 0, 0]]

theorem sign_e13 : ∀ a b : Fin (2 ^ 3),
    Blade.sign (fun _ : Fin 3 => (1 : ℤ)) 5 (b : ℕ) *
      (if xorIdx (⟨5, by norm_num⟩ : Fin (2 ^ 3)) b = a then 1 else 0) = Le13 a b := by
  decide

theorem aeval_compactSymplecticToSpin3Poly_j (a b : Fin (2 ^ 3)) :
    aeval (coordinates gj.val) (compactSymplecticToSpin3Poly (finProdFinEquiv (a, b))) =
      (Le13 a b : ℝ) := by
  rw [aeval_compactSymplecticToSpin3Poly, compactSymplecticOneEquivSpin3_apply]
  have hq : firstColumnQuaternion ℝ gj.val.val = ⟨0, 0, 1, 0⟩ :=
    firstColumnQuaternion_quaternionLeftMatrix ℝ (qj : ℍ[ℝ])
  have hψ : (Spin3.ofQuaternion (fun _ => map_one (algebraMap ℝ ℝ)) (⟨0, 0, 1, 0⟩ : ℍ[ℝ]) :
      StructAlg ℝ (Blade.tensor (algebraMap ℝ ℝ ∘ (1 : Fin 3 → ℝ)))) =
        StructAlg.basis ⟨5, by norm_num⟩ := by
    refine StructAlg.ext fun k => ?_
    rw [Spin3.ofQuaternion_apply, StructAlg.basis_apply]
    fin_cases k <;> simp
  rw [hq, hψ]
  simp only [vecOfMatrix, Equiv.symm_apply_apply]
  change (StructAlg.basis ⟨5, by norm_num⟩ * StructAlg.basis b :
    StructAlg ℝ (Blade.tensor (algebraMap ℝ ℝ ∘ (1 : Fin 3 → ℝ)))) a = _
  rw [basis_mul_basis, StructAlg.smul_apply, StructAlg.basis_apply,
    Spin3.sign_eq_cast (fun _ => map_one (algebraMap ℝ ℝ)), ← sign_e13 a b]
  push_cast
  rfl

end Tests.AlgebraicGroupsSpinLie
