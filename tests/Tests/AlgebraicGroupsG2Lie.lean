import OpenTanuki.AlgebraicGroups.G2Lie

/-! Tests of the isomorphism between the catalogue's split simple Lie algebra of type `G₂` and the
Lie algebra of the split form of `G₂`, against values computed independently in Python from Zorn's
product and the record's brackets. For `x, y` in the split octonions, the inner derivation
`D_{x,y} z := [[x, y], z] - 3 (x, y, z)`, with the associator `(x, y, z) := (xy)z - x(yz)`, is
computed as a matrix in the basis `e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2`, together with its
coordinates in the Chevalley basis `h_1, h_2, e_β (β > 0), e_{-β} (β > 0)`: for `x = e_1 + u_1` and
`y = 2u_3 + v_2` they are `-e_{α_1+α_2} + 3e_{3α_1+2α_2} + 2e_{-α_1}`, and for `x = u_2 + 3e_2` and
`y = e_1 - v_1 + v_3` they are `3e_{α_1} - 3e_{-α_2} + e_{-α_1-α_2} + 3e_{-2α_1-α_2} -
3e_{-3α_1-2α_2}`. The commutator of the images of `e_{α_1+α_2}` and `e_{-2α_1-α_2}` is the matrix
of `2e_{-α_1}`, and that of the images of `e_{3α_1+2α_2}` and `e_{-3α_1-2α_2}` is the matrix of
`h_1 + 2h_2 = diag(0, 1, -1, 0, -1, 1, 0, 0)`, as the record's brackets require. -/

namespace Tests.AlgebraicGroupsG2Lie

open OpenTanuki OpenTanuki.AlgebraicGroups Catalogue SplitSimpleLieAlgebras Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The basis element of `𝔤_{G_2}(ℚ)` with index `n`. -/
noncomputable abbrev b (n : ℕ) (h : n < dim .G2 := by decide) : SplitSimpleLieAlgebras .G2 ℚ :=
  SplitSimpleLieAlgebras.basis .G2 ℚ ⟨n, h⟩

/-! ### Inner derivations -/

/-- The inner derivation `D_{x,y}` for `x = e_1 + u_1` and `y = 2u_3 + v_2`, computed in
Python. -/
def D₁ : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, 0, -1, 0, 0, 0, 2, 0; 0, 0, 3, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0;
    -2, 0, 0, 0, -1, 0, 0, 2; 0, 0, 2, 0, 0, 0, 0, 0; 1, -2, 0, 0, -3, 0, 0, -1;
    0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0, -2, 0]

/-- The coordinates of `D₁` in the Chevalley basis, computed in Python. -/
noncomputable abbrev d₁ : SplitSimpleLieAlgebras .G2 ℚ :=
  -b 4 + (3 : ℚ) • b 7 + (2 : ℚ) • b 8

theorem splitG2LieEquiv_d₁ :
    (splitG2LieEquiv ℚ d₁ : Matrix (Fin 8) (Fin 8) ℚ) = D₁ := by
  simp only [d₁, map_add, map_neg, map_smul, AddMemClass.coe_add, NegMemClass.coe_neg,
    SetLike.val_smul, splitG2LieEquiv_basis]
  decide +kernel

theorem mem_D₁ : D₁ ∈ (splitG2.{0, 0} ℚ).lieAlgebra ℚ :=
  splitG2LieEquiv_d₁ ▸ (splitG2LieEquiv ℚ d₁).2

theorem lieAlgebraEquiv_splitG2_catalogue_D₁ :
    lieAlgebraEquiv_splitG2_catalogue ℚ ⟨D₁, mem_D₁⟩ = d₁ := by
  rw [lieAlgebraEquiv_splitG2_catalogue, LieEquiv.symm_apply_eq]
  exact Subtype.ext splitG2LieEquiv_d₁.symm

/-- The inner derivation `D_{x,y}` for `x = u_2 + 3e_2` and `y = e_1 - v_1 + v_3`, computed in
Python. -/
def D₂ : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, 3, 0, -3, 0, -1, 0, 0; 0, 0, 0, 0, 0, -3, 0, 0; 1, -3, 0, 3, 3, 0, 3, -1;
    0, 0, 0, 0, 0, -3, 0, 0; -3, 0, 0, 1, 0, 3, 0, 3; 0, 0, 0, 0, 0, 0, 0, 0;
    3, -1, 0, 0, 0, -3, 0, -3; 0, -3, 0, 3, 0, 1, 0, 0]

/-- The coordinates of `D₂` in the Chevalley basis, computed in Python. -/
noncomputable abbrev d₂ : SplitSimpleLieAlgebras .G2 ℚ :=
  (3 : ℚ) • b 2 - (3 : ℚ) • b 9 + b 10 + (3 : ℚ) • b 11 - (3 : ℚ) • b 13

theorem splitG2LieEquiv_d₂ :
    (splitG2LieEquiv ℚ d₂ : Matrix (Fin 8) (Fin 8) ℚ) = D₂ := by
  simp only [d₂, map_add, map_sub, map_smul, AddMemClass.coe_add, AddSubgroupClass.coe_sub,
    SetLike.val_smul, splitG2LieEquiv_basis]
  decide +kernel

theorem mem_D₂ : D₂ ∈ (splitG2.{0, 0} ℚ).lieAlgebra ℚ :=
  splitG2LieEquiv_d₂ ▸ (splitG2LieEquiv ℚ d₂).2

theorem lieAlgebraEquiv_splitG2_catalogue_D₂ :
    lieAlgebraEquiv_splitG2_catalogue ℚ ⟨D₂, mem_D₂⟩ = d₂ := by
  rw [lieAlgebraEquiv_splitG2_catalogue, LieEquiv.symm_apply_eq]
  exact Subtype.ext splitG2LieEquiv_d₂.symm

/-! ### Brackets of basis elements -/

/-- The commutator of the matrices of `e_{α_1+α_2}` and `e_{-2α_1-α_2}`, computed in Python. -/
def C₁ : Matrix (Fin 8) (Fin 8) ℚ :=
  !![0, 0, 0, 0, 0, 0, 2, 0; 0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0;
    -2, 0, 0, 0, 0, 0, 0, 2; 0, 0, 2, 0, 0, 0, 0, 0; 0, -2, 0, 0, 0, 0, 0, 0;
    0, 0, 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, -2, 0]

theorem bracket_four_eleven :
    ((⁅splitG2LieEquiv ℚ (b 4), splitG2LieEquiv ℚ (b 11)⁆ : (splitG2.{0, 0} ℚ).lieAlgebra ℚ) :
      Matrix (Fin 8) (Fin 8) ℚ) = C₁ := by
  rw [LieSubalgebra.coe_bracket, splitG2LieEquiv_basis, splitG2LieEquiv_basis, Ring.lie_def]
  decide +kernel

theorem splitG2LieEquiv_two_eight :
    (splitG2LieEquiv ℚ ((2 : ℚ) • b 8) : Matrix (Fin 8) (Fin 8) ℚ) = C₁ := by
  rw [map_smul, SetLike.val_smul, splitG2LieEquiv_basis]
  decide +kernel

/-- The commutator of the matrices of `e_{3α_1+2α_2}` and `e_{-3α_1-2α_2}`, computed in Python. -/
def C₂ : Matrix (Fin 8) (Fin 8) ℚ :=
  Matrix.diagonal ![0, 1, -1, 0, -1, 1, 0, 0]

theorem bracket_seven_thirteen :
    ((⁅splitG2LieEquiv ℚ (b 7), splitG2LieEquiv ℚ (b 13)⁆ : (splitG2.{0, 0} ℚ).lieAlgebra ℚ) :
      Matrix (Fin 8) (Fin 8) ℚ) = C₂ := by
  rw [LieSubalgebra.coe_bracket, splitG2LieEquiv_basis, splitG2LieEquiv_basis, Ring.lie_def]
  decide +kernel

theorem splitG2LieEquiv_coroot :
    (splitG2LieEquiv ℚ (b 0 + (2 : ℚ) • b 1) : Matrix (Fin 8) (Fin 8) ℚ) = C₂ := by
  rw [map_add, map_smul, AddMemClass.coe_add, SetLike.val_smul, splitG2LieEquiv_basis,
    splitG2LieEquiv_basis]
  decide +kernel

end Tests.AlgebraicGroupsG2Lie
