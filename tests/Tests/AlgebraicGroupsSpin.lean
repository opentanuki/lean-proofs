import OpenTanuki.AlgebraicGroups.Spin

/-! Tests of the Pin and Spin groups against values computed independently in Python by reducing
words of generators with `e_i e_j = -e_j e_i` and `e_i^2 = ε_i`
(`code/clifford_blade_check.py`): the rotor `x = 3/5 + 4/5 e₁e₂` of the form
`v₁² + v₂² + v₃²` lies in `Spin(3)` and covers the rotation with entries `-7/25, ±24/25`; the
product with `5/13 + 12/13 e₂e₃` covers the product rotation; the vector `3/5 e₁ + 4/5 e₂` of
the form `-v₁² - v₂² - v₃²` has norm one, is odd, and has a twisted matrix of determinant `-1`;
`1 + e₁` has norm `0`, so it is neither of norm one nor in the Pin group of `v₁² + v₂² + v₃²`.
For `v₁² + v₂² + v₃²`, the unit vector `3/5 e₁ + 4/5 e₂` lies in the Pin group with norm `-1`, so
not among the elements of norm one; its twisted matrix is `[[-7/25, 24/25, 0], [24/25, 7/25, 0],
[0, 0, -1]]`, and the covering map sends it to the reflection
`[[7/25, -24/25, 0], [-24/25, -7/25, 0], [0, 0, 1]]` of determinant `-1`. -/

namespace Tests.AlgebraicGroupsSpin

open OpenTanuki OpenTanuki.AlgebraicGroups Catalogue Clifford Matrix

noncomputable instance : Invertible (2 : ℚ) := invertibleOfNonzero two_ne_zero

/-- The coefficients of `v₁² + v₂² + v₃²`. -/
abbrev εp : Fin 3 → ℚ := fun _ => 1

/-- The coefficients of `-v₁² - v₂² - v₃²`. -/
abbrev εm : Fin 3 → ℚ := fun _ => -1

/-- The rotor `3/5 + 4/5 e₁e₂`. -/
def x : StructAlg ℚ (Blade.tensor εp) := ![3/5, 0, 0, 4/5, 0, 0, 0, 0]

/-- The rotor `5/13 + 12/13 e₂e₃`. -/
def y : StructAlg ℚ (Blade.tensor εp) := ![5/13, 0, 0, 0, 0, 0, 12/13, 0]

/-- The vector `3/5 e₁ + 4/5 e₂` in the Clifford algebra of `-v₁² - v₂² - v₃²`. -/
def w : StructAlg ℚ (Blade.tensor εm) := ![0, 3/5, 4/5, 0, 0, 0, 0, 0]

theorem eq_one_iff {ε : Fin 3 → ℚ} (z : StructAlg ℚ (Blade.tensor ε)) :
    z = 1 ↔ ∀ k : Fin (2 ^ 3), z k = if (k : ℕ) = 0 then 1 else 0 :=
  ⟨fun h k => by rw [h, Clifford.one_apply], fun h => StructAlg.ext fun k => by
    rw [h, Clifford.one_apply]⟩

theorem isVector_iff' {ε : Fin 3 → ℚ} (z : StructAlg ℚ (Blade.tensor ε)) :
    IsVector z ↔ ∀ k : Fin (2 ^ 3), (k : ℕ) ≠ 1 → (k : ℕ) ≠ 2 → (k : ℕ) ≠ 4 → z k = 0 := by
  constructor
  · intro h k h1 h2 h4
    refine h k fun i hi => ?_
    fin_cases i <;> simp_all [Blade.vector, Fin.ext_iff]
  · intro h k hk
    refine h k (fun e => hk 0 (Fin.ext (by simp [Blade.vector, e])))
      (fun e => hk 1 (Fin.ext (by simp [Blade.vector, e])))
      (fun e => hk 2 (Fin.ext (by simp [Blade.vector, e])))

theorem isNormOne_iff' {ε : Fin 3 → ℚ} (z : StructAlg ℚ (Blade.tensor ε)) :
    IsNormOne z ↔ (∀ k : Fin (2 ^ 3), (z * conjugation z) k = if (k : ℕ) = 0 then 1 else 0) ∧
      ∀ i : Fin 3, ∀ k : Fin (2 ^ 3), (k : ℕ) ≠ 1 → (k : ℕ) ≠ 2 → (k : ℕ) ≠ 4 →
        (gradeInvolution z * vec (Pi.single i 1) * conjugation z :
          StructAlg ℚ (Blade.tensor ε)) k = 0 := by
  simp only [IsNormOne, eq_one_iff, gen_eq_vec, isVector_iff']

theorem twistedMatrix_eq {ε : Fin 3 → ℚ} (z : StructAlg ℚ (Blade.tensor ε)) (M : Matrix (Fin 3) (Fin 3) ℚ)
    (h : ∀ i j : Fin 3, (gradeInvolution z * vec (Pi.single i 1) * conjugation z :
      StructAlg ℚ (Blade.tensor ε)) (Blade.vector 3 j) = M j i) : twistedMatrix z = M := by
  ext j i
  rw [twistedMatrix, gen_eq_vec, h]

theorem isNormOne_x : IsNormOne x := (isNormOne_iff' x).mpr (by decide +kernel)

theorem isEven_x : IsEven x := by
  intro k hk
  fin_cases k <;> first | rfl | (exfalso; revert hk; decide)

theorem twistedMatrix_x : twistedMatrix x = !![-7/25, 24/25, 0; -24/25, -7/25, 0; 0, 0, 1] :=
  twistedMatrix_eq x _ (by decide +kernel)

theorem twistedMatrix_xy :
    twistedMatrix (x * y) =
      !![-7/25, -2856/4225, 576/845; -24/25, 833/4225, -168/845; 0, -120/169, -119/169] :=
  twistedMatrix_eq (x * y) _ (by decide +kernel)

theorem det_twistedMatrix_x : (twistedMatrix x).det = 1 :=
  isNormOne_x.det_eq_one isEven_x

theorem isNormOne_w : IsNormOne w := (isNormOne_iff' w).mpr (by decide +kernel)

theorem not_isEven_w : ¬ IsEven w := fun h => by
  have := h ⟨1, by norm_num⟩ (by decide)
  norm_num [w] at this

theorem twistedMatrix_w : twistedMatrix w = !![7/25, -24/25, 0; -24/25, -7/25, 0; 0, 0, 1] :=
  twistedMatrix_eq w _ (by decide +kernel)

theorem det_twistedMatrix_w : (twistedMatrix w).det = -1 := by
  rw [twistedMatrix_w, Matrix.det_fin_three]
  norm_num

/-- The element `1 + e₁`, whose norm `(1 + e₁)(1 - e₁) = 1 - e₁²` vanishes. -/
def u : StructAlg ℚ (Blade.tensor εp) := ![1, 1, 0, 0, 0, 0, 0, 0]

theorem not_isNormOne_u : ¬ IsNormOne u := fun h => by
  have := ((isNormOne_iff' _).mp h).1 ⟨0, by norm_num⟩
  revert this
  decide +kernel

/-- The left multiplication by `x` as a point of `Spin(3)` over `ℚ`. -/
noncomputable def gx : GL (Fin (2 ^ 3)) ℚ :=
  ⟨leftMatrix x, leftMatrix (conjugation x),
    by rw [← leftMatrix_mul, isNormOne_x.1, leftMatrix_one],
    by rw [← leftMatrix_mul, isNormOne_x.conjugation_mul_self, leftMatrix_one]⟩

theorem gx_mem : gx ∈ (MatrixAlgGroup.spinGroup εp fun _ => isUnit_one).points ℚ := by
  rw [MatrixAlgGroup.mem_spinGroup_points,
    MatrixAlgGroup.firstColumn_of_eq (ε := εp) (g := gx) (y := x) rfl]
  exact ⟨⟨rfl, isNormOne_x⟩, isEven_x⟩

theorem spinCovering_gx :
    (MatrixAlgGroup.spinCovering (fun _ => isUnit_one) ℚ ⟨gx, gx_mem⟩).val.val =
      !![-7/25, 24/25, 0; -24/25, -7/25, 0; 0, 0, 1] := by
  rw [MatrixAlgGroup.spinCovering_apply,
    MatrixAlgGroup.firstColumn_of_eq (ε := εp) (g := gx) (y := x) rfl]
  exact twistedMatrix_x

theorem not_isPin_u : ¬ IsPin u := fun h => by
  have h1 := h.pinNorm_mul_self
  have h0 : pinNorm u = 0 := by
    rw [pinNorm]
    decide +kernel
  rw [h0, mul_zero] at h1
  exact zero_ne_one h1

/-! ### A reflection in the Pin group of `v₁² + v₂² + v₃²` -/

/-- The coordinates `(3/5, 4/5, 0)` of a unit vector. -/
def vu : Fin 3 → ℚ := ![3/5, 4/5, 0]

theorem quadForm_vu : quadForm (algebraMap ℚ ℚ ∘ εp) vu * quadForm (algebraMap ℚ ℚ ∘ εp) vu = 1 := by
  norm_num [quadForm, vu, Fin.sum_univ_three]

theorem isPin_vu : IsPin (vec vu : StructAlg ℚ (Blade.tensor (algebraMap ℚ ℚ ∘ εp))) :=
  isPin_vec quadForm_vu

theorem pinNorm_vu : pinNorm (vec vu : StructAlg ℚ (Blade.tensor (algebraMap ℚ ℚ ∘ εp))) = -1 := by
  rw [pinNorm]
  decide +kernel

theorem not_isNormOne_vu :
    ¬ IsNormOne (vec vu : StructAlg ℚ (Blade.tensor (algebraMap ℚ ℚ ∘ εp))) := fun h => by
  have := h.pinNorm_eq_one
  rw [pinNorm_vu] at this
  norm_num at this

theorem twistedMatrix_vu :
    twistedMatrix (vec vu : StructAlg ℚ (Blade.tensor (algebraMap ℚ ℚ ∘ εp))) =
      !![-7/25, 24/25, 0; 24/25, 7/25, 0; 0, 0, -1] :=
  twistedMatrix_eq _ _ (by decide +kernel)

theorem pinCovering_vu :
    (MatrixAlgGroup.pinCovering (fun _ => isUnit_one) ℚ
      (MatrixAlgGroup.pinPoint (ε := εp) (fun _ => isUnit_one) isPin_vu)).val.val =
      !![7/25, -24/25, 0; -24/25, -7/25, 0; 0, 0, 1] := by
  rw [MatrixAlgGroup.pinCovering_apply, MatrixAlgGroup.firstColumn_of_eq (ε := εp)
    (g := (MatrixAlgGroup.pinPoint (ε := εp) (fun _ => isUnit_one) isPin_vu).val)
    (y := vec vu) rfl, pinNorm_vu, twistedMatrix_vu]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num

theorem det_pinCovering_vu :
    (MatrixAlgGroup.pinCovering (fun _ => isUnit_one) ℚ
      (MatrixAlgGroup.pinPoint (ε := εp) (fun _ => isUnit_one) isPin_vu)).val.val.det = -1 :=
  MatrixAlgGroup.det_pinCovering_pinPoint_vec _ ℚ quadForm_vu

end Tests.AlgebraicGroupsSpin
