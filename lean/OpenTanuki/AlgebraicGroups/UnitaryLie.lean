import OpenTanuki.AlgebraicGroups.Unitary
import Catalogue.Su2LieAlgebra
import Catalogue.Su3LieAlgebra

/-! The catalogue's Lie algebra `su(2)`, in its basis `u_a = -(i/2) σ_a` of the Pauli matrices, is
the Lie algebra of the real special unitary group `SU(2)`, with `u_a` sent to the real form of
`-(i/2) σ_a`. Likewise the catalogue's `su(3)`, in its basis `T_a = -(i/2) λ_a` of the Gell-Mann
matrices, is the Lie algebra of `SU(3)`, with `T_a` sent to the real form of `-(i/2) λ_a`. -/

namespace OpenTanuki.AlgebraicGroups

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace MatrixAlgGroup

open Catalogue

/-- Twice the real forms of `u_a = -(i/2) σ_a`, with integer entries. -/
def su2Matrix : Fin 3 → Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℤ :=
  ![!![0, 0, 0, 1; 0, 0, 1, 0; 0, -1, 0, 0; -1, 0, 0, 0],
    !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0],
    !![0, 0, 1, 0; 0, 0, 0, -1; -1, 0, 0, 0; 0, 1, 0, 0]]

theorem su2Matrix_commutator (a b : Fin 3) :
    ∑ c, (2 * So3LieAlgebra.tensor ℤ a b c) • su2Matrix c = su2Matrix a * su2Matrix b -
      su2Matrix b * su2Matrix a := by
  revert a b
  decide

private theorem su2Matrix_props (c : Fin 3) : (su2Matrix c)ᵀ = -su2Matrix c ∧
    su2Matrix c * complexStructure 2 ℤ = complexStructure 2 ℤ * su2Matrix c ∧
    (complexPart (su2Matrix c)).trace = 0 := by
  revert c
  decide

private theorem complexStructure_two :
    complexStructure 2 ℤ = !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] := by
  decide

/-- The real forms of `u_a = -(i/2) σ_a`. -/
noncomputable def su2RealMatrix (c : Fin 3) : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℝ :=
  (1 / 2 : ℝ) • (su2Matrix c).map (Int.cast : ℤ → ℝ)

private theorem su2_int_mem (c : Fin 3) :
    (su2Matrix c).map (Int.cast : ℤ → ℝ) ∈ (specialUnitary.{0} 2).lieAlgebra ℝ := by
  obtain ⟨h1, h2, h3⟩ := su2Matrix_props c
  rw [mem_lieAlgebra_specialUnitary, mem_lieAlgebra_unitary]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change ((su2Matrix c)ᵀ).map (Int.castRingHom ℝ) = _
    rw [h1]
    exact Matrix.map_neg _ (map_neg (Int.castRingHom ℝ)) _
  · change (su2Matrix c).map (Int.castRingHom ℝ) * complexStructure 2 ℝ =
      complexStructure 2 ℝ * (su2Matrix c).map (Int.castRingHom ℝ)
    rw [← map_complexStructure (Int.castRingHom ℝ)]
    have := congrArg (RingHom.mapMatrix (Int.castRingHom ℝ)) h2
    simpa only [map_mul, RingHom.mapMatrix_apply] using this
  · change (complexPart ((su2Matrix c).map (Int.castRingHom ℝ))).trace = 0
    rw [complexPart_map, ← AddMonoidHom.map_trace, h3, map_zero]

private theorem su2_commutator (a b : Fin 3) :
    ∑ c, So3LieAlgebra.tensor ℝ a b c • su2RealMatrix c =
      su2RealMatrix a * su2RealMatrix b - su2RealMatrix b * su2RealMatrix a := by
  have h := commutator_map_intCast (R := ℝ) (T := fun a b c => 2 * So3LieAlgebra.tensor ℝ a b c)
    (fun a b c => 2 * So3LieAlgebra.tensor ℤ a b c) (fun a b c => by
      simp only [Int.cast_mul, Int.cast_ofNat, So3LieAlgebra.tensor]
      split_ifs <;> simp) su2Matrix su2Matrix_commutator a b
  have hR : su2RealMatrix a * su2RealMatrix b - su2RealMatrix b * su2RealMatrix a =
      (1 / 4 : ℝ) • ((su2Matrix a).map (Int.cast : ℤ → ℝ) * (su2Matrix b).map Int.cast -
        (su2Matrix b).map (Int.cast : ℤ → ℝ) * (su2Matrix a).map Int.cast) := by
    simp only [su2RealMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub]
    norm_num
  rw [hR, ← h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [su2RealMatrix, smul_smul]
  congr 1
  ring

private theorem su2_indep : LinearIndependent ℝ su2RealMatrix := by
  have h := linearIndependent_of_entries (R := ℝ) (fun c => (su2Matrix c).map (Int.cast : ℤ → ℝ))
    (fun b => (![0, 1, 0] b, ![3, 0, 2] b)) (fun a b => by
      fin_cases a <;> fin_cases b <;> simp [su2Matrix])
  have := h.units_smul (fun _ => Units.mk0 (1 / 2 : ℝ) (by norm_num))
  exact this

private theorem su2_hspan (X : Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℝ)
    (hX : X ∈ (specialUnitary.{0} 2).lieAlgebra ℝ) :
    ∃ c : Fin 3 → ℝ, ∑ a, c a • su2RealMatrix a = X := by
  rw [mem_lieAlgebra_specialUnitary, mem_lieAlgebra_unitary] at hX
  obtain ⟨⟨hT, hJ⟩, htr⟩ := hX
  have hJℝ : complexStructure 2 ℝ =
      !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] := by
    rw [← map_complexStructure (Int.castRingHom ℝ), complexStructure_two]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hs : ∀ i j, X j i = -X i j := fun i j => congrFun (congrFun hT i) j
  have hc : ∀ i j, (X * complexStructure 2 ℝ) i j = (complexStructure 2 ℝ * X) i j :=
    fun i j => by rw [hJ]
  have tre := congrArg QuadraticAlgebra.re htr
  have tim := congrArg QuadraticAlgebra.im htr
  simp only [Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, complexPart, Matrix.of_apply,
    QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_zero,
    QuadraticAlgebra.im_zero] at tre tim
  change X 0 0 + X 1 1 = 0 at tre
  change X 2 0 + X 3 1 = 0 at tim
  have s00 := hs 0 0
  have s01 := hs 0 1
  have s02 := hs 0 2
  have s03 := hs 0 3
  have s10 := hs 1 0
  have s11 := hs 1 1
  have s12 := hs 1 2
  have s13 := hs 1 3
  have s20 := hs 2 0
  have s21 := hs 2 1
  have s22 := hs 2 2
  have s23 := hs 2 3
  have s30 := hs 3 0
  have s31 := hs 3 1
  have s32 := hs 3 2
  have s33 := hs 3 3
  have c00 := hc 0 0
  have c01 := hc 0 1
  have c02 := hc 0 2
  have c03 := hc 0 3
  have c10 := hc 1 0
  have c11 := hc 1 1
  have c12 := hc 1 2
  have c13 := hc 1 3
  have c20 := hc 2 0
  have c21 := hc 2 1
  have c22 := hc 2 2
  have c23 := hc 2 3
  have c30 := hc 3 0
  have c31 := hc 3 1
  have c32 := hc 3 2
  have c33 := hc 3 3
  simp [hJℝ, Matrix.mul_apply, Fin.sum_univ_four] at c00 c01 c02 c03 c10 c11 c12 c13 c20 c21 c22 c23 c30 c31 c32 c33
  refine ⟨![2 * X 0 3, 2 * X 1 0, 2 * X 0 2], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [su2RealMatrix, su2Matrix, Fin.sum_univ_three] <;>
    linarith [s00, s01, s02, s03, s10, s11, s12, s13, s20, s21, s22, s23, s30, s31, s32, s33, c00, c01, c02, c03, c10, c11, c12, c13, c20, c21, c22, c23, c30, c31, c32, c33, tre, tim]

/-- `su(2)` in its basis `u_a` is the Lie algebra of `SU(2)`, sending `u_a` to the real form of
`-(i/2) σ_a`. -/
noncomputable def su2LieEquiv : Su2LieAlgebra ℝ ≃ₗ⁅ℝ⁆ (specialUnitary.{0} 2).lieAlgebra ℝ :=
  lieEquivOfCommutators So3LieAlgebra.mul_self So3LieAlgebra.leibniz _ su2RealMatrix
    su2_commutator su2_indep (fun c => LieSubalgebra.smul_mem _ _ (su2_int_mem c)) su2_hspan

/-- The isomorphism `su2LieEquiv` sends `u_a` to the real form of `-(i/2) σ_a`. -/
theorem su2LieEquiv_basis (c : Fin 3) :
    ((su2LieEquiv (Su2LieAlgebra.basis ℝ c) : (specialUnitary.{0} 2).lieAlgebra ℝ) :
      Matrix (Fin (2 + 2)) (Fin (2 + 2)) ℝ) = su2RealMatrix c :=
  lieEquivOfCommutators_basis _ _ _ _ _ _ _ _ _

/-- The Lie algebra of the real special unitary group `SU(2)` is `su(2)`. -/
noncomputable def lieAlgebraEquiv_specialUnitary_two :
    (specialUnitary.{0} 2).lieAlgebra ℝ ≃ₗ⁅ℝ⁆ Su2LieAlgebra ℝ :=
  su2LieEquiv.symm

/-! ### The Lie algebra of `SU(3)` -/

/-- Integer matrices `M_a` such that `s_a M_a` is six times the real form of `T_a = -(i/2) λ_a`,
for the Gell-Mann matrices `λ_a`, with `s_a = 3` for `a < 7` and `s_7 = √3`. -/
def su3IntMatrix : Fin 8 → Matrix (Fin (3 + 3)) (Fin (3 + 3)) ℤ :=
  ![!![0, 0, 0, 0, 1, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0],
    !![0, -1, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, -1, 0; 0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 1, 0, 0; 0, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0; 0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 0; -1, 0, 0, 0, 0, 0],
    !![0, 0, -1, 0, 0, 0; 0, 0, 0, 0, 0, 0; 1, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 0, 0; 0, 0, 0, 1, 0, 0],
    !![0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0; 0, -1, 0, 0, 0, 0],
    !![0, 0, 0, 0, 0, 0; 0, 0, -1, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0; 0, 0, 0, 0, 0, -1; 0, 0, 0, 0, 1, 0],
    !![0, 0, 0, 1, 0, 0; 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, -2; -1, 0, 0, 0, 0, 0; 0, -1, 0, 0, 0, 0; 0, 0, 2, 0, 0, 0]]

/-- The scales `s_a` in `ℤ[√3]`: `3` for `a < 7` and `√3` for `a = 7`. -/
def su3Scale : Fin 8 → ℤ√3 :=
  ![3, 3, 3, 3, 3, 3, 3, Zsqrtd.sqrtd]

/-- Six times the real forms of `T_a = -(i/2) λ_a`, with entries in `ℤ[√3]`. -/
def su3Matrix (c : Fin 8) : Matrix (Fin (3 + 3)) (Fin (3 + 3)) (ℤ√3) :=
  su3Scale c • (su3IntMatrix c).map (Int.cast : ℤ → ℤ√3)

/-- The commutators of the matrices `su3Matrix` follow the constants `g = 2f` of the catalogue in
`ℤ[√3]`. -/
theorem su3Matrix_commutator (a b : Fin 8) :
    ∑ c, (3 * Su3LieAlgebra.tensorZ a b c) • su3Matrix c =
      su3Matrix a * su3Matrix b - su3Matrix b * su3Matrix a := by
  rw [Su3LieAlgebra.tensorZ_eq_table]
  revert a b
  decide +kernel

private theorem su3IntMatrix_props (c : Fin 8) : (su3IntMatrix c)ᵀ = -su3IntMatrix c ∧
    su3IntMatrix c * complexStructure 3 ℤ = complexStructure 3 ℤ * su3IntMatrix c ∧
    (complexPart (su3IntMatrix c)).trace = 0 := by
  revert c
  decide +kernel

/-- The real forms of `T_a = -(i/2) λ_a`. -/
noncomputable def su3RealMatrix (c : Fin 8) : Matrix (Fin (3 + 3)) (Fin (3 + 3)) ℝ :=
  (1 / 6 : ℝ) • (su3Matrix c).map Su3LieAlgebra.toReal

private theorem map_smul_ringHom {A B : Type*} [CommRing A] [CommRing B] {m : ℕ} (f : A →+* B)
    (r : A) (M : Matrix (Fin m) (Fin m) A) : (r • M).map f = f r • M.map f := by
  ext i j
  simp

/-- The real forms of `T_a` are `s_a / 6` times the integer matrices `M_a`. -/
theorem su3RealMatrix_eq (c : Fin 8) :
    su3RealMatrix c =
      (Su3LieAlgebra.toReal (su3Scale c) / 6) • (su3IntMatrix c).map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp only [su3RealMatrix, su3Matrix, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, map_mul,
    map_intCast]
  ring

private theorem toReal_su3Scale_ne_zero (c : Fin 8) : Su3LieAlgebra.toReal (su3Scale c) ≠ 0 := by
  have hs : Su3LieAlgebra.toReal Zsqrtd.sqrtd = Real.sqrt 3 := by
    simp [Su3LieAlgebra.toReal, Zsqrtd.lift_apply_apply]
  have h3 : Su3LieAlgebra.toReal 3 = 3 := map_ofNat _ 3
  fin_cases c <;> simp [su3Scale, hs, h3]

private theorem int_mem_specialUnitary {n : ℕ} (M : Matrix (Fin (n + n)) (Fin (n + n)) ℤ)
    (h1 : Mᵀ = -M) (h2 : M * complexStructure n ℤ = complexStructure n ℤ * M)
    (h3 : (complexPart M).trace = 0) :
    M.map (Int.cast : ℤ → ℝ) ∈ (specialUnitary.{0} n).lieAlgebra ℝ := by
  rw [mem_lieAlgebra_specialUnitary, mem_lieAlgebra_unitary]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · change (Mᵀ).map (Int.castRingHom ℝ) = _
    rw [h1]
    exact Matrix.map_neg _ (map_neg (Int.castRingHom ℝ)) _
  · change M.map (Int.castRingHom ℝ) * complexStructure n ℝ =
      complexStructure n ℝ * M.map (Int.castRingHom ℝ)
    rw [← map_complexStructure (Int.castRingHom ℝ)]
    have := congrArg (RingHom.mapMatrix (Int.castRingHom ℝ)) h2
    simpa only [map_mul, RingHom.mapMatrix_apply] using this
  · change (complexPart (M.map (Int.castRingHom ℝ))).trace = 0
    rw [complexPart_map, ← AddMonoidHom.map_trace, h3, map_zero]

private theorem su3_mem (c : Fin 8) : su3RealMatrix c ∈ (specialUnitary.{0} 3).lieAlgebra ℝ := by
  obtain ⟨h1, h2, h3⟩ := su3IntMatrix_props c
  rw [su3RealMatrix_eq]
  exact LieSubalgebra.smul_mem _ _ (int_mem_specialUnitary _ h1 h2 h3)

private theorem su3_commutator (a b : Fin 8) :
    ∑ c, Su3LieAlgebra.tensor a b c • su3RealMatrix c =
      su3RealMatrix a * su3RealMatrix b - su3RealMatrix b * su3RealMatrix a := by
  have h := congrArg Su3LieAlgebra.toReal.mapMatrix (su3Matrix_commutator a b)
  simp only [map_sum, map_sub, map_mul, RingHom.mapMatrix_apply, map_smul_ringHom, map_ofNat] at h
  have hR : su3RealMatrix a * su3RealMatrix b - su3RealMatrix b * su3RealMatrix a =
      (1 / 36 : ℝ) • ((su3Matrix a).map Su3LieAlgebra.toReal *
          (su3Matrix b).map Su3LieAlgebra.toReal -
        (su3Matrix b).map Su3LieAlgebra.toReal * (su3Matrix a).map Su3LieAlgebra.toReal) := by
    simp only [su3RealMatrix, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_sub]
    norm_num
  rw [hR, ← h, Finset.smul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [su3RealMatrix, smul_smul, Su3LieAlgebra.tensor_eq]
  congr 1
  ring

private theorem su3_int_indep :
    LinearIndependent ℝ fun c => (su3IntMatrix c).map (Int.cast : ℤ → ℝ) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have e : ∀ i j, (∑ c, g c • (su3IntMatrix c).map (Int.cast : ℤ → ℝ)) i j = 0 := fun i j => by
    rw [hg]
    rfl
  have e04 := e 0 4
  have e01 := e 0 1
  have e03 := e 0 3
  have e05 := e 0 5
  have e02 := e 0 2
  have e15 := e 1 5
  have e12 := e 1 2
  have e25 := e 2 5
  simp [Matrix.sum_apply, Fin.sum_univ_eight, su3IntMatrix] at e04 e01 e03 e05 e02 e15 e12 e25
  intro b
  fin_cases b <;> simp <;> linarith

private theorem su3_indep : LinearIndependent ℝ su3RealMatrix := by
  have h := su3_int_indep.units_smul fun c =>
    Units.mk0 (Su3LieAlgebra.toReal (su3Scale c) / 6)
      (div_ne_zero (toReal_su3Scale_ne_zero c) (by norm_num))
  convert h using 1
  funext c
  exact su3RealMatrix_eq c

private theorem su3_int_hspan (X : Matrix (Fin (3 + 3)) (Fin (3 + 3)) ℝ)
    (hX : X ∈ (specialUnitary.{0} 3).lieAlgebra ℝ) :
    ∃ d : Fin 8 → ℝ, ∑ a, d a • (su3IntMatrix a).map (Int.cast : ℤ → ℝ) = X := by
  rw [mem_lieAlgebra_specialUnitary, mem_lieAlgebra_unitary] at hX
  obtain ⟨⟨hT, hJ⟩, htr⟩ := hX
  have hs : ∀ i j, X j i = -X i j := fun i j => congrFun (congrFun hT i) j
  have hR := realForm_complexPart X hJ
  have hc1 : ∀ u v : Fin 3,
      X (Fin.castAdd 3 u) (Fin.natAdd 3 v) = -X (Fin.natAdd 3 u) (Fin.castAdd 3 v) := by
    intro u v
    have h1 := congrFun (congrFun hR (Fin.castAdd 3 u)) (Fin.natAdd 3 v)
    have h2 := congrFun (congrFun hR (Fin.natAdd 3 u)) (Fin.castAdd 3 v)
    rw [realForm_castAdd_natAdd] at h1
    rw [realForm_natAdd_castAdd] at h2
    rw [← h1, ← h2]
  have hc2 : ∀ u v : Fin 3,
      X (Fin.natAdd 3 u) (Fin.natAdd 3 v) = X (Fin.castAdd 3 u) (Fin.castAdd 3 v) := by
    intro u v
    have h1 := congrFun (congrFun hR (Fin.natAdd 3 u)) (Fin.natAdd 3 v)
    have h2 := congrFun (congrFun hR (Fin.castAdd 3 u)) (Fin.castAdd 3 v)
    rw [realForm_natAdd_natAdd] at h1
    rw [realForm_castAdd_castAdd] at h2
    rw [← h1, ← h2]
  have k100 : X 0 3 = -X 3 0 := hc1 0 0
  have k101 : X 0 4 = -X 3 1 := hc1 0 1
  have k102 : X 0 5 = -X 3 2 := hc1 0 2
  have k110 : X 1 3 = -X 4 0 := hc1 1 0
  have k111 : X 1 4 = -X 4 1 := hc1 1 1
  have k112 : X 1 5 = -X 4 2 := hc1 1 2
  have k120 : X 2 3 = -X 5 0 := hc1 2 0
  have k121 : X 2 4 = -X 5 1 := hc1 2 1
  have k122 : X 2 5 = -X 5 2 := hc1 2 2
  have k200 : X 3 3 = X 0 0 := hc2 0 0
  have k201 : X 3 4 = X 0 1 := hc2 0 1
  have k202 : X 3 5 = X 0 2 := hc2 0 2
  have k210 : X 4 3 = X 1 0 := hc2 1 0
  have k211 : X 4 4 = X 1 1 := hc2 1 1
  have k212 : X 4 5 = X 1 2 := hc2 1 2
  have k220 : X 5 3 = X 2 0 := hc2 2 0
  have k221 : X 5 4 = X 2 1 := hc2 2 1
  have k222 : X 5 5 = X 2 2 := hc2 2 2
  have tre := congrArg QuadraticAlgebra.re htr
  have tim := congrArg QuadraticAlgebra.im htr
  simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, complexPart, Matrix.of_apply,
    QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, QuadraticAlgebra.re_zero,
    QuadraticAlgebra.im_zero] at tre tim
  change X 0 0 + X 1 1 + X 2 2 = 0 at tre
  change X 3 0 + X 4 1 + X 5 2 = 0 at tim
  refine ⟨![-X 3 1, -X 0 1, (X 4 1 - X 3 0) / 2, -X 3 2, -X 0 2, -X 4 2, -X 1 2,
    -(X 3 0 + X 4 1) / 2], ?_⟩
  ext i j
  fin_cases i <;> fin_cases j
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 0 0]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 0 3]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [k101]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [k102]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 0 1]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 1 1]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 1 3]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 1 4]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [k112]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 0 2]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 1 2]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 2 2]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 2 3]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 2 4]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 2 5, tim]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only []
  · simp [su3IntMatrix, Fin.sum_univ_eight]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 3 3]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [k201]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [k202]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 0 4, k101]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only []
  · simp [su3IntMatrix, Fin.sum_univ_eight]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 3 4, k201]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 4 4]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [k212]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 0 5, k102]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 1 5, k112]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [tim]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 3 5, k202]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 4 5, k212]
  · simp [su3IntMatrix, Fin.sum_univ_eight]
    linarith only [hs 5 5]

private theorem su3_hspan (X : Matrix (Fin (3 + 3)) (Fin (3 + 3)) ℝ)
    (hX : X ∈ (specialUnitary.{0} 3).lieAlgebra ℝ) :
    ∃ c : Fin 8 → ℝ, ∑ a, c a • su3RealMatrix a = X := by
  obtain ⟨d, hd⟩ := su3_int_hspan X hX
  refine ⟨fun a => d a / (Su3LieAlgebra.toReal (su3Scale a) / 6), ?_⟩
  rw [← hd]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [su3RealMatrix_eq, smul_smul,
    div_mul_cancel₀ _ (div_ne_zero (toReal_su3Scale_ne_zero a) (by norm_num))]

/-- `su(3)` in its basis `T_a` is the Lie algebra of `SU(3)`, sending `T_a` to the real form of
`-(i/2) λ_a`. -/
noncomputable def su3LieEquiv : Su3LieAlgebra ≃ₗ⁅ℝ⁆ (specialUnitary.{0} 3).lieAlgebra ℝ :=
  lieEquivOfCommutators
    (StructAlg.mul_self_of_tensor (fun i j k => Su3LieAlgebra.tensor_lie.2.1 j i k)
      Su3LieAlgebra.tensor_lie.1)
    (StructAlg.leibniz_of_tensor Su3LieAlgebra.tensor_lie.2.2) _ su3RealMatrix su3_commutator
    su3_indep su3_mem su3_hspan

/-- The isomorphism `su3LieEquiv` sends `T_a` to the real form of `-(i/2) λ_a`. -/
theorem su3LieEquiv_basis (c : Fin 8) :
    ((su3LieEquiv (Su3LieAlgebra.basis c) : (specialUnitary.{0} 3).lieAlgebra ℝ) :
      Matrix (Fin (3 + 3)) (Fin (3 + 3)) ℝ) = su3RealMatrix c :=
  lieEquivOfCommutators_basis _ _ _ _ _ _ _ _ _

/-- The Lie algebra of the real special unitary group `SU(3)` is `su(3)`. -/
noncomputable def lieAlgebraEquiv_specialUnitary_three :
    (specialUnitary.{0} 3).lieAlgebra ℝ ≃ₗ⁅ℝ⁆ Su3LieAlgebra :=
  su3LieEquiv.symm

end MatrixAlgGroup

end OpenTanuki.AlgebraicGroups
