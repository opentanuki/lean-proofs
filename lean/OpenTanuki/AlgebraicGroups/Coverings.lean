import OpenTanuki.AlgebraicGroups.Spin
import OpenTanuki.AlgebraicGroups.Unitary
import Catalogue.Quaternions
import Mathlib.Algebra.QuaternionBasis

/-! The unit quaternions as `Spin(3)` and the rotation covering.

For the form `v₁² + v₂² + v₃²` (coefficients `ε_i = 1`), the quaternions are the even Clifford
algebra: `a + bi + cj + dk ↦ a - b e₂e₃ + c e₁e₃ - d e₁e₂` is an injective algebra homomorphism
onto the even elements that carries quaternion conjugation to Clifford conjugation. It restricts to
an isomorphism from the unit quaternions onto the points of `Spin(3)` over every coefficient
algebra, with linear coordinates both ways, and the covering `Spin(3) → SO(3)` composed with it is
the catalogue's quaternion rotation matrix `q ↦ (v ↦ q v q̄)`, for every quaternion `q`.

A `2 × 2` matrix lies in `SO(2)` exactly when it is `[[a, -b], [b, a]]` with `a² + b² = 1`, the
real form of the unit complex number `a + bi`. -/

namespace OpenTanuki.AlgebraicGroups

open Matrix MvPolynomial Catalogue Clifford Quaternion GroupTheory.Coordinates

universe u v

namespace Spin3

variable {S : Type*} [CommRing S] {ε : Fin 3 → S}

/-- For `ε_i = 1` the signs of products of blades are those over the integers. -/
theorem sign_eq_cast (h : ∀ i, ε i = 1) (a b : ℕ) :
    Blade.sign ε a b = ((Blade.sign (fun _ : Fin 3 => (1 : ℤ)) a b : ℤ) : S) := by
  rw [← eq_intCast (Int.castRingHom S), Blade.map_sign]
  congr 1
  funext i
  simp [h]

private theorem basis_mul_basis_of_sign (h : ∀ i, ε i = 1) (a b c : Fin (2 ^ 3)) (s : ℤ)
    (hs : Blade.sign (fun _ : Fin 3 => (1 : ℤ)) a b = s) (hc : (a : ℕ) ^^^ (b : ℕ) = c) :
    (StructAlg.basis a * StructAlg.basis b : StructAlg S (Blade.tensor ε)) =
      (s : S) • StructAlg.basis c := by
  rw [basis_mul_basis, sign_eq_cast h, hs]
  congr 2
  exact Fin.ext hc

/-- The blade of the given index among the `8` blades of the Clifford algebra in dimension `3`. -/
private noncomputable abbrev e (k : ℕ) (hk : k < 2 ^ 3 := by norm_num) : StructAlg S (Blade.tensor ε) :=
  StructAlg.basis ⟨k, hk⟩

/-- The quaternion units `i ↦ -e₂e₃`, `j ↦ e₁e₃`, `k ↦ -e₁e₂` in the Clifford algebra of
`v₁² + v₂² + v₃²`. -/
noncomputable def quaternionBasis (h : ∀ i, ε i = 1) :
    QuaternionAlgebra.Basis (StructAlg S (Blade.tensor ε)) (-1 : S) 0 (-1) where
  i := -e 6
  j := e 5
  k := -e 3
  i_mul_i := by
    rw [neg_mul_neg, basis_mul_basis_of_sign h _ _ ⟨0, by norm_num⟩ (-1) (by decide) (by decide),
      zero_smul, add_zero, Int.cast_neg, Int.cast_one]
    rfl
  j_mul_j := by
    rw [basis_mul_basis_of_sign h _ _ ⟨0, by norm_num⟩ (-1) (by decide) (by decide),
      Int.cast_neg, Int.cast_one]
    rfl
  i_mul_j := by
    rw [neg_mul, basis_mul_basis_of_sign h _ _ ⟨3, by norm_num⟩ 1 (by decide) (by decide),
      Int.cast_one, one_smul]
  j_mul_i := by
    rw [mul_neg, basis_mul_basis_of_sign h _ _ ⟨3, by norm_num⟩ (-1) (by decide) (by decide),
      zero_smul, zero_sub, Int.cast_neg, Int.cast_one, neg_one_smul, neg_neg]

/-- The quaternions as the even Clifford algebra of `v₁² + v₂² + v₃²`:
`a + bi + cj + dk ↦ a - b e₂e₃ + c e₁e₃ - d e₁e₂`. -/
noncomputable def ofQuaternion (h : ∀ i, ε i = 1) : ℍ[S] →ₐ[S] StructAlg S (Blade.tensor ε) :=
  (quaternionBasis h).liftHom

/-- The coordinates of the image of `a + bi + cj + dk`: `a` at `e_∅`, `-d` at `e₁e₂`, `c` at
`e₁e₃`, `-b` at `e₂e₃`, and `0` at the blades of odd grade. -/
theorem ofQuaternion_apply (h : ∀ i, ε i = 1) (q : ℍ[S]) (k : Fin (2 ^ 3)) :
    (ofQuaternion h q : StructAlg S (Blade.tensor ε)) k =
      ![q.re, 0, 0, -q.imK, 0, q.imJ, -q.imI, 0] k := by
  simp only [ofQuaternion, QuaternionAlgebra.Basis.liftHom_apply, QuaternionAlgebra.Basis.lift,
    quaternionBasis, Algebra.algebraMap_eq_smul_one, StructAlg.add_apply, StructAlg.smul_apply,
    StructAlg.neg_apply, Clifford.one_apply, StructAlg.basis_apply]
  fin_cases k <;> simp

theorem isEven_ofQuaternion (h : ∀ i, ε i = 1) (q : ℍ[S]) : IsEven (ofQuaternion h q) := by
  intro k hk
  rw [ofQuaternion_apply]
  fin_cases k <;> first | rfl | (exfalso; revert hk; decide)

theorem ofQuaternion_injective (h : ∀ i, ε i = 1) :
    Function.Injective (ofQuaternion h : ℍ[S] → StructAlg S (Blade.tensor ε)) := by
  intro q r hqr
  have e : ∀ k, ofQuaternion h q k = ofQuaternion h r k := fun k => congrFun hqr k
  have e0 := e ⟨0, by norm_num⟩
  have e3 := e ⟨3, by norm_num⟩
  have e5 := e ⟨5, by norm_num⟩
  have e6 := e ⟨6, by norm_num⟩
  simp only [ofQuaternion_apply] at e0 e3 e5 e6
  ext <;> simp_all

/-- Quaternion conjugation is Clifford conjugation. -/
private theorem conjugation_sign_values : ∀ k : Fin (2 ^ 3),
    ((-1 : ℤ) ^ Blade.grade 3 (k : ℕ) * (-1) ^ Blade.swaps 3 k k) =
      ![1, -1, -1, -1, -1, -1, -1, 1] k := by
  decide

theorem ofQuaternion_star (h : ∀ i, ε i = 1) (q : ℍ[S]) :
    ofQuaternion h (star q) = conjugation (ofQuaternion h q) := by
  refine StructAlg.ext fun k => ?_
  have hc : ((-1 : S) ^ Blade.grade 3 (k : ℕ) * (-1) ^ Blade.swaps 3 k k) =
      ((![1, -1, -1, -1, -1, -1, -1, 1] k : ℤ) : S) := by
    rw [← conjugation_sign_values k]
    push_cast
    ring
  rw [conjugation_apply, hc, ofQuaternion_apply, ofQuaternion_apply]
  fin_cases k <;> simp

/-- The quaternion `q` with the coordinates of an even element `x`: `x = ψ(q)`. -/
def toQuaternion (x : StructAlg S (Blade.tensor ε)) : ℍ[S] :=
  ⟨x ⟨0, by norm_num⟩, -x ⟨6, by norm_num⟩, x ⟨5, by norm_num⟩, -x ⟨3, by norm_num⟩⟩

theorem ofQuaternion_toQuaternion (h : ∀ i, ε i = 1) {x : StructAlg S (Blade.tensor ε)}
    (hx : IsEven x) : ofQuaternion h (toQuaternion x) = x := by
  refine StructAlg.ext fun k => ?_
  rw [ofQuaternion_apply]
  fin_cases k <;> simp [toQuaternion] <;> exact (hx _ (by decide)).symm

theorem toQuaternion_ofQuaternion (h : ∀ i, ε i = 1) (q : ℍ[S]) :
    toQuaternion (ofQuaternion h q : StructAlg S (Blade.tensor ε)) = q := by
  ext <;> simp [toQuaternion, ofQuaternion_apply]

/-- A vector is a pure quaternion times the top blade: `w = ψ(w₁ i + w₂ j + w₃ k) e₁e₂e₃`. -/
theorem vec_eq (h : ∀ i, ε i = 1) (w : Fin 3 → S) :
    (vec w : StructAlg S (Blade.tensor ε)) =
      ofQuaternion h (Quaternions.ofPure S w) * StructAlg.basis topIdx := by
  have h6 : (e 6 * StructAlg.basis topIdx : StructAlg S (Blade.tensor ε)) = -e 1 := by
    rw [basis_mul_basis_of_sign h _ _ ⟨1, by norm_num⟩ (-1) (by decide) (by decide),
      Int.cast_neg, Int.cast_one, neg_one_smul]
  have h5 : (e 5 * StructAlg.basis topIdx : StructAlg S (Blade.tensor ε)) = e 2 := by
    rw [basis_mul_basis_of_sign h _ _ ⟨2, by norm_num⟩ 1 (by decide) (by decide), Int.cast_one,
      one_smul]
  have h3 : (e 3 * StructAlg.basis topIdx : StructAlg S (Blade.tensor ε)) = -e 4 := by
    rw [basis_mul_basis_of_sign h _ _ ⟨4, by norm_num⟩ (-1) (by decide) (by decide),
      Int.cast_neg, Int.cast_one, neg_one_smul]
  simp only [ofQuaternion, QuaternionAlgebra.Basis.liftHom_apply, QuaternionAlgebra.Basis.lift,
    quaternionBasis, Quaternions.ofPure, LinearMap.coe_mk, AddHom.coe_mk, map_zero, zero_add,
    add_mul, smul_mul_assoc, neg_mul, h6, h5, h3, smul_neg, neg_neg]
  rw [vec_eq_sum, Fin.sum_univ_three]
  rfl

/-- The quaternion sandwich `q u q̄` of a pure quaternion `u` is the pure quaternion with the
coordinates of the catalogue's rotation matrix applied to those of `u`. -/
theorem mul_ofPure_mul_star (q : ℍ[S]) (w : Fin 3 → S) :
    q * Quaternions.ofPure S w * star q = Quaternions.ofPure S
      ((Matrix.of fun r c => eval ![q.re, q.imI, q.imJ, q.imK]
        (quaternionRotationMatrix S (finProdFinEquiv (r, c)))) *ᵥ w) := by
  ext <;>
    simp [Quaternions.ofPure, quaternionRotationMatrix, vecOfMatrix, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three] <;> ring

/-- The catalogue's quaternion rotation matrix of `q`, evaluated at the coordinates of `q`. -/
noncomputable def rotation (q : ℍ[S]) : Matrix (Fin 3) (Fin 3) S :=
  Matrix.of fun r c => eval ![q.re, q.imI, q.imJ, q.imK]
    (quaternionRotationMatrix S (finProdFinEquiv (r, c)))

/-- Conjugating a vector by the image of a quaternion `q` applies the catalogue's quaternion
rotation matrix of `q`, for every quaternion. -/
theorem ofQuaternion_mul_vec_mul (h : ∀ i, ε i = 1) (q : ℍ[S]) (w : Fin 3 → S) :
    ofQuaternion h q * vec w * conjugation (ofQuaternion h q) = vec (rotation q *ᵥ w) := by
  rw [vec_eq h w, ← ofQuaternion_star,
    show ofQuaternion h q * (ofQuaternion h (Quaternions.ofPure S w) * StructAlg.basis topIdx) *
        ofQuaternion h (star q) = ofQuaternion h q * ofQuaternion h (Quaternions.ofPure S w) *
          (StructAlg.basis topIdx * ofQuaternion h (star q)) by noncomm_ring,
    basis_top_mul_of_even (isEven_ofQuaternion h _), ← map_mul, ← mul_assoc, ← map_mul,
    mul_ofPure_mul_star, vec_eq h]
  rfl

/-- The twisted matrix of the image of a quaternion `q` is the catalogue's quaternion rotation
matrix of `q`. -/
theorem twistedMatrix_ofQuaternion (h : ∀ i, ε i = 1) (q : ℍ[S]) :
    twistedMatrix (ofQuaternion h q) = rotation q := by
  ext j i
  simp only [twistedMatrix, (isEven_ofQuaternion h q).gradeInvolution_eq, gen_eq_vec,
    ofQuaternion_mul_vec_mul, vec_apply_vector, Matrix.mulVec_single_one]
  rfl

/-- The image of a unit quaternion lies in `Spin(3)`. -/
theorem isNormOne_ofQuaternion (h : ∀ i, ε i = 1) {q : ℍ[S]} (hq : q * star q = 1) :
    IsNormOne (ofQuaternion h q) := by
  refine ⟨by rw [← ofQuaternion_star, ← map_mul, hq, map_one], fun i => ?_⟩
  rw [(isEven_ofQuaternion h q).gradeInvolution_eq, gen_eq_vec, ofQuaternion_mul_vec_mul]
  exact isVector_vec _

theorem mul_star_toQuaternion (h : ∀ i, ε i = 1) {x : StructAlg S (Blade.tensor ε)}
    (hx : IsNormOne x) (he : IsEven x) : toQuaternion x * star (toQuaternion x) = 1 := by
  apply ofQuaternion_injective h
  rw [map_mul, ofQuaternion_star, ofQuaternion_toQuaternion h he, hx.1, map_one]

theorem star_mul_toQuaternion (h : ∀ i, ε i = 1) {x : StructAlg S (Blade.tensor ε)}
    (hx : IsNormOne x) (he : IsEven x) : star (toQuaternion x) * toQuaternion x = 1 := by
  apply ofQuaternion_injective h
  rw [map_mul, ofQuaternion_star, ofQuaternion_toQuaternion h he, hx.conjugation_mul_self,
    map_one]

end Spin3

namespace MatrixAlgGroup

open Spin3

variable {R : Type u} [CommRing R] [Invertible (2 : R)] {S : Type v} [CommRing S] [Algebra R S]

omit [Invertible (2 : R)] in
private theorem one_coeff : ∀ i, (algebraMap R S ∘ (1 : Fin 3 → R)) i = 1 :=
  fun _ => map_one _

omit [Invertible (2 : R)] in
private theorem isUnit_one_coeff : ∀ i, IsUnit ((1 : Fin 3 → R) i) := fun _ => isUnit_one

/-- The left multiplication by the image of a unit quaternion, a point of `Spin(3)`. -/
private noncomputable def spinPointOf (R : Type u) [CommRing R] [Algebra R S]
    (q : _root_.unitary ℍ[S]) : GL (Fin (2 ^ 3)) S :=
  ⟨leftMatrix (ofQuaternion (one_coeff (R := R)) (q : ℍ[S])),
    leftMatrix (ofQuaternion (one_coeff (R := R)) (star (q : ℍ[S]))),
    by rw [← leftMatrix_mul, ← map_mul, Unitary.mul_star_self_of_mem q.2, map_one, leftMatrix_one],
    by rw [← leftMatrix_mul, ← map_mul, Unitary.star_mul_self_of_mem q.2, map_one,
      leftMatrix_one]⟩

private theorem spinPointOf_mem (q : _root_.unitary ℍ[S]) :
    spinPointOf R q ∈ (spinGroup (1 : Fin 3 → R) isUnit_one_coeff).points S := by
  have hx := firstColumn_of_eq (ε := (1 : Fin 3 → R)) (g := spinPointOf R q)
    (y := ofQuaternion (one_coeff (R := R)) (q : ℍ[S])) rfl
  rw [mem_spinGroup_points, hx]
  exact ⟨⟨rfl, isNormOne_ofQuaternion one_coeff (Unitary.mul_star_self_of_mem q.2)⟩,
    isEven_ofQuaternion one_coeff _⟩

/-- The isomorphism between the unit quaternions `Sp(1)` and the points of `Spin(3)` for the form
`v₁² + v₂² + v₃²` over every coefficient algebra: `q ↦ L_{ψ(q)}`, whose entries are linear in
the coordinates of `q`, with inverse reading `q` off the entries `0`, `6`, `5`, `3` of the first
column. -/
noncomputable def unitQuaternionEquivSpin3 :
    _root_.unitary ℍ[S] ≃* (spinGroup (1 : Fin 3 → R) isUnit_one_coeff).points S where
  toFun q := ⟨spinPointOf R q, spinPointOf_mem q⟩
  invFun g := ⟨toQuaternion (firstColumn (1 : Fin 3 → R) g.val), by
    have hg := mem_spinGroup_points.mp g.2
    have h1 := mul_star_toQuaternion one_coeff hg.1.2 hg.2
    exact Unitary.mem_iff.mpr ⟨star_mul_toQuaternion one_coeff hg.1.2 hg.2, h1⟩⟩
  left_inv q := Subtype.ext (by
    change toQuaternion (firstColumn (1 : Fin 3 → R) (spinPointOf R q)) = q
    rw [firstColumn_of_eq (g := spinPointOf R q) (y := ofQuaternion (one_coeff (R := R)) (q : ℍ[S]))
      rfl, toQuaternion_ofQuaternion])
  right_inv g := Subtype.ext (Units.ext (by
    have hg := mem_spinGroup_points.mp g.2
    change leftMatrix (ofQuaternion one_coeff (toQuaternion (firstColumn (1 : Fin 3 → R) g.val)))
      = g.val.val
    rw [ofQuaternion_toQuaternion one_coeff hg.2, ← hg.1.1]))
  map_mul' q r := Subtype.ext (Units.ext (by
    change leftMatrix (ofQuaternion (one_coeff (R := R)) ((q : ℍ[S]) * (r : ℍ[S]))) =
      leftMatrix (ofQuaternion (one_coeff (R := R)) (q : ℍ[S])) *
        leftMatrix (ofQuaternion (one_coeff (R := R)) (r : ℍ[S]))
    rw [map_mul, leftMatrix_mul]))

/-- The covering `Spin(3) → SO(3)` composed with the isomorphism from the unit quaternions is the
catalogue's quaternion rotation matrix: the entries of the covering of `q` in row-major order are
the polynomials `quaternionRotationMatrix R` evaluated at the coordinates of `q`. -/
theorem spinCovering_unitQuaternionEquivSpin3 (q : _root_.unitary ℍ[S]) (i : Fin (3 * 3)) :
    vecOfMatrix (spinCovering (isUnit_one_coeff (R := R)) S (unitQuaternionEquivSpin3 q)).val.val i =
      aeval ![(q : ℍ[S]).re, (q : ℍ[S]).imI, (q : ℍ[S]).imJ, (q : ℍ[S]).imK]
        (quaternionRotationMatrix R i) := by
  rw [spinCovering_apply]
  change vecOfMatrix (twistedMatrix (firstColumn (1 : Fin 3 → R) (spinPointOf R q))) i = _
  rw [firstColumn_of_eq (g := spinPointOf R q) (y := ofQuaternion (one_coeff (R := R)) (q : ℍ[S]))
    rfl, twistedMatrix_ofQuaternion]
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [rotation, vecOfMatrix, Matrix.of_apply, Equiv.symm_apply_apply]
  fin_cases r <;> fin_cases c <;> simp [quaternionRotationMatrix, vecOfMatrix]

end MatrixAlgGroup

/-- A `2 × 2` matrix over a commutative ring is special orthogonal exactly when it is
`[[a, -b], [b, a]]` with `a² + b² = 1`, the real form of the unit complex number `a + bi`. -/
theorem specialOrthogonal_two_iff {S : Type*} [CommRing S] (A : Matrix (Fin 2) (Fin 2) S) :
    (Aᵀ * A = 1 ∧ A.det = 1) ↔
      (A = !![A 0 0, -A 1 0; A 1 0, A 0 0] ∧ A 0 0 ^ 2 + A 1 0 ^ 2 = 1) := by
  constructor
  · rintro ⟨h1, h2⟩
    have hadj : Aᵀ = A.adjugate := by
      have hu : A * A.adjugate = 1 := by rw [Matrix.mul_adjugate, h2, one_smul]
      calc Aᵀ = Aᵀ * (A * A.adjugate) := by rw [hu, Matrix.mul_one]
        _ = A.adjugate := by rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
    rw [Matrix.adjugate_fin_two] at hadj
    have e00 := congrFun (congrFun hadj 0) 0
    have e01 := congrFun (congrFun hadj 0) 1
    have e10 := congrFun (congrFun hadj 1) 0
    have e11 := congrFun (congrFun hadj 1) 1
    simp only [Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.empty_val', Matrix.cons_val_fin_one] at e00 e01 e10 e11
    have h11 : A 1 1 = A 0 0 := e00.symm
    have h01 : A 0 1 = -A 1 0 := e10
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [h01, h11]
    · have := h2
      rw [Matrix.det_fin_two, h11, h01] at this
      rw [← this]
      ring
  · rintro ⟨h1, h2⟩
    rw [h1]
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
          first | linear_combination h2 | linear_combination -h2 | ring
    · rw [Matrix.det_fin_two_of]
      linear_combination h2

namespace MatrixAlgGroup

open Spin3

variable (S : Type v) [CommRing S] [Algebra ℝ S]

/-- `U(1) = SO(2)`: the unitary group of degree one and the special orthogonal group of degree two
have the same points over every coefficient algebra, the matrices `[[a, -b], [b, a]]` with
`a² + b² = 1`, so the identity of the coordinates is an isomorphism both ways. -/
theorem mem_points_unitary_one_iff (g : GL (Fin (1 + 1)) S) :
    g ∈ (unitary.{v} 1).points S ↔
      g ∈ (specialFormIsometry.{0, v} (1 : Matrix (Fin (1 + 1)) (Fin (1 + 1)) ℝ)).points S := by
  rw [mem_points_unitary, points_specialFormIsometry, Subgroup.mem_inf, mem_points_formIsometry,
    mem_points_specialLinear, Matrix.map_one _ (map_zero _) (map_one _), Matrix.mul_one]
  have hJ : complexStructure 1 S = !![0, -1; 1, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [hJ]
  constructor
  · rintro ⟨h1, h2⟩
    have e1 := congrFun (congrFun h2 0) 0
    have e2 := congrFun (congrFun h2 0) 1
    simp [Matrix.mul_apply, Fin.sum_univ_two] at e1 e2
    refine ⟨h1, ?_⟩
    have h00 := congrFun (congrFun h1 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h00
    rw [Matrix.det_fin_two, ← h00, e1, ← e2]
    ring
  · rintro ⟨h1, h2⟩
    obtain ⟨hform, -⟩ := (specialOrthogonal_two_iff g.val).mp ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    rw [hform]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- The quaternion whose coordinates are the first column of a `4 × 4` matrix. -/
def firstColumnQuaternion (M : Matrix (Fin (1 * 4)) (Fin (1 * 4)) S) : ℍ[S] :=
  ⟨M 0 0, M 1 0, M 2 0, M 3 0⟩

omit [Algebra ℝ S] in
theorem quaternionRightBlock_one (P : Matrix (Fin 4) (Fin 4) S) : quaternionRightBlock 1 P = P := by
  ext a b
  fin_cases a <;> fin_cases b <;> rfl

omit [Algebra ℝ S] in
theorem firstColumnQuaternion_quaternionLeftMatrix (q : ℍ[S]) :
    firstColumnQuaternion S (quaternionLeftMatrix q) = q := by
  ext <;> simp [firstColumnQuaternion, quaternionLeftMatrix]

omit [Algebra ℝ S] in
private theorem quaternionLeftMatrix_mul (q r : ℍ[S]) :
    quaternionLeftMatrix (q * r) = quaternionLeftMatrix q * quaternionLeftMatrix r :=
  map_mul quaternionLeftHom q r

/-- The points of `Sp(1)` over every coefficient algebra are the left multiplications by the unit
quaternions, read off the first column. -/
theorem mem_points_compactSymplectic_one_iff (g : GL (Fin (1 * 4)) S) :
    g ∈ (compactSymplectic.{v} 1).points S ↔
      g.val = quaternionLeftMatrix (firstColumnQuaternion S g.val) ∧
        firstColumnQuaternion S g.val ∈ _root_.unitary ℍ[S] := by
  rw [mem_points_compactSymplectic, quaternionRightBlock_one, quaternionRightBlock_one]
  have hstar : ∀ q : ℍ[S], star q * q = 1 → q ∈ _root_.unitary ℍ[S] := fun q hq =>
    Unitary.mem_iff.mpr ⟨hq, by rw [Quaternion.self_mul_star, ← Quaternion.star_mul_self, hq]⟩
  constructor
  · rintro ⟨hO, hi, hj⟩
    have hg : g.val = quaternionLeftMatrix (firstColumnQuaternion S g.val) :=
      eq_quaternionLeftMatrix g.val hi hj
    refine ⟨hg, hstar _ (quaternionLeftMatrix_injective ?_)⟩
    rw [quaternionLeftMatrix_mul, quaternionLeftMatrix_star, ← hg, hO]
    exact (map_one quaternionLeftHom).symm
  · rintro ⟨hg, hq⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [hg, ← quaternionLeftMatrix_star, ← quaternionLeftMatrix_mul,
        Unitary.star_mul_self_of_mem hq]
      exact map_one quaternionLeftHom
    · rw [hg]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [quaternionLeftMatrix, quaternionRightI, Matrix.mul_apply, Fin.sum_univ_four]
    · rw [hg]
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [quaternionLeftMatrix, quaternionRightJ, Matrix.mul_apply, Fin.sum_univ_four]

/-- The isomorphism between the points of `Sp(1)` and the unit quaternions over every coefficient
algebra: a point goes to the quaternion of its first column, and `q` to its left multiplication
matrix. -/
noncomputable def compactSymplecticOneEquiv :
    (compactSymplectic.{v} 1).points S ≃* _root_.unitary ℍ[S] where
  toFun g := ⟨firstColumnQuaternion S g.val.val,
    ((mem_points_compactSymplectic_one_iff S _).mp g.2).2⟩
  invFun q := ⟨⟨quaternionLeftMatrix (q : ℍ[S]), quaternionLeftMatrix (star (q : ℍ[S])),
      by rw [← quaternionLeftMatrix_mul, Unitary.mul_star_self_of_mem q.2]
         exact map_one quaternionLeftHom,
      by rw [← quaternionLeftMatrix_mul, Unitary.star_mul_self_of_mem q.2]
         exact map_one quaternionLeftHom⟩,
    (mem_points_compactSymplectic_one_iff S _).mpr (by
      change quaternionLeftMatrix (q : ℍ[S]) =
        quaternionLeftMatrix (firstColumnQuaternion S (quaternionLeftMatrix (q : ℍ[S]))) ∧
          firstColumnQuaternion S (quaternionLeftMatrix (q : ℍ[S])) ∈ _root_.unitary ℍ[S]
      rw [firstColumnQuaternion_quaternionLeftMatrix]
      exact ⟨rfl, q.2⟩)⟩
  left_inv g := Subtype.ext (Units.ext ((mem_points_compactSymplectic_one_iff S _).mp g.2).1.symm)
  right_inv q := Subtype.ext (firstColumnQuaternion_quaternionLeftMatrix S (q : ℍ[S]))
  map_mul' g h := Subtype.ext (by
    have hg := ((mem_points_compactSymplectic_one_iff S _).mp g.2).1
    have hh := ((mem_points_compactSymplectic_one_iff S _).mp h.2).1
    change firstColumnQuaternion S (g.val.val * h.val.val) =
      firstColumnQuaternion S g.val.val * firstColumnQuaternion S h.val.val
    rw [hg, hh, ← quaternionLeftMatrix_mul, firstColumnQuaternion_quaternionLeftMatrix,
      firstColumnQuaternion_quaternionLeftMatrix, firstColumnQuaternion_quaternionLeftMatrix])

/-- `2` is invertible in `ℝ`, used for the Spin group over `ℝ`. -/
@[instance_reducible]
noncomputable def invertibleTwoReal : Invertible (2 : ℝ) := invertibleOfNonzero two_ne_zero

attribute [local instance] invertibleTwoReal

/-- `Sp(1) ≅ Spin(3)` over every `ℝ`-algebra: a point `L_q` of `Sp(1)` goes to the left
multiplication `L_{ψ(q)}` in the Clifford algebra of `v₁² + v₂² + v₃²`, whose entries are linear in
the first column `q` of the point; the inverse sends `L_x` to the left multiplication by the
quaternion with coordinates `x_∅, -x_{23}, x_{13}, -x_{12}`. -/
noncomputable def compactSymplecticOneEquivSpin3 :
    (compactSymplectic.{v} 1).points S ≃*
      (spinGroup (1 : Fin 3 → ℝ) fun _ => isUnit_one).points S :=
  (compactSymplecticOneEquiv S).trans (unitQuaternionEquivSpin3 (R := ℝ))

theorem compactSymplecticOneEquivSpin3_apply (g : (compactSymplectic.{v} 1).points S) :
    (compactSymplecticOneEquivSpin3 S g).val.val =
      leftMatrix (ofQuaternion (fun _ => map_one (algebraMap ℝ S))
        (firstColumnQuaternion S g.val.val)) := rfl

theorem compactSymplecticOneEquivSpin3_symm_apply
    (h : (spinGroup (1 : Fin 3 → ℝ) fun _ => isUnit_one).points S) :
    ((compactSymplecticOneEquivSpin3 S).symm h).val.val =
      quaternionLeftMatrix (toQuaternion (firstColumn (1 : Fin 3 → ℝ) h.val)) := rfl

/-- The covering `Sp(1) ≅ Spin(3) → SO(3)` is the catalogue's quaternion rotation matrix of the
first column of the point. -/
theorem spinCovering_compactSymplecticOneEquivSpin3 (g : (compactSymplectic.{v} 1).points S)
    (i : Fin (3 * 3)) :
    vecOfMatrix (spinCovering (fun _ => isUnit_one) S (compactSymplecticOneEquivSpin3 S g)).val.val
      i = aeval ![g.val.val 0 0, g.val.val 1 0, g.val.val 2 0, g.val.val 3 0]
        (quaternionRotationMatrix ℝ i) :=
  spinCovering_unitQuaternionEquivSpin3 (R := ℝ) (compactSymplecticOneEquiv S g) i

/-- The real form `[[A, -B], [B, A]]` of the complex matrix `[[a + bi, -(c + di)], [c - di, a - bi]]`
of the quaternion `a + bi + cj + dk`. -/
def quaternionSU2Matrix (q : ℍ[S]) : Matrix (Fin (2 + 2)) (Fin (2 + 2)) S :=
  !![q.re, -q.imJ, -q.imI, q.imK; q.imJ, q.re, q.imK, q.imI; q.imI, -q.imK, q.re, -q.imJ;
    -q.imK, -q.imI, q.imJ, q.re]

/-- The quaternion `(g₀₀, g₂₀, -g₀₁, -g₂₁)` read off a real `4 × 4` matrix. -/
def su2Quaternion (M : Matrix (Fin (2 + 2)) (Fin (2 + 2)) S) : ℍ[S] :=
  ⟨M 0 0, M 2 0, -M 0 1, -M 2 1⟩

omit [Algebra ℝ S] in
theorem su2Quaternion_su2Matrix (q : ℍ[S]) : su2Quaternion S (quaternionSU2Matrix S q) = q := by
  ext <;> simp [su2Quaternion, quaternionSU2Matrix]

omit [Algebra ℝ S] in
theorem quaternionSU2Matrix_mul (q r : ℍ[S]) : quaternionSU2Matrix S (q * r) = quaternionSU2Matrix S q * quaternionSU2Matrix S r := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [quaternionSU2Matrix, Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

omit [Algebra ℝ S] in
theorem quaternionSU2Matrix_star (q : ℍ[S]) : quaternionSU2Matrix S (star q) = (quaternionSU2Matrix S q)ᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionSU2Matrix]

omit [Algebra ℝ S] in
theorem quaternionSU2Matrix_one : quaternionSU2Matrix S 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quaternionSU2Matrix]

omit [Algebra ℝ S] in
private theorem complexStructure_two :
    complexStructure 2 S = !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] := by
  have h0 : finSumFinEquiv.symm (0 : Fin (2 + 2)) = Sum.inl 0 := by decide
  have h1 : finSumFinEquiv.symm (1 : Fin (2 + 2)) = Sum.inl 1 := by decide
  have h2 : finSumFinEquiv.symm (2 : Fin (2 + 2)) = Sum.inr 0 := by decide
  have h3 : finSumFinEquiv.symm (3 : Fin (2 + 2)) = Sum.inr 1 := by decide
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [complexStructure, Matrix.reindex_apply, h0, h1, h2, h3]

/-- The points of `SU(2)` over every coefficient algebra are the real forms `quaternionSU2Matrix q` of the
unit quaternions `q`, read off as `q = (g₀₀, g₂₀, -g₀₁, -g₂₁)`. -/
theorem mem_points_specialUnitary_two_iff (g : GL (Fin (2 + 2)) S) :
    g ∈ (specialUnitary.{v} 2).points S ↔
      g.val = quaternionSU2Matrix S (su2Quaternion S g.val) ∧ su2Quaternion S g.val ∈ _root_.unitary ℍ[S] := by
  rw [mem_points_specialUnitary, mem_points_unitary, complexStructure_two]
  have hstar : ∀ q : ℍ[S], star q * q = 1 → q ∈ _root_.unitary ℍ[S] := fun q hq =>
    Unitary.mem_iff.mpr ⟨hq, by rw [Quaternion.self_mul_star, ← Quaternion.star_mul_self, hq]⟩
  have hdet : ∀ q : ℍ[S], (complexPart (quaternionSU2Matrix S q)).det =
      ⟨(star q * q).re, (star q * q).imI⟩ := by
    intro q
    rw [Matrix.det_fin_two]
    ext <;> simp [complexPart, quaternionSU2Matrix] <;> ring
  constructor
  · rintro ⟨⟨hO, hJ⟩, hd⟩
    set M := g.val
    have j : ∀ a b, (M * !![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] :
        Matrix (Fin (2 + 2)) (Fin (2 + 2)) S) a b =
        (!![0, 0, -1, 0; 0, 0, 0, -1; 1, 0, 0, 0; 0, 1, 0, 0] * M :
          Matrix (Fin (2 + 2)) (Fin (2 + 2)) S) a b := fun a b => by rw [hJ]
    have j00 := j 0 0
    have j01 := j 0 1
    have j10 := j 1 0
    have j11 := j 1 1
    have j02 := j 0 2
    have j03 := j 0 3
    have j12 := j 1 2
    have j13 := j 1 3
    simp [Matrix.mul_apply, Fin.sum_univ_succ] at j00 j01 j10 j11 j02 j03 j12 j13
    have r02 : M 0 2 = -M 2 0 := by linear_combination j00
    have r03 : M 0 3 = -M 2 1 := by linear_combination j01
    have r12 : M 1 2 = -M 3 0 := by linear_combination j10
    have r13 : M 1 3 = -M 3 1 := by linear_combination j11
    have r22 : M 2 2 = M 0 0 := by first | linear_combination j02 | linear_combination -j02
    have r23 : M 2 3 = M 0 1 := by first | linear_combination j03 | linear_combination -j03
    have r32 : M 3 2 = M 1 0 := by first | linear_combination j12 | linear_combination -j12
    have r33 : M 3 3 = M 1 1 := by first | linear_combination j13 | linear_combination -j13
    have hre := congrArg QuadraticAlgebra.re hd
    have him := congrArg QuadraticAlgebra.im hd
    rw [Matrix.det_fin_two] at hre him
    simp [complexPart, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one] at hre him
    set N : Matrix (Fin (2 + 2)) (Fin (2 + 2)) S :=
      !![M 1 1, -M 0 1, -M 3 1, M 2 1; -M 1 0, M 0 0, M 3 0, -M 2 0;
        M 3 1, -M 2 1, M 1 1, -M 0 1; -M 3 0, M 2 0, -M 1 0, M 0 0] with hN
    have hNM : N * M = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [hN, Matrix.mul_apply, Fin.sum_univ_succ, r02, r03, r12, r13, r22, r23, r32, r33] <;>
          first | ring1 | linear_combination hre | linear_combination -hre |
            linear_combination him | linear_combination -him
    have hMMt : M * Mᵀ = 1 := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hO
    have hNt : N = Mᵀ := by
      calc N = N * (M * Mᵀ) := by rw [hMMt, Matrix.mul_one]
        _ = Mᵀ := by rw [← Matrix.mul_assoc, hNM, Matrix.one_mul]
    have t10 := congrFun (congrFun hNt 1) 0
    have t11 := congrFun (congrFun hNt 1) 1
    have t30 := congrFun (congrFun hNt 3) 0
    have t31 := congrFun (congrFun hNt 3) 1
    simp [hN] at t10 t11 t30 t31
    have r10 : M 1 0 = -M 0 1 := by first | linear_combination t10 | linear_combination -t10
    have r11 : M 1 1 = M 0 0 := by first | linear_combination t11 | linear_combination -t11
    have r30 : M 3 0 = M 2 1 := by
      first | linear_combination t30 + r03 | linear_combination -t30 + r03 |
        linear_combination t30 - r03 | linear_combination -t30 - r03
    have r31 : M 3 1 = -M 2 0 := by
      linear_combination t31 + r13
    refine ⟨?_, hstar _ ?_⟩
    · ext a b
      fin_cases a <;> fin_cases b <;>
        simp [quaternionSU2Matrix, su2Quaternion, r02, r03, r12, r13, r22, r23, r32, r33, r10, r11, r30, r31]
    · simp only [r11, r31, r10, r30] at hre
      ext <;> simp [su2Quaternion] <;> first | ring1 | linear_combination hre
  · rintro ⟨hg, hq⟩
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [hg, ← quaternionSU2Matrix_star, ← quaternionSU2Matrix_mul, Unitary.star_mul_self_of_mem hq, quaternionSU2Matrix_one]
    · rw [hg]
      ext a b
      fin_cases a <;> fin_cases b <;> simp [quaternionSU2Matrix, Matrix.mul_apply, Fin.sum_univ_succ]
    · rw [hg, hdet, Unitary.star_mul_self_of_mem hq]
      rfl

/-- The isomorphism between the points of `SU(2)` and the unit quaternions over every coefficient
algebra: `g ↦ (g₀₀, g₂₀, -g₀₁, -g₂₁)`, with inverse `q ↦ quaternionSU2Matrix q`. -/
noncomputable def specialUnitaryTwoEquiv :
    (specialUnitary.{v} 2).points S ≃* _root_.unitary ℍ[S] where
  toFun g := ⟨su2Quaternion S g.val.val, ((mem_points_specialUnitary_two_iff S _).mp g.2).2⟩
  invFun q := ⟨⟨quaternionSU2Matrix S (q : ℍ[S]), quaternionSU2Matrix S (star (q : ℍ[S])),
      by rw [← quaternionSU2Matrix_mul, Unitary.mul_star_self_of_mem q.2, quaternionSU2Matrix_one],
      by rw [← quaternionSU2Matrix_mul, Unitary.star_mul_self_of_mem q.2, quaternionSU2Matrix_one]⟩,
    (mem_points_specialUnitary_two_iff S _).mpr (by
      change quaternionSU2Matrix S (q : ℍ[S]) = quaternionSU2Matrix S (su2Quaternion S (quaternionSU2Matrix S (q : ℍ[S]))) ∧
        su2Quaternion S (quaternionSU2Matrix S (q : ℍ[S])) ∈ _root_.unitary ℍ[S]
      rw [su2Quaternion_su2Matrix]
      exact ⟨rfl, q.2⟩)⟩
  left_inv g := Subtype.ext (Units.ext ((mem_points_specialUnitary_two_iff S _).mp g.2).1.symm)
  right_inv q := Subtype.ext (su2Quaternion_su2Matrix S (q : ℍ[S]))
  map_mul' g h := Subtype.ext (by
    have hg := ((mem_points_specialUnitary_two_iff S _).mp g.2).1
    have hh := ((mem_points_specialUnitary_two_iff S _).mp h.2).1
    change su2Quaternion S (g.val.val * h.val.val) =
      su2Quaternion S g.val.val * su2Quaternion S h.val.val
    rw [hg, hh, ← quaternionSU2Matrix_mul, su2Quaternion_su2Matrix, su2Quaternion_su2Matrix,
      su2Quaternion_su2Matrix])

/-- `SU(2) ≅ Sp(1)` over every `ℝ`-algebra: `g ↦ L_q` with `q = (g₀₀, g₂₀, -g₀₁, -g₂₁)`, and
inversely `L_q ↦ quaternionSU2Matrix q` with `q` the first column; both are linear in the entries. -/
noncomputable def specialUnitaryTwoEquivCompactSymplecticOne :
    (specialUnitary.{v} 2).points S ≃* (compactSymplectic.{v} 1).points S :=
  (specialUnitaryTwoEquiv S).trans (compactSymplecticOneEquiv S).symm

theorem specialUnitaryTwoEquivCompactSymplecticOne_apply (g : (specialUnitary.{v} 2).points S) :
    (specialUnitaryTwoEquivCompactSymplecticOne S g).val.val =
      quaternionLeftMatrix (su2Quaternion S g.val.val) := rfl

theorem specialUnitaryTwoEquivCompactSymplecticOne_symm_apply
    (h : (compactSymplectic.{v} 1).points S) :
    ((specialUnitaryTwoEquivCompactSymplecticOne S).symm h).val.val =
      quaternionSU2Matrix S (firstColumnQuaternion S h.val.val) := rfl

/-- `SU(2) ≅ Spin(3)` over every `ℝ`-algebra, through the unit quaternions. -/
noncomputable def specialUnitaryTwoEquivSpin3 :
    (specialUnitary.{v} 2).points S ≃* (spinGroup (1 : Fin 3 → ℝ) fun _ => isUnit_one).points S :=
  (specialUnitaryTwoEquiv S).trans (unitQuaternionEquivSpin3 (R := ℝ))

/-- The covering `SU(2) ≅ Spin(3) → SO(3)` is the catalogue's quaternion rotation matrix of the
quaternion `(g₀₀, g₂₀, -g₀₁, -g₂₁)` of the point. -/
theorem spinCovering_specialUnitaryTwoEquivSpin3 (g : (specialUnitary.{v} 2).points S)
    (i : Fin (3 * 3)) :
    vecOfMatrix (spinCovering (fun _ => isUnit_one) S (specialUnitaryTwoEquivSpin3 S g)).val.val
      i = aeval ![g.val.val 0 0, g.val.val 2 0, -g.val.val 0 1, -g.val.val 2 1]
        (quaternionRotationMatrix ℝ i) :=
  spinCovering_unitQuaternionEquivSpin3 (R := ℝ) (specialUnitaryTwoEquiv S g) i

/-! ### The isomorphisms in coordinates -/

/-- The coordinate map `SU(2) → Sp(1)` on the entries: the entries of `L_q` for
`q = (g₀₀, g₂₀, -g₀₁, -g₂₁)`, linear polynomials in the entries of `g`. -/
noncomputable def specialUnitaryTwoToCompactSymplecticPoly :
    Fin (1 * 4 * (1 * 4)) → MvPolynomial (Fin ((2 + 2) * (2 + 2) + 1)) ℝ :=
  vecOfMatrix (quaternionLeftMatrix (su2Quaternion _ (matrixVariables ℝ Fin.castSucc)))

/-- The coordinate map `Sp(1) → SU(2)` on the entries: the entries of `quaternionSU2Matrix q` for the
first column `q`, linear polynomials in the entries. -/
noncomputable def compactSymplecticToSpecialUnitaryTwoPoly :
    Fin ((2 + 2) * (2 + 2)) → MvPolynomial (Fin (1 * 4 * (1 * 4) + 1)) ℝ :=
  vecOfMatrix (quaternionSU2Matrix _ (firstColumnQuaternion _ (matrixVariables ℝ Fin.castSucc)))

/-- The coordinate map `Spin(3) → Sp(1)` on the entries: the entries of `L_q` for
`q = (x_∅, -x_{23}, x_{13}, -x_{12})` read off the first column, linear in the entries. -/
noncomputable def spin3ToCompactSymplecticPoly :
    Fin (1 * 4 * (1 * 4)) → MvPolynomial (Fin (2 ^ 3 * 2 ^ 3 + 1)) ℝ :=
  let M := matrixVariables ℝ (n := 2 ^ 3) Fin.castSucc
  vecOfMatrix (quaternionLeftMatrix
    (⟨M 0 0, -M 6 0, M 5 0, -M 3 0⟩ : ℍ[MvPolynomial (Fin (2 ^ 3 * 2 ^ 3 + 1)) ℝ]))

theorem aeval_specialUnitaryTwoToCompactSymplecticPoly (g : (specialUnitary.{v} 2).points S)
    (i : Fin (1 * 4 * (1 * 4))) :
    aeval (coordinates g.val) (specialUnitaryTwoToCompactSymplecticPoly i) =
      vecOfMatrix (specialUnitaryTwoEquivCompactSymplecticOne S g).val.val i := by
  rw [specialUnitaryTwoEquivCompactSymplecticOne_apply]
  conv_rhs => rw [← aeval_matrixVariables_coordinates (R := ℝ) g.val]
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [specialUnitaryTwoToCompactSymplecticPoly, vecOfMatrix, Equiv.symm_apply_apply]
  fin_cases a <;> fin_cases b <;> simp [quaternionLeftMatrix, su2Quaternion]

theorem aeval_compactSymplecticToSpecialUnitaryTwoPoly (h : (compactSymplectic.{v} 1).points S)
    (i : Fin ((2 + 2) * (2 + 2))) :
    aeval (coordinates h.val) (compactSymplecticToSpecialUnitaryTwoPoly i) =
      vecOfMatrix ((specialUnitaryTwoEquivCompactSymplecticOne S).symm h).val.val i := by
  rw [specialUnitaryTwoEquivCompactSymplecticOne_symm_apply]
  conv_rhs => rw [← aeval_matrixVariables_coordinates (R := ℝ) h.val]
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [compactSymplecticToSpecialUnitaryTwoPoly, vecOfMatrix, Equiv.symm_apply_apply]
  fin_cases a <;> fin_cases b <;> simp [quaternionSU2Matrix, firstColumnQuaternion]

theorem aeval_spin3ToCompactSymplecticPoly
    (h : (spinGroup (1 : Fin 3 → ℝ) fun _ => isUnit_one).points S) (i : Fin (1 * 4 * (1 * 4))) :
    aeval (coordinates h.val) (spin3ToCompactSymplecticPoly i) =
      vecOfMatrix ((compactSymplecticOneEquivSpin3 S).symm h).val.val i := by
  rw [compactSymplecticOneEquivSpin3_symm_apply]
  simp only [toQuaternion, firstColumn]
  conv_rhs => rw [← aeval_matrixVariables_coordinates (R := ℝ) h.val]
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  simp only [spin3ToCompactSymplecticPoly, vecOfMatrix, Equiv.symm_apply_apply]
  fin_cases a <;> fin_cases b <;> simp [quaternionLeftMatrix]

end MatrixAlgGroup

namespace Clifford

/-- A ring homomorphism mapping the coefficients `ε` to `ε'` maps the left multiplication matrix of
`x` entrywise to that of the image of `x`. -/
theorem leftMatrix_mapCl {A B : Type*} [CommRing A] [CommRing B] {m : ℕ} {ε : Fin m → A}
    {ε' : Fin m → B} (f : A →+* B) (hε : ∀ i, f (ε i) = ε' i) (x : StructAlg A (Blade.tensor ε)) :
    leftMatrix (mapCl f x : StructAlg B (Blade.tensor ε')) = (leftMatrix x).map f := by
  refine Matrix.ext fun i j => ?_
  change (mapCl f x * StructAlg.basis j : StructAlg B (Blade.tensor ε')) i =
    f ((x * StructAlg.basis j : StructAlg A (Blade.tensor ε)) i)
  rw [← mapCl_basis (ε := ε) f j, ← mapCl_mul f hε, mapCl_apply]

end Clifford

namespace MatrixAlgGroup

open Spin3

variable (S : Type v) [CommRing S] [Algebra ℝ S]

/-- The coordinate map `Sp(1) → Spin(3)` on the entries: the entries of `L_{ψ(q)}` for the first
column `q` of the point, where `ψ(a + bi + cj + dk) = a - b e₂e₃ + c e₁e₃ - d e₁e₂`, linear
polynomials in the entries. -/
noncomputable def compactSymplecticToSpin3Poly :
    Fin (2 ^ 3 * 2 ^ 3) → MvPolynomial (Fin (1 * 4 * (1 * 4) + 1)) ℝ :=
  vecOfMatrix (leftMatrix (ofQuaternion
    (ε := fun _ : Fin 3 => (1 : MvPolynomial (Fin (1 * 4 * (1 * 4) + 1)) ℝ)) (fun _ => rfl)
    (firstColumnQuaternion _ (matrixVariables ℝ Fin.castSucc))))

theorem aeval_compactSymplecticToSpin3Poly (g : (compactSymplectic.{v} 1).points S)
    (i : Fin (2 ^ 3 * 2 ^ 3)) :
    aeval (coordinates g.val) (compactSymplecticToSpin3Poly i) =
      vecOfMatrix (compactSymplecticOneEquivSpin3 S g).val.val i := by
  let φ : MvPolynomial (Fin (1 * 4 * (1 * 4) + 1)) ℝ →+* S :=
    (aeval (coordinates g.val) : MvPolynomial (Fin (1 * 4 * (1 * 4) + 1)) ℝ →ₐ[ℝ] S).toRingHom
  have hφ : ∀ k : Fin 3, φ 1 = (algebraMap ℝ S ∘ (1 : Fin 3 → ℝ)) k := fun _ => by
    rw [map_one, Function.comp_apply, Pi.one_apply, map_one]
  have hM : ∀ a b, φ (matrixVariables ℝ Fin.castSucc a b) = g.val.val a b := fun a b =>
    congrFun (congrFun (aeval_matrixVariables_coordinates (R := ℝ) g.val) a) b
  have hq : (mapCl φ (ofQuaternion
      (ε := fun _ : Fin 3 => (1 : MvPolynomial (Fin (1 * 4 * (1 * 4) + 1)) ℝ)) (fun _ => rfl)
      (firstColumnQuaternion _ (matrixVariables ℝ Fin.castSucc))) :
        StructAlg S (Blade.tensor (algebraMap ℝ S ∘ (1 : Fin 3 → ℝ)))) =
      ofQuaternion (fun _ => map_one (algebraMap ℝ S)) (firstColumnQuaternion S g.val.val) := by
    refine StructAlg.ext fun k => ?_
    rw [mapCl_apply, ofQuaternion_apply, ofQuaternion_apply]
    fin_cases k <;> simp [firstColumnQuaternion, hM]
  rw [compactSymplecticOneEquivSpin3_apply, ← hq, leftMatrix_mapCl φ hφ]
  rfl

end MatrixAlgGroup

end OpenTanuki.AlgebraicGroups
