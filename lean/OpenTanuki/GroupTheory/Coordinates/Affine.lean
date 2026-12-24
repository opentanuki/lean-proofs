import OpenTanuki.GroupTheory.Coordinates.Linear
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.UnitaryGroup

/-! Coordinate maps for affine automorphisms and special Euclidean motions.
Each input consists of the row-major linear matrix followed by the translation vector.
Multiplication is polynomial on the whole affine group. Inversion and conjugation are rational
on the affine group and polynomial on the special Euclidean subgroup. -/

namespace OpenTanuki.GroupTheory.Coordinates

open Matrix MvPolynomial
open StraightLine.Division
open scoped Affine

private abbrev AffinePair (n : ℕ) (R : Type*) := Matrix (Fin n) (Fin n) R × (Fin n → R)

private def affinePairCoords {n : ℕ} {R : Type*} (a : AffinePair n R) : Fin (n * n + n) → R :=
  Fin.append (vecOfMatrix a.1) a.2

private def affinePairMul {n : ℕ} {R : Type*} [Semiring R] (a b : AffinePair n R) : AffinePair n R :=
  (a.1 * b.1, a.1 *ᵥ b.2 + a.2)

private def affinePairOrthoInv {n : ℕ} {R : Type*} [Ring R] (a : AffinePair n R) : AffinePair n R :=
  (a.1ᵀ, -(a.1ᵀ *ᵥ a.2))

private def affinePairMap {n : ℕ} {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (a : AffinePair n R) : AffinePair n S :=
  (f.mapMatrix a.1, f ∘ a.2)

private theorem affinePairCoords_map {n : ℕ} {R S : Type*} [NonAssocSemiring R] [NonAssocSemiring S]
    (f : R →+* S) (a : AffinePair n R) (i : Fin (n * n + n)) :
    f (affinePairCoords a i) = affinePairCoords (affinePairMap f a) i := by
  induction i using Fin.addCases with
  | left j => simp only [affinePairCoords, Fin.append_left]; rfl
  | right j => simp only [affinePairCoords, Fin.append_right]; rfl

private theorem affinePairMul_map {n : ℕ} {R S : Type*} [Semiring R] [Semiring S] (f : R →+* S)
    (a b : AffinePair n R) :
    affinePairMap f (affinePairMul a b) = affinePairMul (affinePairMap f a) (affinePairMap f b) := by
  apply Prod.ext
  · exact map_mul f.mapMatrix a.1 b.1
  · funext i
    change f ((a.1 *ᵥ b.2) i + a.2 i) = (a.1.map f *ᵥ (f ∘ b.2)) i + f (a.2 i)
    rw [map_add, f.map_mulVec]

private theorem affinePairOrthoInv_map {n : ℕ} {R S : Type*} [Ring R] [Ring S] (f : R →+* S)
    (a : AffinePair n R) :
    affinePairMap f (affinePairOrthoInv a) = affinePairOrthoInv (affinePairMap f a) := by
  apply Prod.ext
  · rfl
  · funext i
    change f (-((a.1ᵀ *ᵥ a.2) i)) = -(((a.1ᵀ).map f *ᵥ (f ∘ a.2)) i)
    rw [map_neg, f.map_mulVec]

private noncomputable def affineVariables (R : Type*) [CommRing R] {n N : ℕ}
    (label : Fin (n * n + n) → Fin N) : AffinePair n (MvPolynomial (Fin N) R) :=
  (matrixVariables R (label ∘ Fin.castAdd n), fun i => X (label (Fin.natAdd (n * n) i)))

private theorem eval_affineVariables {R : Type*} [CommRing R] {n N : ℕ} (a : AffinePair n R)
    (label : Fin (n * n + n) → Fin N) (x : Fin N → R)
    (h : ∀ i, x (label i) = affinePairCoords a i) :
    affinePairMap (eval x) (affineVariables R label) = a := by
  apply Prod.ext
  · change (eval x).mapMatrix (matrixVariables R (label ∘ Fin.castAdd n)) = a.1
    rw [eval_matrixVariables]
    ext i j
    simpa only [Matrix.of_apply, Function.comp_apply, affinePairCoords, Fin.append_left,
      vecOfMatrix, Equiv.symm_apply_apply] using h (Fin.castAdd n (finProdFinEquiv (i, j)))
  · funext i
    change eval x (X (label (Fin.natAdd (n * n) i))) = a.2 i
    simpa only [eval_X, affinePairCoords, Fin.append_right] using h (Fin.natAdd (n * n) i)

private theorem eval_affineVariables_left {R : Type*} [CommRing R] {n : ℕ}
    (a b : AffinePair n R) :
    affinePairMap (eval (Fin.append (affinePairCoords a) (affinePairCoords b)))
      (affineVariables R (Fin.castAdd (n * n + n))) = a :=
  eval_affineVariables a _ _ (Fin.append_left (affinePairCoords a) (affinePairCoords b))

private theorem eval_affineVariables_right {R : Type*} [CommRing R] {n : ℕ}
    (a b : AffinePair n R) :
    affinePairMap (eval (Fin.append (affinePairCoords a) (affinePairCoords b)))
      (affineVariables R (Fin.natAdd (n * n + n))) = b :=
  eval_affineVariables b _ _ (Fin.append_right (affinePairCoords a) (affinePairCoords b))

/-- The row-major composition polynomials for the affine group. -/
noncomputable def aglMulPoly (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n + n) → MvPolynomial (Fin ((n * n + n) + (n * n + n))) R :=
  affinePairCoords (affinePairMul (affineVariables R (Fin.castAdd (n * n + n)))
    (affineVariables R (Fin.natAdd (n * n + n))))

/-- The coordinate inverse polynomials for an affine motion with an orthogonal linear part. -/
noncomputable def seInvPoly (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n + n) → MvPolynomial (Fin (n * n + n)) R :=
  affinePairCoords (affinePairOrthoInv (affineVariables R id))

/-- The conjugation polynomials for affine motions with orthogonal linear parts. -/
noncomputable def seConjPoly (n : ℕ) (R : Type*) [CommRing R] :
    Fin (n * n + n) → MvPolynomial (Fin ((n * n + n) + (n * n + n))) R :=
  let a := affineVariables R (Fin.castAdd (n * n + n))
  let b := affineVariables R (Fin.natAdd (n * n + n))
  affinePairCoords (affinePairMul (affinePairMul a b) (affinePairOrthoInv a))

variable {R : Type*} [CommRing R] {n : ℕ}

/-- The matrix of the linear part of an affine automorphism in the coordinate basis. -/
noncomputable def affineLinearMatrix (a : (Fin n → R) ≃ᵃ[R] (Fin n → R)) :
    Matrix (Fin n) (Fin n) R :=
  LinearMap.toMatrix' a.linear.toLinearMap

private noncomputable def affineData (a : (Fin n → R) ≃ᵃ[R] (Fin n → R)) : AffinePair n R :=
  (affineLinearMatrix a, a 0)

/-- The row-major matrix of the linear part followed by the translation coordinates. -/
noncomputable def affineCoords (a : (Fin n → R) ≃ᵃ[R] (Fin n → R)) : Fin (n * n + n) → R :=
  affinePairCoords (affineData a)

private theorem affineData_one : affineData (1 : (Fin n → R) ≃ᵃ[R] (Fin n → R)) = (1, 0) := by
  apply Prod.ext
  · exact LinearMap.toMatrix'_id
  · rfl

private theorem affineData_mul (a b : (Fin n → R) ≃ᵃ[R] (Fin n → R)) :
    affineData (a * b) = affinePairMul (affineData a) (affineData b) := by
  apply Prod.ext
  · exact LinearMap.toMatrix'_comp a.linear.toLinearMap b.linear.toLinearMap
  · change a (b 0) = (LinearMap.toMatrix' a.linear.toLinearMap) *ᵥ b 0 + a 0
    rw [LinearMap.toMatrix'_mulVec]
    simpa only [vadd_eq_add, add_zero, LinearEquiv.coe_coe] using a.map_vadd 0 (b 0)

private theorem affineInverseTranslation (a : (Fin n → R) ≃ᵃ[R] (Fin n → R)) :
    a⁻¹ 0 = -(affineLinearMatrix a⁻¹ *ᵥ a 0) := by
  have ht := congrArg Prod.snd (affineData_mul a⁻¹ a)
  rw [inv_mul_cancel, affineData_one] at ht
  change 0 = affineLinearMatrix a⁻¹ *ᵥ a 0 + a⁻¹ 0 at ht
  exact (eq_neg_iff_add_eq_zero).mpr ((add_comm _ _).trans ht.symm)

private theorem affineData_inv (a : (Fin n → R) ≃ᵃ[R] (Fin n → R))
    (h : (affineLinearMatrix a)ᵀ * affineLinearMatrix a = 1) :
    affineData a⁻¹ = affinePairOrthoInv (affineData a) := by
  have hprod := congrArg Prod.fst (affineData_mul a a⁻¹)
  rw [mul_inv_cancel, affineData_one] at hprod
  change 1 = affineLinearMatrix a * affineLinearMatrix a⁻¹ at hprod
  have hmat : affineLinearMatrix a⁻¹ = (affineLinearMatrix a)ᵀ := calc
    affineLinearMatrix a⁻¹ = ((affineLinearMatrix a)ᵀ * affineLinearMatrix a) * affineLinearMatrix a⁻¹ := by
      rw [h, one_mul]
    _ = (affineLinearMatrix a)ᵀ := by rw [Matrix.mul_assoc, ← hprod, Matrix.mul_one]
  apply Prod.ext hmat
  change a⁻¹ 0 = -((affineLinearMatrix a)ᵀ *ᵥ a 0)
  rw [affineInverseTranslation, hmat]

private noncomputable def affineLinearGL (a : (Fin n → R) ≃ᵃ[R] (Fin n → R)) : GL (Fin n) R where
  val := affineLinearMatrix a
  inv := affineLinearMatrix a⁻¹
  val_inv := by
    have h := congrArg Prod.fst (affineData_mul a a⁻¹)
    rw [mul_inv_cancel, affineData_one] at h
    exact h.symm
  inv_val := by
    have h := congrArg Prod.fst (affineData_mul a⁻¹ a)
    rw [inv_mul_cancel, affineData_one] at h
    exact h.symm

private noncomputable def affinePairInvNumerator {S : Type*} [CommRing S] (a : AffinePair n S) :
    AffinePair n S :=
  (a.1.adjugate, -(a.1.adjugate *ᵥ a.2))

private theorem affinePairInvNumerator_map {S : Type*} [CommRing S] (f : R →+* S)
    (a : AffinePair n R) :
    affinePairMap f (affinePairInvNumerator a) = affinePairInvNumerator (affinePairMap f a) := by
  apply Prod.ext
  · exact f.map_adjugate a.1
  · funext i
    change f (-((a.1.adjugate *ᵥ a.2) i)) =
      -(((f.mapMatrix a.1).adjugate *ᵥ (f ∘ a.2)) i)
    rw [map_neg, f.map_mulVec, ← f.map_adjugate]
    rfl

private noncomputable def affinePairConjNumerator {S : Type*} [CommRing S] (a b : AffinePair n S) :
    AffinePair n S :=
  let c := affinePairMul a b
  affinePairMul (c.1, a.1.det • c.2) (affinePairInvNumerator a)

private theorem affinePairConjNumerator_map {S : Type*} [CommRing S] (f : R →+* S)
    (a b : AffinePair n R) :
    affinePairMap f (affinePairConjNumerator a b) =
      affinePairConjNumerator (affinePairMap f a) (affinePairMap f b) := by
  let c := affinePairMul a b
  have hscale : affinePairMap f (c.1, a.1.det • c.2) =
      ((affinePairMap f c).1, (affinePairMap f a).1.det • (affinePairMap f c).2) := by
    apply Prod.ext
    · rfl
    · funext i
      change f (a.1.det * c.2 i) = (f.mapMatrix a.1).det * f (c.2 i)
      rw [map_mul, RingHom.map_det]
  change affinePairMap f (affinePairMul (c.1, a.1.det • c.2) (affinePairInvNumerator a)) = _
  rw [affinePairMul_map, hscale, affinePairInvNumerator_map]
  unfold c
  rw [affinePairMul_map]
  rfl

private theorem affinePairCoords_smul {S : Type*} [CommRing S] (c : S) (a : AffinePair n S)
    (i : Fin (n * n + n)) : affinePairCoords (c • a) i = c * affinePairCoords a i := by
  induction i using Fin.addCases with
  | left j => simp only [affinePairCoords, Fin.append_left]; rfl
  | right j => simp only [affinePairCoords, Fin.append_right]; rfl

section Rational

variable {F : Type*} [Field F]

private theorem affineData_inv_rational (a : (Fin n → F) ≃ᵃ[F] (Fin n → F)) :
    affineData a⁻¹ = (affineLinearMatrix a).det⁻¹ • affinePairInvNumerator (affineData a) := by
  have hmat : affineLinearMatrix a⁻¹ =
      (affineLinearMatrix a).det⁻¹ • (affineLinearMatrix a).adjugate := by
    change ((affineLinearGL a)⁻¹).val = (affineLinearGL a).val.det⁻¹ • (affineLinearGL a).val.adjugate
    rw [Matrix.GeneralLinearGroup.coe_inv, Matrix.inv_def, Ring.inverse_eq_inv]
  apply Prod.ext hmat
  change a⁻¹ 0 = (affineLinearMatrix a).det⁻¹ • -((affineLinearMatrix a).adjugate *ᵥ a 0)
  rw [affineInverseTranslation, hmat, Matrix.smul_mulVec, smul_neg]

private theorem affineData_conj_rational (a b : (Fin n → F) ≃ᵃ[F] (Fin n → F)) :
    affineData (a * b * a⁻¹) =
      (affineLinearMatrix a).det⁻¹ • affinePairConjNumerator (affineData a) (affineData b) := by
  let c := affinePairMul (affineData a) (affineData b)
  let v := affinePairInvNumerator (affineData a)
  let d := (affineLinearMatrix a).det
  have hd : d ≠ 0 := (affineLinearGL a).det_ne_zero
  rw [affineData_mul, affineData_mul, affineData_inv_rational]
  apply Prod.ext
  · change c.1 * (d⁻¹ • v.1) = d⁻¹ • (c.1 * v.1)
    exact Matrix.mul_smul _ _ _
  · change c.1 *ᵥ (d⁻¹ • v.2) + c.2 = d⁻¹ • (c.1 *ᵥ v.2 + d • c.2)
    rw [Matrix.mulVec_smul, smul_add, smul_smul, inv_mul_cancel₀ hd, one_smul]

private theorem eval_affineDet {N : ℕ} (a : AffinePair n F) (label : Fin (n * n + n) → Fin N)
    (x : Fin N → F) (h : affinePairMap (eval x) (affineVariables F label) = a) :
    eval x (affineVariables F label).1.det = a.1.det := by
  rw [RingHom.map_det]
  exact congrArg Matrix.det (congrArg Prod.fst h)

/-- The affine inverse has common denominator equal to the determinant of its linear part. -/
noncomputable def aglInvRat (n : ℕ) (F : Type*) [Field F] :
    Fin (n * n + n) → RatFun (n * n + n) F :=
  let a := affineVariables F (n := n) id
  fun i => algebraMap _ _ (affinePairCoords (affinePairInvNumerator a) i) / algebraMap _ _ a.1.det

/-- The affine conjugation map has common denominator equal to the determinant of the
conjugating linear part. -/
noncomputable def aglConjRat (n : ℕ) (F : Type*) [Field F] :
    Fin (n * n + n) → RatFun ((n * n + n) + (n * n + n)) F :=
  let a := affineVariables F (n := n) (Fin.castAdd (n * n + n))
  let b := affineVariables F (n := n) (Fin.natAdd (n * n + n))
  fun i => algebraMap _ _ (affinePairCoords (affinePairConjNumerator a b) i) / algebraMap _ _ a.1.det

/-- Each affine inverse coordinate is regular at an affine automorphism and evaluates to
the corresponding inverse coordinate. -/
theorem aglInvRat_spec (a : (Fin n → F) ≃ᵃ[F] (Fin n → F)) (i : Fin (n * n + n)) :
    ∃ w : RegularAt (affineCoords a),
      regularAtToRatFun (affineCoords a) w = aglInvRat n F i ∧
      regularAtEval (affineCoords a) w = affineCoords a⁻¹ i := by
  let A := affineVariables F (n := n) id
  let x := affineCoords a
  have hA : affinePairMap (eval x) A = affineData a :=
    eval_affineVariables (affineData a) id _ (fun _ => rfl)
  have hd : eval x A.1.det = (affineLinearMatrix a).det :=
    eval_affineDet (affineData a) id x hA
  obtain ⟨w, hw, he⟩ := regularFraction_spec x (affinePairCoords (affinePairInvNumerator A) i)
    A.1.det (hd.symm ▸ (affineLinearGL a).det_ne_zero)
  refine ⟨w, hw, ?_⟩
  change regularAtEval x w = affinePairCoords (affineData a⁻¹) i
  rw [he, affinePairCoords_map, affinePairInvNumerator_map, hA, hd, affineData_inv_rational,
    affinePairCoords_smul, div_eq_mul_inv, mul_comm]

/-- Each affine conjugation coordinate is regular at pairs of affine automorphisms and
evaluates to the corresponding conjugation coordinate. -/
theorem aglConjRat_spec (a b : (Fin n → F) ≃ᵃ[F] (Fin n → F)) (i : Fin (n * n + n)) :
    let x := Fin.append (affineCoords a) (affineCoords b)
    ∃ w : RegularAt x, regularAtToRatFun x w = aglConjRat n F i ∧
      regularAtEval x w = affineCoords (a * b * a⁻¹) i := by
  dsimp only
  let A := affineVariables F (n := n) (Fin.castAdd (n * n + n))
  let B := affineVariables F (n := n) (Fin.natAdd (n * n + n))
  let x := Fin.append (affineCoords a) (affineCoords b)
  have hA : affinePairMap (eval x) A = affineData a :=
    eval_affineVariables_left (affineData a) (affineData b)
  have hB : affinePairMap (eval x) B = affineData b :=
    eval_affineVariables_right (affineData a) (affineData b)
  have hd : eval x A.1.det = (affineLinearMatrix a).det :=
    eval_affineDet (affineData a) (Fin.castAdd (n * n + n)) x hA
  obtain ⟨w, hw, he⟩ := regularFraction_spec x (affinePairCoords (affinePairConjNumerator A B) i)
    A.1.det (hd.symm ▸ (affineLinearGL a).det_ne_zero)
  refine ⟨w, hw, ?_⟩
  change regularAtEval x w = affinePairCoords (affineData (a * b * a⁻¹)) i
  rw [he, affinePairCoords_map, affinePairConjNumerator_map, hA, hB, hd,
    affineData_conj_rational, affinePairCoords_smul, div_eq_mul_inv, mul_comm]

end Rational

/-- The subgroup of affine automorphisms whose linear part is special orthogonal. -/
noncomputable def specialEuclideanSubgroup (n : ℕ) (R : Type*) [CommRing R] :
    Subgroup ((Fin n → R) ≃ᵃ[R] (Fin n → R)) where
  carrier := {a | affineLinearMatrix a ∈ Matrix.specialOrthogonalGroup (Fin n) R}
  one_mem' := by
    change affineLinearMatrix (1 : (Fin n → R) ≃ᵃ[R] (Fin n → R)) ∈ Matrix.specialOrthogonalGroup _ _
    rw [show affineLinearMatrix (1 : (Fin n → R) ≃ᵃ[R] (Fin n → R)) = 1 from
      congrArg Prod.fst affineData_one]
    exact (Matrix.specialOrthogonalGroup (Fin n) R).one_mem
  mul_mem' {a b} ha hb := by
    change affineLinearMatrix (a * b) ∈ Matrix.specialOrthogonalGroup (Fin n) R
    rw [show affineLinearMatrix (a * b) = affineLinearMatrix a * affineLinearMatrix b from
      congrArg Prod.fst (affineData_mul a b)]
    exact (Matrix.specialOrthogonalGroup (Fin n) R).mul_mem ha hb
  inv_mem' {a} ha := by
    change affineLinearMatrix a ∈ Matrix.specialOrthogonalGroup (Fin n) R at ha
    change affineLinearMatrix a⁻¹ ∈ Matrix.specialOrthogonalGroup (Fin n) R
    have h := (Matrix.mem_orthogonalGroup_iff' (Fin n) R).mp
      (Matrix.mem_specialOrthogonalGroup_iff.mp ha).1
    have hmat : affineLinearMatrix a⁻¹ = (affineLinearMatrix a)ᵀ :=
      congrArg Prod.fst (affineData_inv a h)
    rw [hmat]
    exact ((⟨affineLinearMatrix a, ha⟩ : Matrix.specialOrthogonalGroup (Fin n) R)⁻¹).prop

private theorem affineData_inv_se (a : specialEuclideanSubgroup n R) :
    affineData (a⁻¹).val = affinePairOrthoInv (affineData a.val) :=
  affineData_inv a.val ((Matrix.mem_orthogonalGroup_iff' (Fin n) R).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp a.prop).1)

/-- Evaluating the affine composition polynomials gives the coordinates of the composition. -/
theorem eval_aglMulPoly (a b : (Fin n → R) ≃ᵃ[R] (Fin n → R)) (i : Fin (n * n + n)) :
    eval (Fin.append (affineCoords a) (affineCoords b)) (aglMulPoly n R i) = affineCoords (a * b) i := by
  unfold affineCoords aglMulPoly
  rw [affinePairCoords_map, affinePairMul_map, eval_affineVariables_left,
    eval_affineVariables_right, affineData_mul]

/-- The same composition polynomials compute multiplication in the special Euclidean subgroup. -/
theorem eval_seMulPoly (a b : specialEuclideanSubgroup n R) (i : Fin (n * n + n)) :
    eval (Fin.append (affineCoords a.val) (affineCoords b.val)) (aglMulPoly n R i) =
      affineCoords (a * b).val i := eval_aglMulPoly a.val b.val i

/-- Evaluating the inverse polynomials gives inversion in the special Euclidean subgroup. -/
theorem eval_seInvPoly (a : specialEuclideanSubgroup n R) (i : Fin (n * n + n)) :
    eval (affineCoords a.val) (seInvPoly n R i) = affineCoords (a⁻¹).val i := by
  unfold affineCoords seInvPoly
  rw [affinePairCoords_map, affinePairOrthoInv_map,
    eval_affineVariables (affineData a.val) id (affinePairCoords (affineData a.val)) (fun _ => rfl),
    affineData_inv_se]

/-- Evaluating the conjugation polynomials gives `a b a⁻¹` in the special Euclidean subgroup. -/
theorem eval_seConjPoly (a b : specialEuclideanSubgroup n R) (i : Fin (n * n + n)) :
    eval (Fin.append (affineCoords a.val) (affineCoords b.val)) (seConjPoly n R i) =
      affineCoords (a * b * a⁻¹).val i := by
  unfold affineCoords seConjPoly
  change _ = affinePairCoords (affineData (a.val * b.val * (a⁻¹).val)) i
  rw [affinePairCoords_map, affinePairMul_map, affinePairMul_map, affinePairOrthoInv_map,
    eval_affineVariables_left, eval_affineVariables_right, affineData_mul, affineData_mul,
    affineData_inv_se]

end OpenTanuki.GroupTheory.Coordinates
