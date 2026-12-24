import Catalogue.Basic

/-! The rational inverse of an algebra given by structure constants, from its structure tensor and
the coordinates of its identity, without a `Ring` instance on its type.

* `StructAlg.identityCoords T` is the coordinate vector of the two-sided identity of
  `StructAlg F T` when it has one (it is then unique), and `0` otherwise.
* `StructAlg.unitInverseRational T` is `L_x⁻¹ e`, where `L_x` is the matrix of left multiplication
  by the generic element `x = ∑ i, X i • e_i` and `e` the coordinates of the identity: the
  coordinates of the inverse of `x` as rational functions of `X 0, …, X (d - 1)`, with the
  denominator `det L_x`.
* `StructAlg.mul_unitInverseRational`: when the algebra is unital, the generic element times this
  vector is the identity, `∑ i j, T i j o X i y j = e o`.
* `StructAlg.inverseRational_eq_unitInverseRational`: for the ring structure `StructAlg.ring` of an
  associative algebra with identity, it is the inverse `inverseRational` of the standard basis. -/

namespace Catalogue

open OpenTanuki MvPolynomial Module Finset

namespace StructAlg

variable {F : Type*} [Field F] {d : ℕ}

/-- The coordinates of the two-sided identity of `StructAlg F T` when the product has one, which
is then unique, and `0` otherwise. -/
noncomputable def identityCoords (T : Tensor d d d F) : Fin d → F :=
  open Classical in
  if h : _root_.IsUnital (StructAlg F T) then equivFun (Classical.choose h.isUnital) else 0

/-- When the product has a two-sided identity, `identityCoords T` is one. -/
theorem identityCoords_spec {T : Tensor d d d F} (h : _root_.IsUnital (StructAlg F T))
    (x : StructAlg F T) :
    equivFun.symm (identityCoords T) * x = x ∧ x * equivFun.symm (identityCoords T) = x := by
  have he : identityCoords T = equivFun (Classical.choose h.isUnital) := by
    unfold identityCoords
    simp only [h, dite_true]
  rw [he, LinearEquiv.symm_apply_apply]
  exact Classical.choose_spec h.isUnital x

/-- A two-sided identity of `StructAlg F T` has the coordinates `identityCoords T`. -/
theorem identityCoords_eq {T : Tensor d d d F} (e : StructAlg F T) (h1 : ∀ x, e * x = x)
    (h2 : ∀ x, x * e = x) : identityCoords T = equivFun e := by
  have hu : _root_.IsUnital (StructAlg F T) := ⟨⟨e, fun x => ⟨h1 x, h2 x⟩⟩⟩
  have h := (identityCoords_spec hu e).2
  rw [h1] at h
  exact congrArg equivFun h

/-- The matrix of left multiplication by the generic element `x = ∑ i, X i • e_i` of
`StructAlg F T`, with entries in the rational functions: its entry `(o, j)` is
`∑ i, T i j o X i`, the coordinate `o` of `x e_j`. -/
noncomputable def genericMulMatrix (T : Tensor d d d F) :
    Matrix (Fin d) (Fin d) (StraightLine.Division.RatFun d F) :=
  Matrix.of fun o j => ∑ i, algebraMap F _ (T i j o) * StraightLine.Division.vars d F i

/-- The coordinates of the inverse of the generic element of `StructAlg F T` as rational functions
of its coordinates: `L_x⁻¹ e`, where `L_x` is the matrix of left multiplication by the generic
element and `e` the coordinates of the identity. -/
noncomputable def unitInverseRational (T : Tensor d d d F) :
    Fin d → StraightLine.Division.RatFun d F :=
  (genericMulMatrix T)⁻¹.mulVec fun o => algebraMap F _ (identityCoords T o)

/-- When `StructAlg F T` has a two-sided identity, the matrix of left multiplication by the
generic element has a nonzero determinant: it is the identity matrix at the identity. -/
theorem det_genericMulMatrix_ne_zero {T : Tensor d d d F} (h : _root_.IsUnital (StructAlg F T)) :
    (genericMulMatrix T).det ≠ 0 := by
  set K := StraightLine.Division.RatFun d F
  let P : Matrix (Fin d) (Fin d) (MvPolynomial (Fin d) F) :=
    Matrix.of fun o j => ∑ i, C (T i j o) * X i
  have hMP : genericMulMatrix T = P.map (algebraMap _ K) := by
    ext o j
    simp [genericMulMatrix, P, StraightLine.Division.vars]
    rfl
  rw [hMP, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  refine (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial (Fin d) F) K)).mpr ?_
  intro h0
  set e := identityCoords T
  have hev : P.map (eval e) = 1 := by
    ext o j
    have h1 := congrFun (identityCoords_spec h (equivFun.symm (Pi.single j 1))).1 o
    rw [mul_apply] at h1
    simp only [equivFun_symm_apply, Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] at h1
    simp only [Matrix.map_apply, P, Matrix.of_apply, map_sum, map_mul, eval_C, eval_X,
      Matrix.one_apply]
    rw [← h1]
  have := congrArg (eval e) h0
  rw [← RingHom.coe_coe (eval e), RingHom.map_det, RingHom.mapMatrix_apply] at this
  simp only [RingHom.coe_coe] at this
  rw [hev, Matrix.det_one, map_zero] at this
  exact one_ne_zero this

/-- When `StructAlg F T` has a two-sided identity `e`, the generic element `x` times the element
`y` whose coordinates are `unitInverseRational T` is `e`: `∑ i j, T i j o X i y j = e o` for every
coordinate `o`. -/
theorem mul_unitInverseRational {T : Tensor d d d F} (h : _root_.IsUnital (StructAlg F T))
    (o : Fin d) :
    ∑ i, ∑ j, algebraMap F _ (T i j o) * StraightLine.Division.vars d F i *
      unitInverseRational T j = algebraMap F _ (identityCoords T o) := by
  have hdet := det_genericMulMatrix_ne_zero h
  have hmul : (genericMulMatrix T).mulVec (unitInverseRational T) =
      fun o => algebraMap F _ (identityCoords T o) := by
    rw [unitInverseRational, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet), Matrix.one_mulVec]
  have := congrFun hmul o
  rw [← this]
  simp only [genericMulMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_mul]
  exact Finset.sum_comm

/-- For the ring structure `StructAlg.ring` given by an identity `e` and associativity, together
with the algebra structure over `F` of its module structure, the inverse `inverseRational` in
the standard basis is `unitInverseRational T`. -/
theorem inverseRational_eq_unitInverseRational {T : Tensor d d d F} (e : StructAlg F T)
    (h1 : ∀ x : StructAlg F T, e * x = x) (h2 : ∀ x : StructAlg F T, x * e = x)
    (h3 : ∀ x y z : StructAlg F T, x * y * z = x * (y * z)) :
    letI := StructAlg.ring e h1 h2 h3
    letI : Algebra F (StructAlg F T) := Algebra.ofModule smul_mul_assoc mul_smul_comm
    Catalogue.inverseRational (StructAlg.basis : Basis (Fin d) F (StructAlg F T)) =
      unitInverseRational T := by
  let _ := StructAlg.ring e h1 h2 h3
  let _ : Algebra F (StructAlg F T) := Algebra.ofModule smul_mul_assoc mul_smul_comm
  have hT : structureTensor (StructAlg.basis : Basis (Fin d) F (StructAlg F T)) = T :=
    StructAlg.structureTensor_basis
  have he : (StructAlg.basis : Basis (Fin d) F (StructAlg F T)).repr 1 = identityCoords T := by
    rw [identityCoords_eq e h1 h2]
    ext k
    rfl
  simp only [Catalogue.inverseRational, unitInverseRational, genericMulMatrix, hT, he]

end StructAlg

end Catalogue
