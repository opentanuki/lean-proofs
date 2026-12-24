import OpenTanuki.AlgebraicGroups.LieAlgebra
import OpenTanuki.GroupTheory.Coordinates.Isometry
import Mathlib.Algebra.Lie.Classical
import Catalogue.Basic

/-! The general linear, special linear, orthogonal, and symplectic groups as matrix groups. The
isometry group of a bilinear form with matrix `B` is cut out by `Aᵀ B A = B`; for `B = 1`, the
indefinite diagonal form, and the standard alternating form it gives the orthogonal groups
`O_n` and `O(p, q)` and the symplectic group `Sp_{2n}`, and intersecting with the special linear
group gives `SO_n` and `SO(p, q)`. Their points are Mathlib's groups, and their Lie algebras are
Mathlib's `sl`, `so`, `so'`, `sp`, and skew-adjoint matrices. The Cayley transform
`X ↦ (1 - X)(1 + X)⁻¹` maps the Lie algebra of an isometry group into the group wherever `1 + X`
is invertible, and into the special orthogonal group for a nondegenerate form; it is a rational map
in the entries. The adjoint action of the special linear group and of an isometry group of a
nondegenerate form is polynomial in the entries. A structure-constant algebra whose constants
express the commutators of a linearly independent family of matrices spanning a Lie subalgebra is
isomorphic to that subalgebra; this identifies the catalogue's Lie algebra records with Lie
algebras of matrix groups. -/

namespace OpenTanuki.AlgebraicGroups

open Matrix MvPolynomial TrivSqZeroExt GroupTheory.Coordinates StraightLine.Division

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

namespace MatrixAlgGroup

section Equations

variable {R : Type u} [CommRing R] {n : ℕ} {S : Type*} [CommRing S] [Algebra R S]

/-- The row-major entries of a matrix of polynomials vanish at a point exactly when the matrix of
their values is zero. -/
theorem satisfies_vecOfMatrix_iff {m : ℕ}
    (P : Matrix (Fin m) (Fin m) (MvPolynomial (Fin (n * n + 1)) R)) (g : GL (Fin n) S) :
    Satisfies (vecOfMatrix P) g ↔
      (aeval (coordinates g) : MvPolynomial (Fin (n * n + 1)) R →ₐ[R] S).mapMatrix P = 0 := by
  constructor
  · intro h
    ext a b
    have := h (finProdFinEquiv (a, b))
    simp only [vecOfMatrix, Equiv.symm_apply_apply] at this
    simpa only [AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply] using this
  · intro h k
    exact congrFun (congrFun h (finProdFinEquiv.symm k).1) (finProdFinEquiv.symm k).2

theorem aeval_mapMatrix_C {N m : ℕ} (x : Fin N → S) (B : Matrix (Fin m) (Fin m) R) :
    (aeval x : MvPolynomial (Fin N) R →ₐ[R] S).mapMatrix (B.map C) = B.map (algebraMap R S) := by
  ext i j
  simp only [AlgHom.mapMatrix_apply, Matrix.map_apply, aeval_C]

theorem satisfies_append {c d : ℕ} (e : Fin c → MvPolynomial (Fin (n * n + 1)) R)
    (f : Fin d → MvPolynomial (Fin (n * n + 1)) R) (g : GL (Fin n) S) :
    Satisfies (Fin.append e f) g ↔ Satisfies e g ∧ Satisfies f g := by
  simp only [Satisfies, Fin.forall_fin_add, Fin.append_left, Fin.append_right]

end Equations

section Intersection

variable {R : Type u} [CommRing R] {n : ℕ}

/-- The intersection of two matrix groups, with the equations of both. -/
def inf (G H : MatrixAlgGroup.{u, v} R n) : MatrixAlgGroup.{u, v} R n where
  equationCount := G.equationCount + H.equationCount
  equations := Fin.append G.equations H.equations
  one_mem := (satisfies_append _ _ _).mpr ⟨G.one_mem, H.one_mem⟩
  mul_mem hg hh := (satisfies_append _ _ _).mpr
    ⟨G.mul_mem ((satisfies_append _ _ _).mp hg).1 ((satisfies_append _ _ _).mp hh).1,
      H.mul_mem ((satisfies_append _ _ _).mp hg).2 ((satisfies_append _ _ _).mp hh).2⟩
  inv_mem hg := (satisfies_append _ _ _).mpr
    ⟨G.inv_mem ((satisfies_append _ _ _).mp hg).1, H.inv_mem ((satisfies_append _ _ _).mp hg).2⟩

variable (G H : MatrixAlgGroup.{u, v} R n) (S : Type v) [CommRing S] [Algebra R S]

theorem points_inf : (G.inf H).points S = G.points S ⊓ H.points S :=
  Subgroup.ext fun g => satisfies_append G.equations H.equations g

theorem lieAlgebra_inf : (G.inf H).lieAlgebra S = G.lieAlgebra S ⊓ H.lieAlgebra S := by
  ext X
  change tangentUnit X ∈ (G.inf H).points (DualNumber S) ↔ _
  rw [points_inf]
  rfl

end Intersection

section GeneralLinear

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The general linear group, with no equations besides the inverse determinant. -/
def generalLinear : MatrixAlgGroup.{u, v} R n where
  equationCount := 0
  equations := Fin.elim0
  one_mem := fun i => i.elim0
  mul_mem := fun _ _ i => i.elim0
  inv_mem := fun _ i => i.elim0

variable (S : Type v) [CommRing S] [Algebra R S]

theorem points_generalLinear : (generalLinear.{u, v} R n).points S = ⊤ :=
  eq_top_iff.mpr fun _ _ i => i.elim0

theorem lieAlgebra_generalLinear : (generalLinear.{u, v} R n).lieAlgebra S = ⊤ :=
  eq_top_iff.mpr fun _ _ i => i.elim0

end GeneralLinear

section SpecialLinear

variable (R : Type u) [CommRing R] (n : ℕ)

private theorem det_eq_one_iff {S : Type*} [CommRing S] [Algebra R S] (g : GL (Fin n) S) :
    Satisfies ![(matrixVariables R (n := n) Fin.castSucc).det - 1] g ↔
      g ∈ (GeneralLinearGroup.det : GL (Fin n) S →* Sˣ).ker := by
  rw [Satisfies, Fin.forall_fin_one, Matrix.cons_val_zero, map_sub, map_one, AlgHom.map_det,
    aeval_matrixVariables_coordinates, sub_eq_zero, MonoidHom.mem_ker, ← Units.val_eq_one]
  rfl

/-- The special linear group: the determinant of the entries is one. -/
noncomputable def specialLinear : MatrixAlgGroup.{u, v} R n :=
  ofSubgroups ![(matrixVariables R (n := n) Fin.castSucc).det - 1]
    (fun S _ _ => (GeneralLinearGroup.det : GL (Fin n) S →* Sˣ).ker)
    (fun _ _ _ g => det_eq_one_iff R n g)

variable (S : Type v) [CommRing S] [Algebra R S]

/-- The points of the special linear group are Mathlib's special linear group. -/
theorem points_specialLinear :
    (specialLinear.{u, v} R n).points S =
      (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) S →* GL (Fin n) S).range := by
  rw [specialLinear, points_ofSubgroups, SpecialLinearGroup.range_toGL_eq_ker_det]

theorem mem_points_specialLinear {g : GL (Fin n) S} :
    g ∈ (specialLinear.{u, v} R n).points S ↔ g.val.det = 1 := by
  rw [specialLinear, points_ofSubgroups, MonoidHom.mem_ker, ← Units.val_eq_one]
  rfl

/-- The Lie algebra of the special linear group is Mathlib's `sl`, the trace-zero matrices. -/
theorem lieAlgebra_specialLinear :
    (specialLinear.{u, v} R n).lieAlgebra S = LieAlgebra.SpecialLinear.sl (Fin n) S := by
  ext X
  change tangentUnit X ∈ (specialLinear.{u, v} R n).points (DualNumber S) ↔ _
  rw [mem_points_specialLinear, tangentUnit_val, det_tangentMatrix, add_eq_left]
  change inr X.trace = 0 ↔ X.trace = 0
  exact ⟨fun h => inr_injective (h.trans (inr_zero S).symm), fun h => by rw [h, inr_zero]⟩

end SpecialLinear

section FormIsometry

variable {R : Type u} [CommRing R] {n : ℕ}

private theorem formIsometry_iff (B : Matrix (Fin n) (Fin n) R) {S : Type*} [CommRing S]
    [Algebra R S] (g : GL (Fin n) S) :
    Satisfies (vecOfMatrix ((matrixVariables R Fin.castSucc)ᵀ * B.map C *
      matrixVariables R Fin.castSucc - B.map C)) g ↔
        g ∈ formIsometrySubgroup (B.map (algebraMap R S)) := by
  rw [satisfies_vecOfMatrix_iff, map_sub, map_mul, map_mul, aeval_mapMatrix_C,
    AlgHom.mapMatrix_apply, Matrix.transpose_map, ← AlgHom.mapMatrix_apply,
    aeval_matrixVariables_coordinates, sub_eq_zero]
  rfl

/-- The isometry group of the bilinear form with matrix `B`, cut out by `Aᵀ B A = B`. -/
noncomputable def formIsometry (B : Matrix (Fin n) (Fin n) R) : MatrixAlgGroup.{u, v} R n :=
  ofSubgroups (vecOfMatrix ((matrixVariables R Fin.castSucc)ᵀ * B.map C *
      matrixVariables R Fin.castSucc - B.map C))
    (fun S _ _ => formIsometrySubgroup (B.map (algebraMap R S)))
    (fun _ _ _ g => formIsometry_iff B g)

variable (B : Matrix (Fin n) (Fin n) R) (S : Type v) [CommRing S] [Algebra R S]

theorem points_formIsometry :
    (formIsometry.{u, v} B).points S = formIsometrySubgroup (B.map (algebraMap R S)) := by
  rw [formIsometry, points_ofSubgroups]

theorem mem_points_formIsometry {g : GL (Fin n) S} :
    g ∈ (formIsometry.{u, v} B).points S ↔
      g.valᵀ * B.map (algebraMap R S) * g.val = B.map (algebraMap R S) := by
  rw [points_formIsometry]
  rfl

/-- The form `(1 + εX)ᵀ B (1 + εX)` for a constant form `B` is `B + ε (Xᵀ B + B X)`. -/
theorem tangentMatrix_transpose_mul_mul (X : Matrix (Fin n) (Fin n) S)
    (B' : Matrix (Fin n) (Fin n) S) :
    (tangentMatrix X)ᵀ * B'.map inl * tangentMatrix X =
      B'.map inl + (Xᵀ * B' + B' * X).map inr := by
  rw [tangentMatrix, Matrix.transpose_add, Matrix.transpose_one, ← Matrix.transpose_map]
  simp only [add_mul, mul_add, one_mul, mul_one, map_inl_mul_map_inr,
    map_inr_mul_map_inl, map_inr_mul_map_inr, add_zero, Matrix.map_add _ (fun a b => inr_add S a b)]
  abel

/-- The Lie algebra of an isometry group consists of the matrices skew-adjoint for the form,
`Xᵀ B = -B X`. -/
theorem lieAlgebra_formIsometry :
    (formIsometry.{u, v} B).lieAlgebra S =
      skewAdjointMatricesLieSubalgebra (B.map (algebraMap R S)) := by
  ext X
  change tangentUnit X ∈ (formIsometry.{u, v} B).points (DualNumber S) ↔ _
  rw [mem_points_formIsometry, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  have hB : B.map (algebraMap R (DualNumber S)) = (B.map (algebraMap R S)).map inl :=
    Matrix.ext fun _ _ => rfl
  rw [hB, tangentUnit_val, tangentMatrix_transpose_mul_mul, add_eq_left, Matrix.mul_neg,
    ← add_eq_zero_iff_eq_neg]
  constructor
  · intro h
    ext i j
    exact inr_injective (congrFun (congrFun h i) j)
  · intro h
    rw [h]
    exact Matrix.map_zero _ (inr_zero S)

end FormIsometry

section SpecialFormIsometry

variable {R : Type u} [CommRing R] {n : ℕ} (B : Matrix (Fin n) (Fin n) R)

/-- The isometries of determinant one of the bilinear form with matrix `B`. -/
noncomputable def specialFormIsometry : MatrixAlgGroup.{u, v} R n :=
  (formIsometry.{u, v} B).inf (specialLinear.{u, v} R n)

variable (S : Type v) [CommRing S] [Algebra R S]

theorem points_specialFormIsometry :
    (specialFormIsometry.{u, v} B).points S =
      (formIsometry.{u, v} B).points S ⊓ (specialLinear.{u, v} R n).points S :=
  points_inf _ _ S

theorem lieAlgebra_specialFormIsometry :
    (specialFormIsometry.{u, v} B).lieAlgebra S =
      skewAdjointMatricesLieSubalgebra (B.map (algebraMap R S)) ⊓
        LieAlgebra.SpecialLinear.sl (Fin n) S := by
  rw [specialFormIsometry, lieAlgebra_inf, lieAlgebra_formIsometry, lieAlgebra_specialLinear]

/-- A matrix skew-adjoint for an invertible form has trace zero when `2` is not a zero divisor. -/
theorem trace_eq_zero_of_isSkewAdjoint {B' X : Matrix (Fin n) (Fin n) S} (hB : IsUnit B'.det)
    (h2 : IsLeftRegular (2 : S)) (hX : B'.IsSkewAdjoint X) : X.trace = 0 := by
  have hXt : Xᵀ = -(B' * X * B'⁻¹) := by
    calc Xᵀ = Xᵀ * B' * B'⁻¹ := by rw [Matrix.mul_assoc, mul_nonsing_inv _ hB, Matrix.mul_one]
      _ = -(B' * X * B'⁻¹) := by
        rw [show Xᵀ * B' = B' * -X from hX, Matrix.mul_neg, Matrix.neg_mul]
  have htr : X.trace = -X.trace :=
    calc X.trace = Xᵀ.trace := (Matrix.trace_transpose X).symm
      _ = -(B' * X * B'⁻¹).trace := by rw [hXt, Matrix.trace_neg]
      _ = -X.trace := by rw [Matrix.trace_mul_cycle, nonsing_inv_mul _ hB, Matrix.one_mul]
  apply h2
  change 2 * X.trace = 2 * 0
  rw [mul_zero, two_mul]
  nth_rw 2 [htr]
  exact add_neg_cancel _

/-- For an invertible form and `2` not a zero divisor, the isometries of determinant one have the
same Lie algebra as all isometries. -/
theorem lieAlgebra_specialFormIsometry_eq (hB : IsUnit B.det) (h2 : IsLeftRegular (2 : S)) :
    (specialFormIsometry.{u, v} B).lieAlgebra S = (formIsometry.{u, v} B).lieAlgebra S := by
  rw [lieAlgebra_specialFormIsometry, lieAlgebra_formIsometry]
  refine le_antisymm inf_le_left fun X hX => ⟨hX, ?_⟩
  have hB' : IsUnit (B.map (algebraMap R S)).det := by
    have := hB.map (algebraMap R S)
    rwa [RingHom.map_det] at this
  rw [mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule] at hX
  exact trace_eq_zero_of_isSkewAdjoint S hB' h2 hX

end SpecialFormIsometry

section Orthogonal

variable {R : Type u} [CommRing R] {n : ℕ} (S : Type v) [CommRing S] [Algebra R S]

private theorem map_one_algebraMap :
    (1 : Matrix (Fin n) (Fin n) R).map (algebraMap R S) = 1 :=
  Matrix.map_one _ (map_zero _) (map_one _)

/-- The points of the isometry group of the identity form are Mathlib's orthogonal group. -/
theorem mem_points_formIsometry_one {g : GL (Fin n) S} :
    g ∈ (formIsometry.{u, v} (1 : Matrix (Fin n) (Fin n) R)).points S ↔
      g.val ∈ Matrix.orthogonalGroup (Fin n) S := by
  rw [mem_points_formIsometry, map_one_algebraMap, Matrix.mul_one, mem_orthogonalGroup_iff']

/-- The points of the determinant-one isometry group of the identity form are Mathlib's special
orthogonal group. -/
theorem mem_points_specialFormIsometry_one {g : GL (Fin n) S} :
    g ∈ (specialFormIsometry.{u, v} (1 : Matrix (Fin n) (Fin n) R)).points S ↔
      g.val ∈ Matrix.specialOrthogonalGroup (Fin n) S := by
  rw [points_specialFormIsometry, Subgroup.mem_inf, mem_points_formIsometry_one,
    mem_points_specialLinear, Matrix.mem_specialOrthogonalGroup_iff]

/-- The Lie algebra of the orthogonal group of the identity form is Mathlib's `so`. -/
theorem lieAlgebra_formIsometry_one :
    (formIsometry.{u, v} (1 : Matrix (Fin n) (Fin n) R)).lieAlgebra S =
      LieAlgebra.Orthogonal.so (Fin n) S := by
  rw [lieAlgebra_formIsometry, map_one_algebraMap]
  rfl

end Orthogonal

section Reindex

variable {S : Type*} [CommRing S] {m : Type*} [Fintype m] {k : ℕ}

private theorem reindex_mul (e : m ≃ Fin k) (A B : Matrix m m S) :
    reindex e e A * reindex e e B = reindex e e (A * B) := by
  simp only [reindex_apply, submatrix_mul_equiv]

private theorem isometry_reindex (e : m ≃ Fin k) (J A : Matrix m m S) :
    (reindex e e A)ᵀ * reindex e e J * reindex e e A = reindex e e J ↔ Aᵀ * J * A = J := by
  rw [transpose_reindex, reindex_mul, reindex_mul, (reindex e e).injective.eq_iff]

private theorem isSkewAdjoint_reindex (e : m ≃ Fin k) (J Y : Matrix m m S) :
    (reindex e e J).IsSkewAdjoint (reindex e e Y) ↔ J.IsSkewAdjoint Y := by
  simp only [Matrix.IsSkewAdjoint, Matrix.IsAdjointPair]
  rw [transpose_reindex, reindex_mul, show -(reindex e e Y) = reindex e e (-Y) from rfl,
    reindex_mul, (reindex e e).injective.eq_iff]

omit [CommRing S] [Fintype m] in
private theorem reindex_reindex_symm (e : m ≃ Fin k) (X : Matrix (Fin k) (Fin k) S) :
    reindex e e (reindex e.symm e.symm X) = X := by
  rw [← reindex_symm, Equiv.apply_symm_apply]

end Reindex

section Indefinite

variable {R : Type u} [CommRing R] (p q : ℕ)

/-- The diagonal form with `p` entries `1` followed by `q` entries `-1`, the reindexing of Mathlib's
`indefiniteDiagonal`. -/
def indefiniteForm (R : Type*) [CommRing R] : Matrix (Fin (p + q)) (Fin (p + q)) R :=
  reindex finSumFinEquiv finSumFinEquiv (LieAlgebra.Orthogonal.indefiniteDiagonal (Fin p) (Fin q) R)

theorem map_indefiniteForm {S : Type*} [CommRing S] (f : R →+* S) :
    (indefiniteForm p q R).map f = indefiniteForm p q S := by
  ext i j
  simp only [indefiniteForm, reindex_apply, Matrix.map_apply, submatrix_apply,
    LieAlgebra.Orthogonal.indefiniteDiagonal, Matrix.diagonal_apply]
  split_ifs <;> rcases finSumFinEquiv.symm i with a | a <;> simp

/-- The form `diag(1^p, (-1)^q)` is nondegenerate. -/
theorem isUnit_det_indefiniteForm : IsUnit (indefiniteForm p q R).det := by
  rw [indefiniteForm, Matrix.det_reindex_self, LieAlgebra.Orthogonal.indefiniteDiagonal,
    Matrix.det_diagonal]
  refine Finset.prod_induction _ IsUnit (fun _ _ => IsUnit.mul) isUnit_one ?_
  rintro (i | i) _ <;> simp

variable (S : Type v) [CommRing S] [Algebra R S]

/-- The Lie algebra of the indefinite orthogonal group `O(p, q)` is Mathlib's `so'` after
reindexing. -/
theorem mem_lieAlgebra_formIsometry_indefiniteForm (X : Matrix (Fin (p + q)) (Fin (p + q)) S) :
    X ∈ (formIsometry.{u, v} (indefiniteForm p q R)).lieAlgebra S ↔
      reindex finSumFinEquiv.symm finSumFinEquiv.symm X ∈
        LieAlgebra.Orthogonal.so' (Fin p) (Fin q) S := by
  rw [lieAlgebra_formIsometry, map_indefiniteForm, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, LieAlgebra.Orthogonal.so',
    mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule, indefiniteForm,
    ← isSkewAdjoint_reindex finSumFinEquiv, reindex_reindex_symm]

end Indefinite

section Symplectic

variable {R : Type u} [CommRing R] (n : ℕ)

theorem map_symplecticForm {S : Type*} [CommRing S] (f : R →+* S) :
    (symplecticForm n R).map f = symplecticForm n S := by
  rw [symplecticForm, symplecticForm, coe_reindexRingEquiv, coe_reindexRingEquiv, reindex_apply,
    reindex_apply, ← submatrix_map, Matrix.J, Matrix.J, fromBlocks_map, Matrix.map_zero _ (map_zero f),
    Matrix.map_neg _ (map_neg f), Matrix.map_one _ (map_zero f) (map_one f)]

theorem isUnit_det_symplecticForm {S : Type*} [CommRing S] : IsUnit (symplecticForm n S).det := by
  rw [symplecticForm, coe_reindexRingEquiv, det_reindex_self]
  exact isUnit_det_J (Fin n) S

variable (S : Type v) [CommRing S] [Algebra R S]

/-- The points of the isometry group of the symplectic form are Mathlib's symplectic group after
reindexing. -/
theorem mem_points_formIsometry_symplecticForm {g : GL (Fin (n + n)) S} :
    g ∈ (formIsometry.{u, v} (symplecticForm n R)).points S ↔
      reindex finSumFinEquiv.symm finSumFinEquiv.symm g.val ∈ Matrix.symplecticGroup (Fin n) S := by
  rw [mem_points_formIsometry, map_symplecticForm, SymplecticGroup.mem_iff', symplecticForm,
    coe_reindexRingEquiv, ← isometry_reindex finSumFinEquiv, reindex_reindex_symm]

/-- The Lie algebra of the symplectic group is Mathlib's `sp` after reindexing. -/
theorem mem_lieAlgebra_formIsometry_symplecticForm (X : Matrix (Fin (n + n)) (Fin (n + n)) S) :
    X ∈ (formIsometry.{u, v} (symplecticForm n R)).lieAlgebra S ↔
      reindex finSumFinEquiv.symm finSumFinEquiv.symm X ∈ LieAlgebra.Symplectic.sp (Fin n) S := by
  rw [lieAlgebra_formIsometry, map_symplecticForm, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule, LieAlgebra.Symplectic.sp,
    mem_skewAdjointMatricesLieSubalgebra, mem_skewAdjointMatricesSubmodule, symplecticForm,
    coe_reindexRingEquiv, ← isSkewAdjoint_reindex finSumFinEquiv, reindex_reindex_symm]

end Symplectic

section Cayley

variable {S : Type*} [CommRing S] {n : ℕ}

/-- The Cayley transform `(1 - X)(1 + X)⁻¹` of a square matrix. -/
noncomputable def cayley (X : Matrix (Fin n) (Fin n) S) : Matrix (Fin n) (Fin n) S :=
  (1 - X) * (1 + X)⁻¹

/-- The Cayley transform of a skew-adjoint matrix with `1 + X` invertible is an isometry of the
form. -/
theorem cayley_transpose_mul_mul (B X : Matrix (Fin n) (Fin n) S) (hX : B.IsSkewAdjoint X)
    (h : IsUnit (1 + X).det) : (cayley X)ᵀ * B * cayley X = B := by
  have hX' : Xᵀ * B = B * -X := hX
  have hP : (1 + X)ᵀ * B = B * (1 - X) := by
    rw [Matrix.transpose_add, Matrix.transpose_one, add_mul, Matrix.one_mul, hX', mul_sub,
      Matrix.mul_one, Matrix.mul_neg, sub_eq_add_neg]
  have hQ : (1 - X)ᵀ * B = B * (1 + X) := by
    rw [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, Matrix.one_mul, hX', mul_add,
      Matrix.mul_one, Matrix.mul_neg, sub_neg_eq_add]
  have hcomm : (1 + X) * (1 - X) = (1 - X) * (1 + X) := by
    simp only [add_mul, sub_mul, mul_add, mul_sub, Matrix.one_mul, Matrix.mul_one]
    abel
  calc (cayley X)ᵀ * B * cayley X
      = ((1 + X)⁻¹)ᵀ * ((1 - X)ᵀ * B) * (1 - X) * (1 + X)⁻¹ := by
        rw [cayley, Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
    _ = ((1 + X)⁻¹)ᵀ * B * ((1 + X) * (1 - X)) * (1 + X)⁻¹ := by
        rw [hQ]
        simp only [Matrix.mul_assoc]
    _ = ((1 + X)⁻¹)ᵀ * B * (1 - X) := by
        rw [hcomm]
        simp only [Matrix.mul_assoc]
        rw [mul_nonsing_inv _ h, Matrix.mul_one]
    _ = ((1 + X)⁻¹)ᵀ * ((1 + X)ᵀ * B) := by rw [hP, Matrix.mul_assoc]
    _ = B := by
        rw [← Matrix.mul_assoc, ← Matrix.transpose_mul, mul_nonsing_inv _ h, Matrix.transpose_one,
          Matrix.one_mul]

/-- For an invertible form, the Cayley transform of a skew-adjoint matrix with `1 + X` invertible
has determinant one. -/
theorem det_cayley (B X : Matrix (Fin n) (Fin n) S) (hB : IsUnit B.det) (hX : B.IsSkewAdjoint X)
    (h : IsUnit (1 + X).det) : (cayley X).det = 1 := by
  have hX' : Xᵀ * B = B * -X := hX
  have hXt : (1 - X)ᵀ = B * (1 + X) * B⁻¹ := by
    calc (1 - X)ᵀ = (1 - X)ᵀ * B * B⁻¹ := by
          rw [Matrix.mul_assoc, mul_nonsing_inv _ hB, Matrix.mul_one]
      _ = B * (1 + X) * B⁻¹ := by
          rw [Matrix.transpose_sub, Matrix.transpose_one, sub_mul, Matrix.one_mul, hX', mul_add,
            Matrix.mul_one, Matrix.mul_neg, sub_neg_eq_add]
  have hdet : (1 - X).det = (1 + X).det := by
    rw [← Matrix.det_transpose, hXt, det_conj ((isUnit_iff_isUnit_det B).mpr hB)]
  rw [cayley, Matrix.det_mul, det_nonsing_inv, hdet]
  exact Ring.mul_inverse_cancel _ h

variable {R : Type u} [CommRing R]

/-- For a nondegenerate form, the Cayley transform maps each element `X` of the Lie algebra of the
isometry group with `1 + X` invertible to a point of the group. -/
theorem exists_mem_points_formIsometry_cayley {S : Type v} [CommRing S] [Algebra R S]
    (B : Matrix (Fin n) (Fin n) R) (hB : IsUnit B.det) {X : Matrix (Fin n) (Fin n) S}
    (hX : X ∈ (formIsometry.{u, v} B).lieAlgebra S) (h : IsUnit (1 + X).det) :
    ∃ g ∈ (formIsometry.{u, v} B).points S, g.val = cayley X := by
  rw [lieAlgebra_formIsometry, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule] at hX
  have hB' : IsUnit (B.map (algebraMap R S)).det := by
    have := hB.map (algebraMap R S)
    rwa [RingHom.map_det] at this
  have hc := cayley_transpose_mul_mul _ X hX h
  have hdet : IsUnit (cayley X).det := by
    have hsq := congrArg Matrix.det hc
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hsq
    have h1 : (B.map (algebraMap R S)).det * ((cayley X).det * (cayley X).det) =
        (B.map (algebraMap R S)).det * 1 := by
      linear_combination hsq
    exact isUnit_iff_exists_inv.mpr ⟨_, hB'.mul_left_cancel h1⟩
  exact ⟨nonsingInvUnit _ hdet, (mem_points_formIsometry B S).mpr hc, rfl⟩

/-- For a nondegenerate form, the Cayley transform maps each element `X` of the Lie algebra of the
isometry group with `1 + X` invertible to a point of determinant one. -/
theorem exists_mem_points_specialFormIsometry_cayley {S : Type v} [CommRing S] [Algebra R S]
    (B : Matrix (Fin n) (Fin n) R) (hB : IsUnit B.det) {X : Matrix (Fin n) (Fin n) S}
    (hX : X ∈ (formIsometry.{u, v} B).lieAlgebra S) (h : IsUnit (1 + X).det) :
    ∃ g ∈ (specialFormIsometry.{u, v} B).points S, g.val = cayley X := by
  obtain ⟨g, hg, hgv⟩ := exists_mem_points_formIsometry_cayley B hB hX h
  rw [lieAlgebra_formIsometry, mem_skewAdjointMatricesLieSubalgebra,
    mem_skewAdjointMatricesSubmodule] at hX
  have hB' : IsUnit (B.map (algebraMap R S)).det := by
    have := hB.map (algebraMap R S)
    rwa [RingHom.map_det] at this
  refine ⟨g, ?_, hgv⟩
  rw [points_specialFormIsometry]
  refine Subgroup.mem_inf.mpr ⟨hg, ?_⟩
  rw [mem_points_specialLinear, hgv]
  exact det_cayley _ X hB' hX h

/-- The Cayley transform as a rational map in the entries, with numerator `(1 - X) adj(1 + X)`
and denominator `det(1 + X)`. -/
noncomputable def cayleyRat (n : ℕ) (F : Type*) [Field F] : Fin (n * n) → RatFun (n * n) F :=
  fun i => algebraMap _ _ (vecOfMatrix ((1 - matrixVariables F (n := n) id) *
      (1 + matrixVariables F (n := n) id).adjugate) i) /
    algebraMap _ _ (1 + matrixVariables F (n := n) id).det

/-- The Cayley rational map is regular at every matrix `X` with `det(1 + X) ≠ 0`, where it
evaluates to the Cayley transform. -/
theorem cayleyRat_spec {F : Type*} [Field F] (X : Matrix (Fin n) (Fin n) F)
    (h : (1 + X).det ≠ 0) (i : Fin (n * n)) :
    ∃ w : RegularAt (vecOfMatrix X), regularAtToRatFun (vecOfMatrix X) w = cayleyRat n F i ∧
      regularAtEval (vecOfMatrix X) w = vecOfMatrix (cayley X) i := by
  have hv : (eval (vecOfMatrix X)).mapMatrix (matrixVariables F (n := n) id) = X :=
    eval_matrixVariables_self X
  have hd : eval (vecOfMatrix X) (1 + matrixVariables F (n := n) id).det = (1 + X).det := by
    rw [RingHom.map_det, map_add, map_one, hv]
  obtain ⟨w, hw, he⟩ := regularFraction_spec (vecOfMatrix X)
    (vecOfMatrix ((1 - matrixVariables F (n := n) id) * (1 + matrixVariables F (n := n) id).adjugate) i)
    (1 + matrixVariables F (n := n) id).det (by rw [hd]; exact h)
  refine ⟨w, hw, ?_⟩
  rw [he, hd]
  have hn : eval (vecOfMatrix X) (vecOfMatrix ((1 - matrixVariables F (n := n) id) *
      (1 + matrixVariables F (n := n) id).adjugate) i) = vecOfMatrix ((1 - X) * (1 + X).adjugate) i := by
    change vecOfMatrix ((eval (vecOfMatrix X)).mapMatrix ((1 - matrixVariables F (n := n) id) *
      (1 + matrixVariables F (n := n) id).adjugate)) i = _
    rw [map_mul, map_sub, map_one, RingHom.map_adjugate, map_add, map_one, hv]
  rw [hn, cayley, Matrix.inv_def, Matrix.mul_smul, Ring.inverse_eq_inv]
  simp only [vecOfMatrix, Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]

end Cayley

section RawCoordinates

variable {R : Type u} [CommRing R] {n : ℕ} {S : Type v} [CommRing S] [Algebra R S]

private theorem aeval_vecOfMatrix {N : ℕ} (x : Fin N → S)
    (M : Matrix (Fin n) (Fin n) (MvPolynomial (Fin N) R)) (i : Fin (n * n)) :
    aeval x (vecOfMatrix M i) =
      vecOfMatrix ((aeval x : MvPolynomial (Fin N) R →ₐ[R] S).mapMatrix M) i := rfl

private theorem aeval_append_left {k : ℕ} (A : Matrix (Fin n) (Fin n) S) (y : Fin k → S) :
    (aeval (Fin.append (vecOfMatrix A) y) : MvPolynomial (Fin (n * n + k)) R →ₐ[R] S).mapMatrix
      (matrixVariables R (Fin.castAdd k)) = A := by
  rw [aeval_matrixVariables]
  ext i j
  simp only [Matrix.of_apply, Fin.append_left, vecOfMatrix, Equiv.symm_apply_apply]

private theorem aeval_append_right {k : ℕ} (y : Fin k → S) (A : Matrix (Fin n) (Fin n) S) :
    (aeval (Fin.append y (vecOfMatrix A)) : MvPolynomial (Fin (k + n * n)) R →ₐ[R] S).mapMatrix
      (matrixVariables R (Fin.natAdd k)) = A := by
  rw [aeval_matrixVariables]
  ext i j
  simp only [Matrix.of_apply, Fin.append_right, vecOfMatrix, Equiv.symm_apply_apply]

private theorem aeval_self (A : Matrix (Fin n) (Fin n) S) :
    (aeval (vecOfMatrix A) : MvPolynomial (Fin (n * n)) R →ₐ[R] S).mapMatrix
      (matrixVariables R id) = A := by
  rw [aeval_matrixVariables]
  ext i j
  simp only [Matrix.of_apply, id_eq, vecOfMatrix, Equiv.symm_apply_apply]

private theorem inv_val_eq_adjugate (g : GL (Fin n) S) (h : g.val.det = 1) :
    (g⁻¹).val = g.val.adjugate := by
  rw [coe_units_inv, Matrix.inv_def, h, Ring.inverse_one, one_smul]

/-- For a matrix group whose points have determinant one, the inverse is the polynomial map
`slInvPoly`, the adjugate, in the entries. -/
theorem aeval_slInvPoly_inv (G : MatrixAlgGroup.{u, v} R n)
    (hG : ∀ g ∈ G.points S, g.val.det = 1) (g : G.points S) (i : Fin (n * n)) :
    aeval (vecOfMatrix g.val.val) (slInvPoly n R i) = vecOfMatrix (g⁻¹).val.val i := by
  rw [slInvPoly, aeval_vecOfMatrix, AlgHom.map_adjugate, aeval_self, Subgroup.coe_inv,
    inv_val_eq_adjugate _ (hG g g.property)]

/-- For a matrix group whose points have determinant one, the adjoint action is the polynomial
map `slConjPoly`, `(g, X) ↦ g X adj(g)`, in the entries. -/
theorem aeval_slConjPoly_adjoint (G : MatrixAlgGroup.{u, v} R n)
    (hG : ∀ g ∈ G.points S, g.val.det = 1) (g : G.points S) (X : G.lieAlgebra S)
    (i : Fin (n * n)) :
    aeval (Fin.append (vecOfMatrix g.val.val) (vecOfMatrix X.val)) (slConjPoly n R i) =
      vecOfMatrix (G.adjoint g X).val i := by
  rw [slConjPoly, aeval_vecOfMatrix, map_mul, map_mul, AlgHom.map_adjugate, aeval_append_left,
    aeval_append_right, adjoint_apply_coe, Subgroup.coe_inv,
    inv_val_eq_adjugate _ (hG g g.property)]

/-- The points of the special linear group have determinant one. -/
theorem det_eq_one_of_mem_points_specialLinear (g : GL (Fin n) S)
    (hg : g ∈ (specialLinear.{u, v} R n).points S) : g.val.det = 1 :=
  (mem_points_specialLinear R n S).mp hg

private theorem map_inv_of_isUnit (B : Matrix (Fin n) (Fin n) R) (hB : IsUnit B.det) :
    (B⁻¹).map (algebraMap R S) = (B.map (algebraMap R S))⁻¹ := by
  refine (Matrix.inv_eq_left_inv ?_).symm
  rw [← RingHom.mapMatrix_apply, ← RingHom.mapMatrix_apply, ← map_mul, nonsing_inv_mul _ hB,
    map_one]

private theorem formIsometry_inv_val (B : Matrix (Fin n) (Fin n) R) (hB : IsUnit B.det)
    (g : (formIsometry.{u, v} B).points S) :
    (B⁻¹).map (algebraMap R S) * g.val.valᵀ * B.map (algebraMap R S) = (g⁻¹).val.val := by
  have hg := (mem_points_formIsometry B S).mp g.property
  rw [Subgroup.coe_inv, coe_units_inv, map_inv_of_isUnit B hB]
  refine (Matrix.inv_eq_left_inv ?_).symm
  have hB' : IsUnit (B.map (algebraMap R S)).det := by
    have := hB.map (algebraMap R S)
    rwa [RingHom.map_det] at this
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _ g.val.val, hg,
    nonsing_inv_mul _ hB']

/-- For a nondegenerate form, the inverse in the isometry group is the polynomial map
`formInvPoly`, `g ↦ B⁻¹ gᵀ B`, in the entries. -/
theorem aeval_formInvPoly_inv (B : Matrix (Fin n) (Fin n) R) (hB : IsUnit B.det)
    (g : (formIsometry.{u, v} B).points S) (i : Fin (n * n)) :
    aeval (vecOfMatrix g.val.val) (formInvPoly B i) = vecOfMatrix (g⁻¹).val.val i := by
  change aeval (vecOfMatrix g.val.val) (vecOfMatrix ((B⁻¹).map C *
    (matrixVariables R (n := n) id)ᵀ * B.map C) i) = _
  rw [aeval_vecOfMatrix, map_mul, map_mul, aeval_mapMatrix_C, aeval_mapMatrix_C,
    AlgHom.mapMatrix_apply, Matrix.transpose_map, ← AlgHom.mapMatrix_apply, aeval_self,
    formIsometry_inv_val B hB]

/-- For a nondegenerate form, the adjoint action of the isometry group is the polynomial map
`formConjPoly`, `(g, X) ↦ g X B⁻¹ gᵀ B`, in the entries. -/
theorem aeval_formConjPoly_adjoint (B : Matrix (Fin n) (Fin n) R) (hB : IsUnit B.det)
    (g : (formIsometry.{u, v} B).points S) (X : (formIsometry.{u, v} B).lieAlgebra S)
    (i : Fin (n * n)) :
    aeval (Fin.append (vecOfMatrix g.val.val) (vecOfMatrix X.val)) (formConjPoly B i) =
      vecOfMatrix ((formIsometry.{u, v} B).adjoint g X).val i := by
  change aeval (Fin.append (vecOfMatrix g.val.val) (vecOfMatrix X.val))
    (vecOfMatrix (matrixVariables R (Fin.castAdd (n * n)) * matrixVariables R (Fin.natAdd (n * n)) *
      ((B⁻¹).map C * (matrixVariables R (n := n) (Fin.castAdd (n * n)))ᵀ * B.map C)) i) = _
  rw [aeval_vecOfMatrix, map_mul, map_mul, map_mul, map_mul, aeval_mapMatrix_C, aeval_mapMatrix_C,
    AlgHom.mapMatrix_apply (M := (matrixVariables R (Fin.castAdd (n * n)))ᵀ), Matrix.transpose_map,
    ← AlgHom.mapMatrix_apply, aeval_append_left, aeval_append_right, formIsometry_inv_val B hB,
    adjoint_apply_coe]

/-- For a matrix group `G` whose points lie in those of a matrix group `H` of the same degree, the
adjoint action of `G` is the restriction of that of `H`. -/
theorem adjoint_val_of_le (G H : MatrixAlgGroup.{u, v} R n)
    (hGH : ∀ (T : Type v) [CommRing T] [Algebra R T], G.points T ≤ H.points T) (g : G.points S)
    (X : G.lieAlgebra S) :
    (G.adjoint g X).val =
      (H.adjoint ⟨g.val, hGH S g.property⟩ ⟨X.val, lieAlgebra_mono G hGH X.property⟩).val :=
  rfl

/-- For a matrix group whose points are isometries of a nondegenerate form `B`, the inverse is the
polynomial map `formInvPoly`, `g ↦ B⁻¹ gᵀ B`, in the entries. -/
theorem aeval_formInvPoly_inv_of_le (B : Matrix (Fin n) (Fin n) R) (hB : IsUnit B.det)
    (G : MatrixAlgGroup.{u, v} R n)
    (hG : ∀ (T : Type v) [CommRing T] [Algebra R T], G.points T ≤ (formIsometry.{u, v} B).points T)
    (g : G.points S) (i : Fin (n * n)) :
    aeval (vecOfMatrix g.val.val) (formInvPoly B i) = vecOfMatrix (g⁻¹).val.val i :=
  aeval_formInvPoly_inv B hB ⟨g.val, hG S g.property⟩ i

/-- For a matrix group whose points are isometries of a nondegenerate form `B`, the adjoint action
is the polynomial map `formConjPoly`, `(g, X) ↦ g X B⁻¹ gᵀ B`, in the entries. -/
theorem aeval_formConjPoly_adjoint_of_le (B : Matrix (Fin n) (Fin n) R) (hB : IsUnit B.det)
    (G : MatrixAlgGroup.{u, v} R n)
    (hG : ∀ (T : Type v) [CommRing T] [Algebra R T], G.points T ≤ (formIsometry.{u, v} B).points T)
    (g : G.points S) (X : G.lieAlgebra S) (i : Fin (n * n)) :
    aeval (Fin.append (vecOfMatrix g.val.val) (vecOfMatrix X.val)) (formConjPoly B i) =
      vecOfMatrix (G.adjoint g X).val i :=
  aeval_formConjPoly_adjoint B hB ⟨g.val, hG S g.property⟩
    ⟨X.val, lieAlgebra_mono G hG X.property⟩ i

/-- The points of the special isometry group of `B` are isometries of `B`. -/
theorem points_specialFormIsometry_le (B : Matrix (Fin n) (Fin n) R) (T : Type v) [CommRing T]
    [Algebra R T] :
    (specialFormIsometry.{u, v} B).points T ≤ (formIsometry.{u, v} B).points T := by
  rw [points_specialFormIsometry]
  exact inf_le_left

/-- For a nondegenerate form `B`, the adjoint action of the special isometry group `SO(B)`, such as
`SO(p, q)`, is the polynomial map `formConjPoly`, `(g, X) ↦ g X B⁻¹ gᵀ B`, in the entries. -/
theorem aeval_formConjPoly_adjoint_specialFormIsometry (B : Matrix (Fin n) (Fin n) R)
    (hB : IsUnit B.det) (g : (specialFormIsometry.{u, v} B).points S)
    (X : (specialFormIsometry.{u, v} B).lieAlgebra S) (i : Fin (n * n)) :
    aeval (Fin.append (vecOfMatrix g.val.val) (vecOfMatrix X.val)) (formConjPoly B i) =
      vecOfMatrix ((specialFormIsometry.{u, v} B).adjoint g X).val i :=
  aeval_formConjPoly_adjoint_of_le B hB _ (fun T _ _ => points_specialFormIsometry_le B T) g X i

end RawCoordinates

section StructureConstants

open Catalogue

variable {R : Type*} [CommRing R]

/-- The linear map `x ↦ ∑ a, x a • B a` from a structure-constant algebra to matrices. -/
private noncomputable def sumMap {d m : ℕ} {T : Tensor d d d R}
    (B : Fin d → Matrix (Fin m) (Fin m) R) : StructAlg R T →ₗ[R] Matrix (Fin m) (Fin m) R :=
  (Fintype.linearCombination R B).comp (StructAlg.equivFun : StructAlg R T ≃ₗ[R] _).toLinearMap

private theorem sumMap_apply {d m : ℕ} {T : Tensor d d d R}
    (B : Fin d → Matrix (Fin m) (Fin m) R) (x : StructAlg R T) :
    sumMap B x = ∑ a, x a • B a :=
  Fintype.linearCombination_apply R B x

private theorem sumMap_mul {d m : ℕ} {T : Tensor d d d R} (B : Fin d → Matrix (Fin m) (Fin m) R)
    (hB : ∀ a b, ∑ c, T a b c • B c = B a * B b - B b * B a) (x y : StructAlg R T) :
    sumMap B (x * y) = sumMap B x * sumMap B y - sumMap B y * sumMap B x := by
  have hL : sumMap B (x * y) = ∑ a, ∑ b, (x a * y b) • ∑ c, T a b c • B c := by
    rw [sumMap_apply]
    simp only [StructAlg.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by
      rw [show T a b c * x a * y b = x a * y b * T a b c by ring]
  have hR : sumMap B x * sumMap B y - sumMap B y * sumMap B x =
      ∑ a, ∑ b, (x a * y b) • (B a * B b - B b * B a) := by
    simp only [sumMap_apply, Finset.sum_mul, Finset.mul_sum, smul_mul_smul_comm]
    conv_lhs => arg 2; rw [Finset.sum_comm]
    simp only [← Finset.sum_sub_distrib, smul_sub, mul_comm (y _) (x _)]
    exact Finset.sum_comm
  rw [hL, hR]
  simp only [hB]

private theorem sumMap_injective {d m : ℕ} {T : Tensor d d d R}
    {B : Fin d → Matrix (Fin m) (Fin m) R} (hind : LinearIndependent R B) :
    Function.Injective (sumMap (T := T) B) := fun _ _ h =>
  StructAlg.equivFun.injective
    ((linearIndependent_iff_injective_fintypeLinearCombination.mp hind) h)

/-- A structure-constant algebra whose constants express the commutators of a linearly
independent family of matrices spanning a Lie subalgebra is isomorphic to that subalgebra, by the
linear map sending the `a`-th basis element to the `a`-th matrix. -/
noncomputable def lieEquivOfCommutators {d m : ℕ} {T : Tensor d d d R}
    (hself : ∀ x : StructAlg R T, x * x = 0)
    (hleib : ∀ x y z : StructAlg R T, x * (y * z) = x * y * z + y * (x * z))
    (L : LieSubalgebra R (Matrix (Fin m) (Fin m) R)) (B : Fin d → Matrix (Fin m) (Fin m) R)
    (hB : ∀ a b, ∑ c, T a b c • B c = B a * B b - B b * B a) (hind : LinearIndependent R B)
    (hmem : ∀ a, B a ∈ L) (hspan : ∀ X ∈ L, ∃ c : Fin d → R, ∑ a, c a • B a = X) :
    letI := StructAlg.lieRing hself hleib
    letI := StructAlg.lieAlgebra hself hleib
    StructAlg R T ≃ₗ⁅R⁆ L :=
  letI := StructAlg.lieRing hself hleib
  letI := StructAlg.lieAlgebra hself hleib
  have hin : ∀ x : StructAlg R T, sumMap B x ∈ L.toSubmodule := fun x => by
    rw [sumMap_apply]
    exact L.toSubmodule.sum_mem fun a _ => L.toSubmodule.smul_mem _ (hmem a)
  LieEquiv.ofBijective
    { (sumMap B).codRestrict L.toSubmodule hin with
      map_lie' := fun {x y} => Subtype.ext (sumMap_mul B hB x y) }
    ⟨fun x y h => sumMap_injective hind (congrArg Subtype.val h), fun X => by
      obtain ⟨c, hc⟩ := hspan X.val X.property
      exact ⟨c, Subtype.ext ((sumMap_apply B c).trans hc)⟩⟩

/-- The isomorphism `lieEquivOfCommutators` sends the `a`-th basis element to the `a`-th
matrix. -/
theorem lieEquivOfCommutators_basis {d m : ℕ} {T : Tensor d d d R}
    (hself : ∀ x : StructAlg R T, x * x = 0)
    (hleib : ∀ x y z : StructAlg R T, x * (y * z) = x * y * z + y * (x * z))
    (L : LieSubalgebra R (Matrix (Fin m) (Fin m) R)) (B : Fin d → Matrix (Fin m) (Fin m) R)
    (hB : ∀ a b, ∑ c, T a b c • B c = B a * B b - B b * B a) (hind : LinearIndependent R B)
    (hmem : ∀ a, B a ∈ L) (hspan : ∀ X ∈ L, ∃ c : Fin d → R, ∑ a, c a • B a = X) (a : Fin d) :
    ((lieEquivOfCommutators hself hleib L B hB hind hmem hspan (StructAlg.basis a) : L) :
      Matrix (Fin m) (Fin m) R) = B a := by
  change sumMap B (StructAlg.basis a) = B a
  rw [sumMap_apply]
  simp only [StructAlg.basis_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- Over a field, a linearly independent family of `finrank L` matrices in a subspace `L` spans
it. -/
theorem exists_sum_eq_of_finrank {K : Type*} [Field K] {m d : ℕ}
    (L : Submodule K (Matrix (Fin m) (Fin m) K)) (B : Fin d → Matrix (Fin m) (Fin m) K)
    (hind : LinearIndependent K B) (hmem : ∀ a, B a ∈ L) (hd : Module.finrank K L = d) :
    ∀ X ∈ L, ∃ c : Fin d → K, ∑ a, c a • B a = X := by
  intro X hX
  let B' : Fin d → L := fun a => ⟨B a, hmem a⟩
  have hind' : LinearIndependent K B' := LinearIndependent.of_comp L.subtype hind
  have htop : Submodule.span K (Set.range B') = ⊤ :=
    hind'.span_eq_top_of_card_eq_finrank' (by rw [Fintype.card_fin, hd])
  have hX' : (⟨X, hX⟩ : L) ∈ Submodule.span K (Set.range B') := htop ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hX'
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa only [Submodule.coe_sum, Submodule.coe_smul, B'] using this

/-- Commutator relations among integer matrices with integer structure constants hold for their
images in every commutative ring. -/
theorem commutator_map_intCast {d m : ℕ} {T : Tensor d d d R} (T' : Tensor d d d ℤ)
    (hT : ∀ a b c, T a b c = (T' a b c : R)) (B : Fin d → Matrix (Fin m) (Fin m) ℤ)
    (h : ∀ a b, ∑ c, T' a b c • B c = B a * B b - B b * B a) (a b : Fin d) :
    ∑ c, T a b c • (B c).map (Int.cast : ℤ → R) =
      (B a).map (Int.cast : ℤ → R) * (B b).map Int.cast -
        (B b).map (Int.cast : ℤ → R) * (B a).map Int.cast := by
  ext i j
  have hij := congrArg (Int.cast : ℤ → R) (congrFun (congrFun (h a b) i) j)
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, smul_eq_mul,
    Int.cast_sum, Int.cast_mul, Int.cast_sub] at hij
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, smul_eq_mul,
    Matrix.map_apply, hT]
  exact hij

/-- A family of matrices is linearly independent if each member has entry `1` at a position where
all other members vanish. -/
theorem linearIndependent_of_entries {d m : ℕ} (B : Fin d → Matrix (Fin m) (Fin m) R)
    (p : Fin d → Fin m × Fin m) (hp : ∀ a b, B a (p b).1 (p b).2 = if a = b then 1 else 0) :
    LinearIndependent R B := by
  rw [Fintype.linearIndependent_iff]
  intro g hg b
  have := congrFun (congrFun hg (p b).1) (p b).2
  simpa [Matrix.sum_apply, hp] using this

end StructureConstants

end MatrixAlgGroup

end OpenTanuki.AlgebraicGroups
