import OpenTanuki.GroupTheory.Coordinates.Linear
import Mathlib.RingTheory.FiniteType
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-! Affine matrix groups given by equations in the matrix entries and the inverse determinant.
Their points form subgroups over every coefficient algebra and have functorial coordinate
evaluation. -/

namespace OpenTanuki.AlgebraicGroups

open Matrix MvPolynomial
open GroupTheory.Coordinates

universe u v

namespace MatrixAlgGroup

/-- Row-major matrix entries followed by the inverse determinant. -/
def coordinates {n : ℕ} {S : Type*} [CommRing S] (g : GL (Fin n) S) : Fin (n * n + 1) → S :=
  Fin.lastCases (↑(g.det⁻¹) : S) (vecOfMatrix g.val)

@[simp] theorem coordinates_castSucc {n : ℕ} {S : Type*} [CommRing S] (g : GL (Fin n) S)
    (i : Fin (n * n)) : coordinates g i.castSucc = vecOfMatrix g.val i := Fin.lastCases_castSucc i

@[simp] theorem coordinates_last {n : ℕ} {S : Type*} [CommRing S] (g : GL (Fin n) S) :
    coordinates g (Fin.last (n * n)) = (↑(g.det⁻¹) : S) := Fin.lastCases_last

/-- The matrix coordinates commute with applying a coefficient homomorphism. -/
theorem coordinates_map {n : ℕ} {S T : Type*} [CommRing S] [CommRing T] (f : S →+* T)
    (g : GL (Fin n) S) : coordinates (GeneralLinearGroup.map f g) = f ∘ coordinates g := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [coordinates_last, Function.comp_apply, GeneralLinearGroup.map_det, ← map_inv,
      Units.coe_map]
    rfl
  · rw [Function.comp_apply, coordinates_castSucc, coordinates_castSucc]
    rfl

theorem coordinates_injective {n : ℕ} {S : Type*} [CommRing S] :
    Function.Injective (coordinates (n := n) (S := S)) := by
  intro g h he
  apply Units.ext
  ext i j
  simpa [vecOfMatrix] using congrFun he (finProdFinEquiv (i, j)).castSucc

/-- Evaluation of matrix variables over an algebra extends evaluation over the base ring. -/
theorem aeval_matrixVariables {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {n N : ℕ} (label : Fin (n * n) → Fin N) (x : Fin N → S) :
    (aeval x : MvPolynomial (Fin N) R →ₐ[R] S).mapMatrix (matrixVariables R label) =
      Matrix.of (fun i j => x (label (finProdFinEquiv (i, j)))) := by
  ext i j
  simp only [matrixVariables, AlgHom.mapMatrix_apply, Matrix.map_apply, Matrix.mvPolynomialX_apply,
    rename_X, Function.comp_apply, aeval_X, Matrix.of_apply]

@[simp] theorem aeval_matrixVariables_coordinates {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] {n : ℕ} (g : GL (Fin n) S) :
    (aeval (coordinates g) : MvPolynomial (Fin (n * n + 1)) R →ₐ[R] S).mapMatrix
      (matrixVariables R Fin.castSucc) = g.val := by
  rw [aeval_matrixVariables]
  ext i j
  simp only [Matrix.of_apply, coordinates_castSucc, vecOfMatrix, Equiv.symm_apply_apply]

/-- The defining equations of a matrix group evaluated on an invertible matrix. -/
def Satisfies {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] {n m : ℕ}
    (equations : Fin m → MvPolynomial (Fin (n * n + 1)) R) (g : GL (Fin n) S) : Prop :=
  ∀ i, aeval (coordinates g) (equations i) = 0

end MatrixAlgGroup

/-- A matrix group with finitely many polynomial equations and subgroup points in every
commutative coefficient algebra. -/
structure MatrixAlgGroup (R : Type u) (n : ℕ) [CommRing R] where
  /-- The number of equations in the matrix entries and the inverse determinant. -/
  equationCount : ℕ
  /-- The defining equations in the chosen coordinates. -/
  equations : Fin equationCount → MvPolynomial (Fin (n * n + 1)) R
  /-- Identity matrices satisfy the equations. -/
  one_mem {S : Type v} [CommRing S] [Algebra R S] :
    MatrixAlgGroup.Satisfies equations (1 : GL (Fin n) S)
  /-- Solutions are closed under multiplication. -/
  mul_mem {S : Type v} [CommRing S] [Algebra R S] {g h : GL (Fin n) S} :
    MatrixAlgGroup.Satisfies equations g → MatrixAlgGroup.Satisfies equations h →
      MatrixAlgGroup.Satisfies equations (g * h)
  /-- Solutions are closed under inversion. -/
  inv_mem {S : Type v} [CommRing S] [Algebra R S] {g : GL (Fin n) S} :
    MatrixAlgGroup.Satisfies equations g → MatrixAlgGroup.Satisfies equations g⁻¹

namespace MatrixAlgGroup

variable {R : Type u} [CommRing R] {n : ℕ} (G : MatrixAlgGroup.{u, v} R n)

/-- The subgroup of invertible matrices solving the equations over a coefficient algebra. -/
def points (S : Type v) [CommRing S] [Algebra R S] : Subgroup (GL (Fin n) S) where
  carrier := {g | Satisfies G.equations g}
  one_mem' := G.one_mem
  mul_mem' := G.mul_mem
  inv_mem' := G.inv_mem

theorem mem_points {S : Type v} [CommRing S] [Algebra R S] {g : GL (Fin n) S} :
    g ∈ G.points S ↔ Satisfies G.equations g := Iff.rfl

/-- Equations defining a given subgroup over every coefficient algebra define a matrix group. -/
def ofSubgroups {c : ℕ} (equations : Fin c → MvPolynomial (Fin (n * n + 1)) R)
    (H : ∀ (S : Type v) [CommRing S] [Algebra R S], Subgroup (GL (Fin n) S))
    (h : ∀ (S : Type v) [CommRing S] [Algebra R S] (g : GL (Fin n) S),
      Satisfies equations g ↔ g ∈ H S) : MatrixAlgGroup.{u, v} R n where
  equationCount := c
  equations := equations
  one_mem := by
    intro S _ _
    exact (h S 1).mpr (H S).one_mem
  mul_mem := by
    intro S _ _ g h' hg hh
    exact (h S (g * h')).mpr ((H S).mul_mem ((h S g).mp hg) ((h S h').mp hh))
  inv_mem := by
    intro S _ _ g hg
    exact (h S g⁻¹).mpr ((H S).inv_mem ((h S g).mp hg))

@[simp] theorem points_ofSubgroups {c : ℕ} (equations : Fin c → MvPolynomial (Fin (n * n + 1)) R)
    (H : ∀ (S : Type v) [CommRing S] [Algebra R S], Subgroup (GL (Fin n) S))
    (h : ∀ (S : Type v) [CommRing S] [Algebra R S] (g : GL (Fin n) S),
      Satisfies equations g ↔ g ∈ H S) (S : Type v) [CommRing S] [Algebra R S] :
    (ofSubgroups equations H h).points S = H S := Subgroup.ext (h S)

section Functoriality

variable {S T : Type v} [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]

theorem aeval_coordinates_map (f : S →ₐ[R] T) (g : GL (Fin n) S)
    (p : MvPolynomial (Fin (n * n + 1)) R) :
    aeval (coordinates (GeneralLinearGroup.map f.toRingHom g)) p = f (aeval (coordinates g) p) := by
  rw [coordinates_map]
  exact (MvPolynomial.comp_aeval_apply (coordinates g) f p).symm

/-- The defining equations are preserved by a homomorphism of coefficient algebras. -/
theorem map_mem_points (f : S →ₐ[R] T) {g : GL (Fin n) S} (hg : g ∈ G.points S) :
    GeneralLinearGroup.map f.toRingHom g ∈ G.points T := by
  intro i
  rw [aeval_coordinates_map, hg i, map_zero]

/-- An injective coefficient homomorphism also reflects the defining equations. -/
theorem map_mem_points_iff (f : S →ₐ[R] T) (hf : Function.Injective f) (g : GL (Fin n) S) :
    GeneralLinearGroup.map f.toRingHom g ∈ G.points T ↔ g ∈ G.points S := by
  refine ⟨fun hg i => hf ?_, G.map_mem_points f⟩
  rw [← aeval_coordinates_map, hg i, map_zero]

/-- Extension of coefficients on the points of a matrix group. -/
def pointMap (f : S →ₐ[R] T) : G.points S →* G.points T where
  toFun g := ⟨GeneralLinearGroup.map f.toRingHom g.val, G.map_mem_points f g.property⟩
  map_one' := Subtype.ext (map_one (GeneralLinearGroup.map f.toRingHom))
  map_mul' g h := Subtype.ext (map_mul (GeneralLinearGroup.map f.toRingHom) g.val h.val)

@[simp] theorem pointMap_id : G.pointMap (AlgHom.id R S) = MonoidHom.id (G.points S) := rfl

@[simp] theorem pointMap_comp {U : Type v} [CommRing U] [Algebra R U]
    (f : S →ₐ[R] T) (g : T →ₐ[R] U) :
    G.pointMap (g.comp f) = (G.pointMap g).comp (G.pointMap f) := rfl

end Functoriality

/-- The equation making the last coordinate the inverse determinant. -/
noncomputable def determinantEquation (R : Type*) [CommRing R] (n : ℕ) :
    MvPolynomial (Fin (n * n + 1)) R :=
  (matrixVariables (n := n) R Fin.castSucc).det * X (Fin.last (n * n)) - 1

@[simp] theorem aeval_determinantEquation {S : Type*} [CommRing S] [Algebra R S]
    (g : GL (Fin n) S) : aeval (coordinates g) (determinantEquation R n) = 0 := by
  rw [determinantEquation, map_sub, map_mul, map_one, AlgHom.map_det,
    aeval_matrixVariables_coordinates, aeval_X, coordinates_last]
  exact sub_eq_zero.mpr (g.det).val_inv

/-- The ideal generated by the defining equations and the inverse determinant equation. -/
noncomputable def equationsIdeal : Ideal (MvPolynomial (Fin (n * n + 1)) R) :=
  Ideal.span (insert (determinantEquation R n) (Set.range G.equations))

/-- The coordinate ring of a matrix group, with the determinant inverted. -/
abbrev coordinateRing := MvPolynomial (Fin (n * n + 1)) R ⧸ G.equationsIdeal

instance : Algebra.FiniteType R G.coordinateRing := by
  unfold coordinateRing
  infer_instance

/-- A point induces evaluation of the coordinate ring. -/
noncomputable def evalPoint {S : Type v} [CommRing S] [Algebra R S] (g : G.points S) :
    G.coordinateRing →ₐ[R] S :=
  Ideal.Quotient.liftₐ G.equationsIdeal (aeval (coordinates g.val)) fun p hp => by
    have hle : G.equationsIdeal ≤ RingHom.ker (aeval (coordinates g.val) :
        MvPolynomial (Fin (n * n + 1)) R →ₐ[R] S) := by
      apply Ideal.span_le.mpr
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact aeval_determinantEquation g.val
      · exact g.property i
    exact hle hp

end MatrixAlgGroup

end OpenTanuki.AlgebraicGroups
