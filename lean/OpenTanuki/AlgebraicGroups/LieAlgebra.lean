import OpenTanuki.AlgebraicGroups.Coordinates
import Mathlib.LinearAlgebra.Matrix.DualNumber
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Algebra.Lie.Subalgebra
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RepresentationTheory.Basic

/-! The Lie algebra of a matrix group. Over a coefficient algebra `S`, it consists of the matrices
`X` for which `1 + εX` is a point over the dual numbers `S[ε]`. It is a Lie subalgebra of the
square matrices with the commutator bracket, and the kernel of reduction from the points over
`S[ε]` to the points over `S` is isomorphic to its additive group. Membership is the vanishing of
the Jacobian of the defining equations at the identity on the entries of `X` followed by `-tr X`.
The points act on the Lie algebra by conjugation, which preserves brackets and has polynomial
coordinates in the entries and the inverse determinant, and rational coordinates in the entries. -/

namespace OpenTanuki.AlgebraicGroups

open Matrix MvPolynomial TrivSqZeroExt DualNumber GroupTheory.Coordinates
open StraightLine.Division

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

namespace MatrixAlgGroup

section DualMatrices

variable {S T : Type*} {n : ℕ}

private theorem map_mul_map [NonUnitalNonAssocSemiring S] [NonUnitalNonAssocSemiring T]
    (f g h : S →+ T) (hfg : ∀ a b, f a * g b = h (a * b)) (A B : Matrix (Fin n) (Fin n) S) :
    A.map f * B.map g = (A * B).map h := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.map_apply, map_sum, hfg]

private theorem map_mul_map_eq_zero [NonUnitalNonAssocSemiring S] [NonUnitalNonAssocSemiring T]
    (f g : S →+ T) (hfg : ∀ a b, f a * g b = 0) (A B : Matrix (Fin n) (Fin n) S) :
    A.map f * B.map g = 0 := by
  rw [map_mul_map f g 0 (fun a b => (hfg a b).trans (AddMonoidHom.zero_apply _).symm)]
  ext i j
  rfl

variable [CommRing S]

private theorem map_val {T : Type*} [CommRing T] (f : S →+* T) (g : GL (Fin n) S) :
    (GeneralLinearGroup.map f g).val = g.val.map f := rfl

/-- The matrix `1 + εX` over the dual numbers. -/
def tangentMatrix (X : Matrix (Fin n) (Fin n) S) : Matrix (Fin n) (Fin n) (DualNumber S) :=
  1 + X.map inr

theorem tangentMatrix_apply (X : Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    tangentMatrix X i j = inl ((1 : Matrix (Fin n) (Fin n) S) i j) + inr (X i j) := by
  simp only [tangentMatrix, Matrix.add_apply, Matrix.map_apply, Matrix.one_apply]
  split_ifs <;> simp only [inl_one, inl_zero]

private theorem map_inr_add (X Y : Matrix (Fin n) (Fin n) S) :
    (X + Y).map (inr : S → DualNumber S) = X.map inr + Y.map inr :=
  Matrix.map_add _ (fun a b => inr_add S a b) X Y

/-- Products of two infinitesimal matrices vanish over the dual numbers. -/
theorem map_inr_mul_map_inr (X Y : Matrix (Fin n) (Fin n) S) :
    X.map (inr : S → DualNumber S) * Y.map inr = 0 :=
  map_mul_map_eq_zero (inrHom S S).toAddMonoidHom (inrHom S S).toAddMonoidHom
    (fun a b => inr_mul_inr S a b) X Y

theorem tangentMatrix_mul (X Y : Matrix (Fin n) (Fin n) S) :
    tangentMatrix X * tangentMatrix Y = tangentMatrix (X + Y) := by
  simp only [tangentMatrix, add_mul, mul_add, one_mul, mul_one, map_inr_mul_map_inr, add_zero,
    map_inr_add, add_assoc]

/-- The invertible matrix `1 + εX`, with inverse `1 - εX`. -/
def tangentUnit (X : Matrix (Fin n) (Fin n) S) : GL (Fin n) (DualNumber S) where
  val := tangentMatrix X
  inv := tangentMatrix (-X)
  val_inv := by rw [tangentMatrix_mul, add_neg_cancel, tangentMatrix, Matrix.map_zero _ rfl,
    add_zero]
  inv_val := by rw [tangentMatrix_mul, neg_add_cancel, tangentMatrix, Matrix.map_zero _ rfl,
    add_zero]

@[simp] theorem tangentUnit_val (X : Matrix (Fin n) (Fin n) S) :
    (tangentUnit X).val = tangentMatrix X := rfl

theorem tangentUnit_mul (X Y : Matrix (Fin n) (Fin n) S) :
    tangentUnit X * tangentUnit Y = tangentUnit (X + Y) :=
  Units.ext (tangentMatrix_mul X Y)

theorem tangentUnit_zero : tangentUnit (0 : Matrix (Fin n) (Fin n) S) = 1 := by
  apply Units.ext
  change 1 + (0 : Matrix (Fin n) (Fin n) S).map inr = 1
  rw [Matrix.map_zero _ rfl, add_zero]

theorem tangentUnit_inv (X : Matrix (Fin n) (Fin n) S) : (tangentUnit X)⁻¹ = tangentUnit (-X) :=
  inv_eq_of_mul_eq_one_right (by rw [tangentUnit_mul, add_neg_cancel, tangentUnit_zero])

theorem tangentUnit_injective : Function.Injective (tangentUnit (S := S) (n := n)) := by
  intro X Y h
  ext i j
  have := congrArg (fun g : GL (Fin n) (DualNumber S) => (g.val i j).snd) h
  simpa only [tangentUnit_val, tangentMatrix_apply, snd_add, snd_inl, snd_inr, zero_add] using this

/-- An invertible matrix over the dual numbers whose constant part is the identity is `1 + εX` for
its infinitesimal part `X`. -/
theorem eq_tangentUnit {g : GL (Fin n) (DualNumber S)}
    (hg : g.val.map fst = 1) : g = tangentUnit (g.val.map snd) := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  rw [tangentUnit_val, tangentMatrix_apply, ← hg]
  exact (inl_fst_add_inr_snd_eq (g.val i j)).symm

/-- The image of `1 + εX` under a ring homomorphism of the dual numbers. -/
theorem map_tangentMatrix {T : Type*} [CommRing T] (f : DualNumber S →+* T)
    (X : Matrix (Fin n) (Fin n) S) :
    (tangentMatrix X).map f = 1 + X.map (fun x => f (inr x)) := by
  ext i j
  simp only [Matrix.map_apply, tangentMatrix_apply, map_add, Matrix.add_apply, Matrix.one_apply]
  split_ifs <;> simp only [inl_one, inl_zero, map_one, map_zero]

/-- The determinant of `1 + εX` is `1 + ε tr X`. -/
theorem det_tangentMatrix (X : Matrix (Fin n) (Fin n) S) :
    (tangentMatrix X).det = 1 + inr X.trace := by
  have hX : X.map (inr : S → DualNumber S) = (ε : DualNumber S) • X.map inl := by
    refine Matrix.ext fun i j => ?_
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, eps, inr_mul_inl, op_smul_eq_mul,
      one_mul]
  have htr : (X.map (inl : S → DualNumber S)).trace = inl X.trace :=
    (AddMonoidHom.map_trace (inlHom S S) X).symm
  rw [tangentMatrix, hX, det_one_add_smul, htr, eps_pow_two, mul_zero, add_zero, eps, inl_mul_inr,
    smul_eq_mul, mul_one]

/-- A constant matrix times an infinitesimal matrix is the infinitesimal product. -/
theorem map_inl_mul_map_inr (A X : Matrix (Fin n) (Fin n) S) :
    A.map (inl : S → DualNumber S) * X.map inr = (A * X).map inr :=
  map_mul_map (inlHom S S).toAddMonoidHom (inrHom S S).toAddMonoidHom (inrHom S S).toAddMonoidHom
    (fun a b => by
      simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, inlHom_apply,
        LinearMap.toAddMonoidHom_coe, inrHom_apply, inl_mul_inr, smul_eq_mul]) A X

/-- An infinitesimal matrix times a constant matrix is the infinitesimal product. -/
theorem map_inr_mul_map_inl (X A : Matrix (Fin n) (Fin n) S) :
    X.map (inr : S → DualNumber S) * A.map inl = (X * A).map inr :=
  map_mul_map (inrHom S S).toAddMonoidHom (inlHom S S).toAddMonoidHom (inrHom S S).toAddMonoidHom
    (fun a b => by
      simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, inlHom_apply,
        LinearMap.toAddMonoidHom_coe, inrHom_apply, inr_mul_inl, op_smul_eq_mul]) X A

/-- Constant matrices multiply as over the coefficients. -/
theorem map_inl_mul_map_inl (A B : Matrix (Fin n) (Fin n) S) :
    A.map (inl : S → DualNumber S) * B.map inl = (A * B).map inl :=
  map_mul_map (inlHom S S).toAddMonoidHom (inlHom S S).toAddMonoidHom (inlHom S S).toAddMonoidHom
    (fun a b => by
      simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, inlHom_apply,
        ← inl_mul]) A B

end DualMatrices

section Taylor

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- A polynomial evaluated at `a + εb` is its value at `a` plus `ε` times the derivative at `a`
in the direction `b`. -/
theorem aeval_dualNumber {N : ℕ} (a b : Fin N → S) (p : MvPolynomial (Fin N) R) :
    aeval (fun i => inl (a i) + inr (b i) : Fin N → DualNumber S) p =
      inl (aeval a p) + inr (∑ i, b i * aeval a (pderiv i p)) := by
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [aeval_C, pderiv_C, map_zero, mul_zero, Finset.sum_const_zero, inr_zero, add_zero]
    rfl
  | add p q hp hq =>
    simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib, inl_add, inr_add]
    abel
  | mul_X p k hp =>
    have hd : ∀ i, aeval a (pderiv i (p * X k)) =
        aeval a (pderiv i p) * a k + if k = i then aeval a p else 0 := by
      intro i
      rw [pderiv_mul, map_add, map_mul, map_mul, aeval_X]
      by_cases h : k = i
      · subst h
        simp only [pderiv_X_self, map_one, mul_one, ite_true]
      · simp only [pderiv_X_of_ne h, map_zero, mul_zero, h, ite_false]
    have hs : ∑ i, b i * aeval a (pderiv i (p * X k)) =
        (∑ i, b i * aeval a (pderiv i p)) * a k + b k * aeval a p := by
      simp only [hd, mul_add, Finset.sum_add_distrib, Finset.sum_mul, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_assoc]
    rw [map_mul, aeval_X, hp, hs, map_mul, aeval_X]
    ext
    · simp only [fst_mul, fst_add, fst_inl, fst_inr, add_zero]
    · simp only [DualNumber.snd_mul, fst_add, snd_add, fst_inl, fst_inr, snd_inl, snd_inr, add_zero,
        zero_add]
      ring

end Taylor

section Helpers

variable (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]

/-- The map `S[ε] → S[ε]` sending `ε` to `c ε`. -/
private noncomputable def epsScale (c : S) : DualNumber S →ₐ[R] DualNumber S :=
  DualNumber.lift ⟨(inlAlgHom R S S, inr c), inr_mul_inr S c c, fun _ => Commute.all _ _⟩

private theorem epsScale_inr (c x : S) : epsScale R S c (inr x) = inr (c * x) := by
  rw [epsScale, DualNumber.lift_apply_apply]
  simp only [fst_inr, snd_inr, map_zero, inlAlgHom_apply, zero_add, inl_mul_inr, smul_eq_mul,
    mul_comm]

/-- The map `S[ε] → S[ε][η]` keeping `ε`. -/
private noncomputable abbrev innerIncl : DualNumber S →ₐ[R] DualNumber (DualNumber S) :=
  inlAlgHom R (DualNumber S) (DualNumber S)

private noncomputable def baseIncl : S →ₐ[R] DualNumber (DualNumber S) :=
  (inlAlgHom R (DualNumber S) (DualNumber S)).comp (inlAlgHom R S S)

/-- The map `S[ε] → S[ε][η]` sending `ε` to `η`. -/
private noncomputable def outerIncl : DualNumber S →ₐ[R] DualNumber (DualNumber S) :=
  DualNumber.lift ⟨(baseIncl R S, ε), eps_mul_eps, fun _ =>
    Commute.all (S := DualNumber (DualNumber S)) _ _⟩

/-- The map `S[δ] → S[ε][η]` sending `δ` to `εη`. -/
private noncomputable def productIncl : DualNumber S →ₐ[R] DualNumber (DualNumber S) :=
  DualNumber.lift ⟨(baseIncl R S, inr ε), inr_mul_inr _ _ _, fun _ =>
    Commute.all (S := DualNumber (DualNumber S)) _ _⟩

private theorem outerIncl_inr (x : S) : outerIncl R S (inr x) = inr (inl x) := by
  rw [outerIncl, DualNumber.lift_apply_apply]
  simp only [fst_inr, snd_inr, map_zero, baseIncl, AlgHom.comp_apply, inlAlgHom_apply, zero_add,
    eps, inl_mul_inr, smul_eq_mul, mul_one]

private theorem productIncl_apply (x : DualNumber S) :
    productIncl R S x = inl (inl x.fst) + inr (inr x.snd) := by
  rw [productIncl, DualNumber.lift_apply_apply]
  simp only [baseIncl, AlgHom.comp_apply, inlAlgHom_apply, inl_mul_inr, smul_eq_mul, eps,
    inl_mul_inr, smul_eq_mul, mul_one]

private theorem productIncl_injective : Function.Injective (productIncl R S) := by
  intro x y h
  rw [productIncl_apply, productIncl_apply] at h
  have h1 := congrArg (fun z : DualNumber (DualNumber S) => z.fst.fst) h
  have h2 := congrArg (fun z : DualNumber (DualNumber S) => z.snd.snd) h
  simp only [fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add] at h1 h2
  exact TrivSqZeroExt.ext h1 h2

private theorem commutator_expansion {A : Type*} [Ring A] (a b : A) (ha : a * a = 0)
    (hb : b * b = 0) (haba : a * b * a = 0) (hbab : b * a * b = 0) :
    (1 + a) * (1 + b) * (1 + -a) * (1 + -b) = 1 + (a * b - b * a) := by
  have ha' : ∀ x, a * (a * x) = 0 := fun x => by rw [← mul_assoc, ha, zero_mul]
  have hb' : ∀ x, b * (b * x) = 0 := fun x => by rw [← mul_assoc, hb, zero_mul]
  have haba' : ∀ x, a * (b * (a * x)) = 0 := fun x => by
    rw [← mul_assoc, ← mul_assoc, haba, zero_mul]
  have hbab' : ∀ x, b * (a * (b * x)) = 0 := fun x => by
    rw [← mul_assoc, ← mul_assoc, hbab, zero_mul]
  have haba'' : a * (b * a) = 0 := by rw [← mul_assoc, haba]
  have hbab'' : b * (a * b) = 0 := by rw [← mul_assoc, hbab]
  simp only [add_mul, mul_add, one_mul, mul_one, mul_neg, neg_mul, mul_assoc, ha, hb, haba'',
    hbab'', add_zero, mul_zero]
  abel

end Helpers

variable {R : Type u} [CommRing R] {n : ℕ} (G : MatrixAlgGroup.{u, v} R n)
variable (S : Type v) [CommRing S] [Algebra R S]

section LieAlgebra

/-- The Lie algebra of a matrix group over a coefficient algebra `S`: the matrices `X` for which
`1 + εX` is a point over the dual numbers `S[ε]`, with the commutator bracket. -/
noncomputable def lieAlgebra : LieSubalgebra S (Matrix (Fin n) (Fin n) S) where
  carrier := {X | tangentUnit X ∈ G.points (DualNumber S)}
  add_mem' {X Y} hX hY := by
    change tangentUnit (X + Y) ∈ G.points (DualNumber S)
    rw [← tangentUnit_mul]
    exact (G.points (DualNumber S)).mul_mem hX hY
  zero_mem' := by
    change tangentUnit 0 ∈ G.points (DualNumber S)
    rw [tangentUnit_zero]
    exact (G.points (DualNumber S)).one_mem
  smul_mem' c X hX := by
    change tangentUnit (c • X) ∈ G.points (DualNumber S)
    have h := G.map_mem_points (epsScale R S c) hX
    convert h using 1
    apply Units.ext
    change tangentMatrix (c • X) = (tangentMatrix X).map (epsScale R S c).toRingHom
    rw [map_tangentMatrix, tangentMatrix]
    refine congrArg (1 + ·) (Matrix.ext fun i j => ?_)
    simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, epsScale_inr]
  lie_mem' {X Y} hX hY := by
    change tangentUnit (X * Y - Y * X) ∈ G.points (DualNumber S)
    rw [← G.map_mem_points_iff (S := DualNumber S) (T := DualNumber (DualNumber S))
      (productIncl R S) (productIncl_injective R S)]
    have hA := G.map_mem_points (S := DualNumber S) (T := DualNumber (DualNumber S))
      (innerIncl R S) hX
    have hB := G.map_mem_points (S := DualNumber S) (T := DualNumber (DualNumber S))
      (outerIncl R S) hY
    have hC := (G.points _).mul_mem ((G.points _).mul_mem ((G.points _).mul_mem hA hB)
      ((G.points _).inv_mem hA)) ((G.points _).inv_mem hB)
    convert hC using 1
    apply Units.ext
    simp only [Units.val_mul, ← map_inv, tangentUnit_inv, map_val, tangentUnit_val,
      map_tangentMatrix]
    let fa : S →+ DualNumber (DualNumber S) :=
      (inlHom (DualNumber S) (DualNumber S)).toAddMonoidHom.comp (inrHom S S).toAddMonoidHom
    let fb : S →+ DualNumber (DualNumber S) :=
      (inrHom (DualNumber S) (DualNumber S)).toAddMonoidHom.comp (inlHom S S).toAddMonoidHom
    let fc : S →+ DualNumber (DualNumber S) :=
      (inrHom (DualNumber S) (DualNumber S)).toAddMonoidHom.comp (inrHom S S).toAddMonoidHom
    have ea : ∀ Z : Matrix (Fin n) (Fin n) S,
        Z.map (fun x => (innerIncl R S).toRingHom (inr x)) = Z.map fa := fun _ => rfl
    have eb : ∀ Z : Matrix (Fin n) (Fin n) S,
        Z.map (fun x => (outerIncl R S).toRingHom (inr x)) = Z.map fb := fun Z =>
      Matrix.ext fun i j => outerIncl_inr R S (Z i j)
    have ec : ∀ Z : Matrix (Fin n) (Fin n) S,
        Z.map (fun x => (productIncl R S).toRingHom (inr x)) = Z.map fc := fun Z =>
      Matrix.ext fun i j => by
        change productIncl R S (inr (Z i j)) = inr (inr (Z i j))
        rw [productIncl_apply, fst_inr, snd_inr, inl_zero, inl_zero, zero_add]
    have hneg : ∀ (f : S →+ DualNumber (DualNumber S)) (Z : Matrix (Fin n) (Fin n) S),
        (-Z).map f = -Z.map f := fun f Z => Matrix.map_neg _ (map_neg f) Z
    rw [ea, ea, eb, eb, ec, hneg, hneg]
    have hab : X.map fa * Y.map fb = (X * Y).map fc :=
      map_mul_map fa fb fc (fun x y => by
        simp only [fa, fb, fc, AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
          AddMonoidHom.coe_ofClass, LinearMap.toAddMonoidHom_coe, inlHom_apply, inrHom_apply,
          inl_mul_inr, smul_eq_mul, inr_mul_inl, op_smul_eq_mul]) X Y
    have hba : Y.map fb * X.map fa = (Y * X).map fc :=
      map_mul_map fb fa fc (fun y x => by
        simp only [fa, fb, fc, AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
          AddMonoidHom.coe_ofClass, LinearMap.toAddMonoidHom_coe, inlHom_apply, inrHom_apply,
          inr_mul_inl, op_smul_eq_mul, inl_mul_inr, smul_eq_mul]) Y X
    have haa : X.map fa * X.map fa = 0 :=
      map_mul_map_eq_zero fa fa (fun x y => by
        simp only [fa, AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
          AddMonoidHom.coe_ofClass, LinearMap.toAddMonoidHom_coe, inlHom_apply, inrHom_apply,
          ← inl_mul, inr_mul_inr, inl_zero]) X X
    have hbb : Y.map fb * Y.map fb = 0 :=
      map_mul_map_eq_zero fb fb (fun y y' => by
        simp only [fb, AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
          inrHom_apply, inr_mul_inr]) Y Y
    have hcx : ∀ Z : Matrix (Fin n) (Fin n) S, Z.map fc * X.map fa = 0 := fun Z =>
      map_mul_map_eq_zero fc fa (fun z x => by
        simp only [fa, fc, AddMonoidHom.coe_comp, Function.comp_apply, RingHom.toAddMonoidHom_eq_coe,
          AddMonoidHom.coe_ofClass, LinearMap.toAddMonoidHom_coe, inlHom_apply, inrHom_apply,
          inr_mul_inl, op_smul_eq_mul, inr_mul_inr, inr_zero]) Z X
    have hcy : ∀ Z : Matrix (Fin n) (Fin n) S, Z.map fc * Y.map fb = 0 := fun Z =>
      map_mul_map_eq_zero fc fb (fun z y => by
        simp only [fb, fc, AddMonoidHom.coe_comp, Function.comp_apply, LinearMap.toAddMonoidHom_coe,
          inrHom_apply, inr_mul_inr]) Z Y
    rw [commutator_expansion _ _ haa hbb (by rw [hab, hcx]) (by rw [hba, hcy]), hab, hba,
      ← Matrix.map_sub _ (map_sub fc)]

theorem mem_lieAlgebra {X : Matrix (Fin n) (Fin n) S} :
    X ∈ G.lieAlgebra S ↔ tangentUnit X ∈ G.points (DualNumber S) := Iff.rfl

/-- The bracket of the Lie algebra is the commutator of matrices. -/
theorem lieAlgebra_lie_coe (X Y : G.lieAlgebra S) :
    ((⁅X, Y⁆ : G.lieAlgebra S) : Matrix (Fin n) (Fin n) S) =
      (X : Matrix (Fin n) (Fin n) S) * Y - Y * X := rfl

end LieAlgebra

section Kernel

/-- The kernel of reduction from the points over the dual numbers to the points over `S`. -/
noncomputable def firstOrderKernel : Subgroup (G.points (DualNumber S)) :=
  (G.pointMap (fstHom R S S)).ker

theorem mem_firstOrderKernel {g : G.points (DualNumber S)} :
    g ∈ G.firstOrderKernel S ↔ g.val.val.map fst = 1 := by
  rw [firstOrderKernel, MonoidHom.mem_ker]
  constructor
  · intro h
    exact congrArg (fun x : G.points S => x.val.val) h
  · intro h
    exact Subtype.ext (Units.ext h)

private theorem fst_tangentMatrix (X : Matrix (Fin n) (Fin n) S) :
    (tangentMatrix X).map fst = 1 := by
  ext i j
  simp only [Matrix.map_apply, tangentMatrix_apply, fst_add, fst_inl, fst_inr, add_zero]

private theorem snd_tangentMatrix (X : Matrix (Fin n) (Fin n) S) :
    (tangentMatrix X).map snd = X := by
  ext i j
  simp only [Matrix.map_apply, tangentMatrix_apply, snd_add, snd_inl, snd_inr, zero_add]

/-- The kernel of reduction modulo `ε` is isomorphic to the additive group of the Lie algebra, by
`1 + εX ↦ X`. -/
noncomputable def firstOrderKernelEquiv :
    G.firstOrderKernel S ≃* Multiplicative (G.lieAlgebra S) where
  toFun g := Multiplicative.ofAdd ⟨g.val.val.val.map snd, by
    change tangentUnit _ ∈ G.points (DualNumber S)
    rw [← eq_tangentUnit ((G.mem_firstOrderKernel S).mp g.property)]
    exact g.val.property⟩
  invFun X := ⟨⟨tangentUnit X.toAdd.val, X.toAdd.property⟩,
    (G.mem_firstOrderKernel S).mpr (fst_tangentMatrix S _)⟩
  left_inv g := by
    apply Subtype.ext
    apply Subtype.ext
    exact (eq_tangentUnit ((G.mem_firstOrderKernel S).mp g.property)).symm
  right_inv X := by
    change Multiplicative.ofAdd ⟨(tangentMatrix X.toAdd.val).map snd, _⟩ = X
    simp only [snd_tangentMatrix]
    rfl
  map_mul' g h := by
    apply Multiplicative.toAdd.injective
    apply Subtype.ext
    change (g.val.val.val * h.val.val.val).map snd = g.val.val.val.map snd + h.val.val.val.map snd
    rw [congrArg Units.val (eq_tangentUnit ((G.mem_firstOrderKernel S).mp g.property)),
      congrArg Units.val (eq_tangentUnit ((G.mem_firstOrderKernel S).mp h.property)),
      tangentUnit_val, tangentUnit_val, tangentMatrix_mul, snd_tangentMatrix, snd_tangentMatrix,
      snd_tangentMatrix]

@[simp] theorem firstOrderKernelEquiv_symm_apply (X : Multiplicative (G.lieAlgebra S)) :
    (((G.firstOrderKernelEquiv S).symm X : G.firstOrderKernel S) : G.points (DualNumber S)).val =
      tangentUnit X.toAdd.val := rfl

end Kernel

section Jacobian

/-- The tangent coordinates of a matrix `X`: its row-major entries followed by `-tr X`, the
coefficient of `ε` in the inverse determinant of `1 + εX`. -/
def tangentCoordinates {S : Type*} [CommRing S] (X : Matrix (Fin n) (Fin n) S) :
    Fin (n * n + 1) → S :=
  Fin.lastCases (-X.trace) (vecOfMatrix X)

@[simp] theorem tangentCoordinates_castSucc {S : Type*} [CommRing S] (X : Matrix (Fin n) (Fin n) S)
    (k : Fin (n * n)) : tangentCoordinates X k.castSucc = vecOfMatrix X k :=
  Fin.lastCases_castSucc k

@[simp] theorem tangentCoordinates_last {S : Type*} [CommRing S] (X : Matrix (Fin n) (Fin n) S) :
    tangentCoordinates X (Fin.last (n * n)) = -X.trace :=
  Fin.lastCases_last

theorem coordinates_tangentUnit {S : Type*} [CommRing S] (X : Matrix (Fin n) (Fin n) S) :
    coordinates (S := DualNumber S) (tangentUnit X) =
      fun k => inl (coordinates (1 : GL (Fin n) S) k) + inr (tangentCoordinates X k) := by
  have hdet : ((tangentUnit X).det : DualNumber S) = 1 + inr X.trace := by
    change (tangentMatrix X).det = _
    exact det_tangentMatrix X
  have hinv : (((tangentUnit X).det⁻¹ : (DualNumber S)ˣ) : DualNumber S) =
      1 + inr (-X.trace) := by
    refine Units.inv_eq_of_mul_eq_one_right ?_
    rw [hdet, add_mul, one_mul, mul_add, mul_one, inr_mul_inr, add_zero, inr_neg]
    abel
  funext k
  induction k using Fin.lastCases with
  | last =>
    simp only [coordinates_last, hinv, map_one, inv_one, Units.val_one, inl_one, tangentCoordinates,
      Fin.lastCases_last]
  | cast j =>
    simp only [coordinates_castSucc, tangentCoordinates, Fin.lastCases_castSucc, vecOfMatrix,
      tangentUnit_val, tangentMatrix_apply, Units.val_one]

/-- The Jacobian matrix of the defining equations at the identity, with one row per equation and
one column per coordinate. -/
noncomputable def jacobian : Matrix (Fin G.equationCount) (Fin (n * n + 1)) R :=
  fun i k => eval (coordinates (1 : GL (Fin n) R)) (pderiv k (G.equations i))

private theorem coordinates_one_algebraMap :
    coordinates (1 : GL (Fin n) S) = algebraMap R S ∘ coordinates (1 : GL (Fin n) R) := by
  rw [← coordinates_map (algebraMap R S) 1, map_one]

/-- A matrix lies in the Lie algebra exactly when the Jacobian of the defining equations at the
identity annihilates its tangent coordinates. -/
theorem mem_lieAlgebra_iff_jacobian {X : Matrix (Fin n) (Fin n) S} :
    X ∈ G.lieAlgebra S ↔ G.jacobian.map (algebraMap R S) *ᵥ tangentCoordinates X = 0 := by
  have hc : ∀ p : MvPolynomial (Fin (n * n + 1)) R,
      aeval (coordinates (1 : GL (Fin n) S)) p =
        algebraMap R S (eval (coordinates (1 : GL (Fin n) R)) p) := fun p => by
    rw [coordinates_one_algebraMap (R := R), aeval_algebraMap_apply, aeval_eq_eval]
  rw [mem_lieAlgebra, mem_points]
  unfold Satisfies
  rw [_root_.funext_iff]
  refine forall_congr' fun i => ?_
  rw [coordinates_tangentUnit, aeval_dualNumber, G.one_mem i, inl_zero, zero_add, Matrix.mulVec,
    dotProduct]
  simp only [Matrix.map_apply, Pi.zero_apply, jacobian, hc, mul_comm (tangentCoordinates X _)]
  exact ⟨fun h => inr_injective (h.trans (inr_zero S).symm), fun h => by rw [h, inr_zero]⟩

end Jacobian

section Functoriality

variable {S}
variable {T : Type v} [CommRing T] [Algebra R T]

/-- The dual numbers over `S` map to those over `T` coefficientwise. -/
private noncomputable def dualMap (f : S →ₐ[R] T) : DualNumber S →ₐ[R] DualNumber T :=
  DualNumber.lift ⟨((inlAlgHom R T T).comp f, ε), eps_mul_eps, fun _ => Commute.all _ _⟩

private theorem dualMap_apply (f : S →ₐ[R] T) (x : DualNumber S) :
    dualMap f x = inl (f x.fst) + inr (f x.snd) := by
  rw [dualMap, DualNumber.lift_apply_apply]
  simp only [AlgHom.comp_apply, inlAlgHom_apply, eps, inl_mul_inr, smul_eq_mul, mul_one]

private theorem map_tangentUnit (f : S →ₐ[R] T) (X : Matrix (Fin n) (Fin n) S) :
    GeneralLinearGroup.map (dualMap f).toRingHom (tangentUnit X) = tangentUnit (X.map f) := by
  apply Units.ext
  refine Matrix.ext fun i j => ?_
  rw [GeneralLinearGroup.map_apply, tangentUnit_val, tangentUnit_val, tangentMatrix_apply,
    tangentMatrix_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, dualMap_apply,
    dualMap_apply, Matrix.map_apply, Matrix.one_apply, Matrix.one_apply]
  simp only [fst_inl, snd_inl, fst_inr, snd_inr, map_zero, inl_zero, inr_zero, add_zero, zero_add]
  split_ifs <;> simp only [map_one, map_zero]

/-- A homomorphism of coefficient algebras maps the Lie algebra into the Lie algebra. -/
theorem map_mem_lieAlgebra (f : S →ₐ[R] T) {X : Matrix (Fin n) (Fin n) S}
    (hX : X ∈ G.lieAlgebra S) : X.map f ∈ G.lieAlgebra T := by
  rw [mem_lieAlgebra, ← map_tangentUnit]
  exact G.map_mem_points (dualMap f) hX

/-- An injective homomorphism of coefficient algebras also reflects membership in the Lie
algebra. -/
theorem map_mem_lieAlgebra_iff (f : S →ₐ[R] T) (hf : Function.Injective f)
    (X : Matrix (Fin n) (Fin n) S) : X.map f ∈ G.lieAlgebra T ↔ X ∈ G.lieAlgebra S := by
  rw [mem_lieAlgebra, mem_lieAlgebra, ← map_tangentUnit]
  refine G.map_mem_points_iff (dualMap f) (fun x y h => ?_) _
  rw [dualMap_apply, dualMap_apply] at h
  have h1 := congrArg fst h
  have h2 := congrArg snd h
  simp only [fst_add, fst_inl, fst_inr, add_zero, snd_add, snd_inl, snd_inr, zero_add] at h1 h2
  exact TrivSqZeroExt.ext (hf h1) (hf h2)

/-- Inclusion of points over every coefficient algebra gives inclusion of Lie algebras. -/
theorem lieAlgebra_mono {H : MatrixAlgGroup.{u, v} R n}
    (h : ∀ (S : Type v) [CommRing S] [Algebra R S], G.points S ≤ H.points S) :
    G.lieAlgebra S ≤ H.lieAlgebra S :=
  fun _ hX => h (DualNumber S) hX

/-- The Lie algebra of a matrix group given by subgroups consists of the matrices `X` for which
`1 + εX` lies in the subgroup over the dual numbers. -/
theorem mem_lieAlgebra_ofSubgroups {c : ℕ} (equations : Fin c → MvPolynomial (Fin (n * n + 1)) R)
    (H : ∀ (S : Type v) [CommRing S] [Algebra R S], Subgroup (GL (Fin n) S))
    (h : ∀ (S : Type v) [CommRing S] [Algebra R S] (g : GL (Fin n) S),
      Satisfies equations g ↔ g ∈ H S) (X : Matrix (Fin n) (Fin n) S) :
    X ∈ (ofSubgroups equations H h).lieAlgebra S ↔ tangentUnit X ∈ H (DualNumber S) := by
  rw [mem_lieAlgebra, points_ofSubgroups]

end Functoriality

section Adjoint

variable {S}

/-- Conjugation by a point maps the Lie algebra to itself. -/
theorem conj_mem_lieAlgebra (g : G.points S) {X : Matrix (Fin n) (Fin n) S}
    (hX : X ∈ G.lieAlgebra S) : g.val.val * X * (g⁻¹).val.val ∈ G.lieAlgebra S := by
  let ι : S →ₐ[R] DualNumber S := inlAlgHom R S S
  have hg := G.map_mem_points (S := S) (T := DualNumber S) ι g.property
  have hc := (G.points _).mul_mem ((G.points _).mul_mem hg hX) ((G.points _).inv_mem hg)
  rw [mem_lieAlgebra]
  suffices heq : GeneralLinearGroup.map ι.toRingHom g.val * tangentUnit X *
      (GeneralLinearGroup.map ι.toRingHom g.val)⁻¹ = tangentUnit (g.val.val * X * (g⁻¹).val.val) by
    rw [← heq]
    exact hc
  apply Units.ext
  have h1 : g.val.val * (g⁻¹).val.val = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, mul_inv_cancel, OneMemClass.coe_one, Units.val_one]
  have hmul : g.val.val.map (inl : S → DualNumber S) * (g⁻¹).val.val.map inl = 1 := by
    rw [map_inl_mul_map_inl, h1]
    exact Matrix.map_one _ (by simp only [inl_zero]) (by simp only [inl_one])
  simp only [Units.val_mul, ← map_inv, map_val, tangentUnit_val, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe, tangentMatrix]
  have hι : (ι : S → DualNumber S) = inl := rfl
  rw [hι, ← Subgroup.coe_inv, mul_add, mul_one, add_mul, hmul, map_inl_mul_map_inr,
    map_inr_mul_map_inl]

/-- The adjoint representation of the points on the Lie algebra, `Ad(g) X := g X g⁻¹`. -/
noncomputable def adjoint : Representation S (G.points S) (G.lieAlgebra S) where
  toFun g :=
    { toFun := fun X => ⟨g.val.val * X.val * (g⁻¹).val.val, G.conj_mem_lieAlgebra g X.property⟩
      map_add' := fun X Y => Subtype.ext (by
        change g.val.val * (X.val + Y.val) * (g⁻¹).val.val =
          g.val.val * X.val * (g⁻¹).val.val + g.val.val * Y.val * (g⁻¹).val.val
        rw [mul_add, add_mul])
      map_smul' := fun c X => Subtype.ext (by
        change g.val.val * (c • X.val) * (g⁻¹).val.val = c • (g.val.val * X.val * (g⁻¹).val.val)
        rw [Matrix.mul_smul, Matrix.smul_mul]) }
  map_one' := by
    ext X : 2
    change (1 : G.points S).val.val * X.val * (1⁻¹ : G.points S).val.val = X.val
    rw [inv_one, OneMemClass.coe_one, Units.val_one, one_mul, mul_one]
  map_mul' g h := by
    ext X : 2
    change (g * h).val.val * X.val * ((g * h)⁻¹).val.val =
      g.val.val * (h.val.val * X.val * (h⁻¹).val.val) * (g⁻¹).val.val
    rw [_root_.mul_inv_rev]
    simp only [Subgroup.coe_mul, Units.val_mul, Matrix.mul_assoc]

/-- The adjoint action is conjugation of matrices. -/
@[simp] theorem adjoint_apply_coe (g : G.points S) (X : G.lieAlgebra S) :
    ((G.adjoint g X : G.lieAlgebra S) : Matrix (Fin n) (Fin n) S) =
      g.val.val * X.val * (g⁻¹).val.val := rfl

/-- The adjoint action preserves the Lie bracket. -/
theorem adjoint_lie (g : G.points S) (X Y : G.lieAlgebra S) :
    G.adjoint g ⁅X, Y⁆ = ⁅G.adjoint g X, G.adjoint g Y⁆ := by
  apply Subtype.ext
  change g.val.val * (X.val * Y.val - Y.val * X.val) * (g⁻¹).val.val =
    (g.val.val * X.val * (g⁻¹).val.val) * (g.val.val * Y.val * (g⁻¹).val.val) -
      (g.val.val * Y.val * (g⁻¹).val.val) * (g.val.val * X.val * (g⁻¹).val.val)
  have hinv : (g⁻¹).val.val * g.val.val = 1 := by
    rw [← Units.val_mul, ← Subgroup.coe_mul, inv_mul_cancel, OneMemClass.coe_one, Units.val_one]
  have key : ∀ A B : Matrix (Fin n) (Fin n) S, (g.val.val * A * (g⁻¹).val.val) *
      (g.val.val * B * (g⁻¹).val.val) = g.val.val * (A * B) * (g⁻¹).val.val := fun A B => by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (g⁻¹).val.val, hinv, Matrix.one_mul]
  rw [key, key, mul_sub, sub_mul]

/-- The adjoint action in coordinates: the polynomials `adjointPoly` in the determinant-inverse
coordinates of the point and the entries of the Lie algebra element. -/
theorem aeval_adjointPoly_adjoint (g : G.points S) (X : G.lieAlgebra S) (i : Fin (n * n)) :
    aeval (Fin.append (coordinates g.val) (vecOfMatrix X.val)) (adjointPoly R n i) =
      vecOfMatrix (G.adjoint g X).val i :=
  aeval_adjointPoly g.val X.val i

/-- Over a field, the adjoint action is the rational map `glConjRat` in the entries of the point
and of the Lie algebra element, regular at every such pair. -/
theorem adjoint_glConjRat {F : Type v} [Field F] [Algebra R F] (g : G.points F)
    (X : G.lieAlgebra F) (i : Fin (n * n)) :
    let x := Fin.append (vecOfMatrix g.val.val) (vecOfMatrix X.val)
    ∃ w : RegularAt x, regularAtToRatFun x w = glConjRat n F i ∧
      regularAtEval x w = vecOfMatrix (G.adjoint g X).val i :=
  adjointRat_spec g.val X.val i

end Adjoint

end MatrixAlgGroup

end OpenTanuki.AlgebraicGroups
