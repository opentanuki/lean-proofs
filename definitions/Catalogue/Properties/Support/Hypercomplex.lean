import Catalogue.Properties.Transfer
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Jacobson.Semiprimary

/-! Helpers for the properties of the hypercomplex algebras, the share of the Cayley-Dickson
algebras, the pentarnions and trionions, the commutative hypercomplex numbers, and the variants of
the quaternions.

* An algebra `A` with a basis `b` whose structure tensor is `T` is isomorphic to `StructAlg R T`,
  by the map `x ↦ ∑ i, x_i b_i` (`ringEquivOfBasis`), and algebras given by equal structure
  tensors are isomorphic (`StructAlg.ringEquivOfEq`), so that the properties pass between them.
* An algebra with zero divisors is not a division algebra (`not_isDivisionAlgebra_of_mul_eq_zero`).
* A commutative algebra of finite dimension over a field is semisimple when only `0` squares to
  `0` (`isSemisimple_of_mul_self_eq_zero`), and a commutative ring with a nonzero element of square
  `0` is not semisimple (`not_isSemisimple_of_mul_self_eq_zero`).
* For a polynomial `g` of degree at most `2` with coefficient `1` at `X^2`, every element of
  `R[X]/(g)` is `a + bθ` for the class `θ` of `X` and unique `a, b ∈ R`
  (`AdjoinRootTwo.eq_add_mul_root`, `AdjoinRootTwo.add_mul_root_eq_zero`), so `R → R[X]/(g)` is
  injective (`AdjoinRootTwo.of_injective`), and over a field in
  which `2 ≠ 0`, `R[X]/(g)` has no nonzero element of square `0` when `θ^2` is a nonzero scalar
  (`AdjoinRootTwo.eq_zero_of_mul_self_eq_zero`). -/

namespace Catalogue.Properties

open OpenTanuki Module

/-! ### Algebras with a given structure tensor -/

section StructureTensor

variable {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A]
  [SMulCommClass R A A] {d : ℕ}

/-- For a basis `b` of `A`, the linear isomorphism `StructAlg R T ≃ₗ[R] A` that sends the
coordinates `x` to `∑ i, x_i b_i`. -/
noncomputable def structAlgEquiv (T : Tensor d d d R) (b : Basis (Fin d) R A) :
    StructAlg R T ≃ₗ[R] A :=
  StructAlg.equivFun.trans b.equivFun.symm

omit [IsScalarTower R A A] [SMulCommClass R A A] in
/-- The map `structAlgEquiv T b` sends `x` to `∑ i, x_i b_i`. -/
theorem structAlgEquiv_apply (T : Tensor d d d R) (b : Basis (Fin d) R A) (x : StructAlg R T) :
    structAlgEquiv T b x = ∑ i, x i • b i := by
  rw [structAlgEquiv, LinearEquiv.trans_apply, Basis.equivFun_symm_apply, StructAlg.equivFun_apply]

omit [IsScalarTower R A A] [SMulCommClass R A A] in
/-- The map `structAlgEquiv T b` sends the basis element `e_i` of `StructAlg R T` to `b_i`. -/
theorem structAlgEquiv_basis (T : Tensor d d d R) (b : Basis (Fin d) R A) (i : Fin d) :
    structAlgEquiv T b (StructAlg.basis i) = b i := by
  rw [structAlgEquiv_apply]
  simp only [StructAlg.basis_apply, ite_smul, one_smul, zero_smul, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]

/-- When the structure tensor of `b` is `T`, the map `x ↦ ∑ i, x_i b_i` is multiplicative. -/
theorem structAlgEquiv_mul {T : Tensor d d d R} {b : Basis (Fin d) R A}
    (h : structureTensor b = T) (x y : StructAlg R T) :
    structAlgEquiv T b (x * y) = structAlgEquiv T b x * structAlgEquiv T b y := by
  let f : StructAlg R T →ₗ[R] A := structAlgEquiv T b
  let G₁ : StructAlg R T →ₗ[R] StructAlg R T →ₗ[R] A := (LinearMap.mul R (StructAlg R T)).compr₂ f
  let G₂ : StructAlg R T →ₗ[R] StructAlg R T →ₗ[R] A := (LinearMap.mul R A).compl₁₂ f f
  have hG : G₁ = G₂ := StructAlg.basis.ext fun i => StructAlg.basis.ext fun j => by
    simp only [G₁, G₂, f, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
      LinearEquiv.coe_coe, structAlgEquiv_basis]
    rw [structAlgEquiv_apply]
    conv_rhs => rw [← b.sum_repr (b i * b j)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [StructAlg.basis_mul_basis_apply, ← h, structureTensor_apply]
  have := congrArg (fun G : StructAlg R T →ₗ[R] StructAlg R T →ₗ[R] A => G x y) hG
  simpa only [G₁, G₂, f, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
    LinearEquiv.coe_coe] using this

/-- An algebra `A` with a basis `b` whose structure tensor is `T` is isomorphic to `StructAlg R T`,
by the map `x ↦ ∑ i, x_i b_i`. -/
noncomputable def ringEquivOfBasis {T : Tensor d d d R} (b : Basis (Fin d) R A)
    (h : structureTensor b = T) : StructAlg R T ≃+* A :=
  { structAlgEquiv T b with
    map_mul' := structAlgEquiv_mul h
    map_add' := map_add (structAlgEquiv T b) }

/-- The isomorphism `ringEquivOfBasis b h` is `R`-linear. -/
theorem ringEquivOfBasis_smul {T : Tensor d d d R} (b : Basis (Fin d) R A)
    (h : structureTensor b = T) (c : R) (x : StructAlg R T) :
    ringEquivOfBasis b h (c • x) = c • ringEquivOfBasis b h x :=
  map_smul (structAlgEquiv T b) c x

end StructureTensor

/-- Algebras given by equal structure tensors are isomorphic, by the identity on coordinates. -/
def StructAlg.ringEquivOfEq {R : Type*} [CommRing R] {d : ℕ} {T T' : Tensor d d d R}
    (h : T = T') : StructAlg R T ≃+* StructAlg R T' where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by subst h; rfl
  map_add' _ _ := rfl

/-! ### Zero divisors -/

/-- An algebra in which `ab = 0` for some `a ≠ 0` and `b ≠ 0` is not a division algebra. -/
theorem not_isDivisionAlgebra_of_mul_eq_zero {A : Type*} [MulZeroClass A] {a b : A} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : a * b = 0) : ¬IsDivisionAlgebra A :=
  fun h => (h.eq_zero_or_eq_zero_of_mul_eq_zero hab).elim ha hb

/-! ### Semisimple commutative algebras -/

/-- A commutative algebra of finite dimension over a field `K` in which only `0` squares to `0` is
semisimple: it is Artinian and reduced, hence a finite product of fields. -/
theorem isSemisimple_of_mul_self_eq_zero (K : Type*) {A : Type*} [Field K] [CommRing A]
    [Algebra K A] [Module.Finite K A] (h : ∀ x : A, x * x = 0 → x = 0) : IsSemisimple A := by
  have : IsArtinianRing A := IsArtinianRing.of_finite K A
  have : IsReduced A := (isReduced_iff_pow_one_lt 2 one_lt_two).2 fun x hx => h x (by rwa [← sq])
  exact IsArtinianRing.isSemisimpleRing_of_isReduced A

/-- A commutative ring with a nonzero element `x` with `xx = 0` is not semisimple. -/
theorem not_isSemisimple_of_mul_self_eq_zero {A : Type*} [CommRing A] {x : A} (hx : x ≠ 0)
    (h : x * x = 0) : ¬IsSemisimple A := by
  intro hs
  have : IsSemisimpleRing A := hs
  exact hx (IsReduced.eq_zero x ⟨2, by rw [sq, h]⟩)

/-! ### Quotients by a polynomial of degree two -/

namespace AdjoinRootTwo

open Polynomial

variable {R : Type*} [CommRing R] {g : R[X]} (hdeg : g.degree ≤ 2) (hcoeff : g.coeff 2 = 1)

/-- The basis `1, θ` of `R[X]/(g)`, where `θ` is the class of `X`. -/
theorem basis_zero : monicQuotientBasis g 2 hdeg hcoeff 0 = 1 := by
  rw [monicQuotientBasis_apply]
  rfl

/-- The second element of the basis `1, θ` of `R[X]/(g)` is `θ`. -/
theorem basis_one : monicQuotientBasis g 2 hdeg hcoeff 1 = AdjoinRoot.root g := by
  rw [monicQuotientBasis_apply]
  exact pow_one _

/-- Every element of `R[X]/(g)` is `a + bθ` with its coordinates `a` and `b`. -/
theorem eq_add_mul_root (x : AdjoinRoot g) :
    x = AdjoinRoot.of g ((monicQuotientBasis g 2 hdeg hcoeff).repr x 0) +
      AdjoinRoot.of g ((monicQuotientBasis g 2 hdeg hcoeff).repr x 1) * AdjoinRoot.root g := by
  conv_lhs => rw [← (monicQuotientBasis g 2 hdeg hcoeff).sum_repr x]
  rw [Fin.sum_univ_two, basis_zero, basis_one, Algebra.smul_def, Algebra.smul_def, mul_one]
  rfl

/-- The coordinates of `a + bθ` are `a` and `b`. -/
theorem repr_add_mul_root (a b : R) :
    (monicQuotientBasis g 2 hdeg hcoeff).repr (AdjoinRoot.of g a + AdjoinRoot.of g b *
      AdjoinRoot.root g) 0 = a ∧
    (monicQuotientBasis g 2 hdeg hcoeff).repr (AdjoinRoot.of g a + AdjoinRoot.of g b *
      AdjoinRoot.root g) 1 = b := by
  have e : AdjoinRoot.of g a + AdjoinRoot.of g b * AdjoinRoot.root g =
      a • monicQuotientBasis g 2 hdeg hcoeff 0 + b • monicQuotientBasis g 2 hdeg hcoeff 1 := by
    rw [basis_zero, basis_one, Algebra.smul_def, Algebra.smul_def, mul_one]
    rfl
  rw [e]
  simp only [map_add, map_smul, Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_apply, smul_eq_mul]
  constructor <;> simp

/-- An element `a + bθ` of `R[X]/(g)` is `0` exactly when `a = 0` and `b = 0`. -/
theorem add_mul_root_eq_zero (hdeg : g.degree ≤ 2) (hcoeff : g.coeff 2 = 1) {a b : R} :
    AdjoinRoot.of g a + AdjoinRoot.of g b * AdjoinRoot.root g = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h0 := (repr_add_mul_root hdeg hcoeff a b).1
    have h1 := (repr_add_mul_root hdeg hcoeff a b).2
    simp only [h, LinearEquiv.map_zero, Finsupp.coe_zero, Pi.zero_apply] at h0 h1
    exact ⟨h0.symm, h1.symm⟩
  · rintro ⟨rfl, rfl⟩
    rw [map_zero, zero_mul, add_zero]

/-- The map `R → R[X]/(g)` is injective. -/
theorem of_injective (hdeg : g.degree ≤ 2) (hcoeff : g.coeff 2 = 1) :
    Function.Injective (AdjoinRoot.of g) := by
  intro a b h
  have h' : AdjoinRoot.of g (a - b) + AdjoinRoot.of g 0 * AdjoinRoot.root g = 0 := by
    rw [map_sub, h, sub_self, map_zero, zero_mul, add_zero]
  exact sub_eq_zero.1 ((add_mul_root_eq_zero hdeg hcoeff).1 h').1

/-- Over a field in which `2 ≠ 0`, if `θ^2` is a nonzero scalar `s`, then only `0` squares to
`0` in `R[X]/(g)`. -/
theorem eq_zero_of_mul_self_eq_zero {K : Type*} [Field K] {g : K[X]} (hdeg : g.degree ≤ 2)
    (hcoeff : g.coeff 2 = 1) (h2 : (2 : K) ≠ 0) {s : K} (hs : s ≠ 0)
    (hθ : AdjoinRoot.root g * AdjoinRoot.root g = AdjoinRoot.of g s) (x : AdjoinRoot g)
    (hx : x * x = 0) : x = 0 := by
  rw [eq_add_mul_root hdeg hcoeff x] at hx ⊢
  set a := (monicQuotientBasis g 2 hdeg hcoeff).repr x 0
  set b := (monicQuotientBasis g 2 hdeg hcoeff).repr x 1
  have e : (AdjoinRoot.of g a + AdjoinRoot.of g b * AdjoinRoot.root g) *
      (AdjoinRoot.of g a + AdjoinRoot.of g b * AdjoinRoot.root g) =
      AdjoinRoot.of g (a * a + s * (b * b)) + AdjoinRoot.of g (2 * a * b) * AdjoinRoot.root g := by
    have hm : AdjoinRoot.of g b * AdjoinRoot.root g * (AdjoinRoot.of g b * AdjoinRoot.root g) =
        AdjoinRoot.of g b * AdjoinRoot.of g b * (AdjoinRoot.root g * AdjoinRoot.root g) := by ring
    simp only [map_add, map_mul, map_ofNat, add_mul, mul_add, hm, hθ]
    ring
  rw [e, add_mul_root_eq_zero hdeg hcoeff] at hx
  obtain ⟨h0, h1⟩ := hx
  have hab : a * b = 0 := by
    have : 2 * (a * b) = 0 := by rw [← h1]; ring
    exact (mul_eq_zero.1 this).resolve_left h2
  rw [add_mul_root_eq_zero hdeg hcoeff]
  rcases mul_eq_zero.1 hab with ha | hb
  · rw [ha, mul_zero, zero_add] at h0
    exact ⟨ha, mul_self_eq_zero.1 ((mul_eq_zero.1 h0).resolve_left hs)⟩
  · rw [hb, mul_zero, mul_zero, add_zero] at h0
    exact ⟨mul_self_eq_zero.1 h0, hb⟩

end AdjoinRootTwo

end Catalogue.Properties
