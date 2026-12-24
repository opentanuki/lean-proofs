import OpenTanuki.AlgebraicGroups.Basic
import OpenTanuki.RepresentationTheory.Lie
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.RingTheory.Derivation.Lie
import Mathlib.RepresentationTheory.Basic
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Polynomial representations of matrix groups and their differentials.

Square matrices act on polynomials by the linear substitution `p ↦ p(Aᵀx)`, a monoid
homomorphism that preserves homogeneous degree, and matrices act by the vector fields
`p ↦ ∑ (Aᵀx)ᵢ ∂ᵢp`, a Lie algebra homomorphism. Substitution by `1 + δA` with `δ² = 0` is the
identity plus `δ` times the vector field of `A`, so the vector fields are the differential of
the substitution action. Consequently a subspace that contains the substitutions of a polynomial
`p` by the matrices `1 + tA + t²B(t)` of a polynomial curve, for infinitely many `t`, contains the
image of `p` under the vector field of `A`; substitution by `c·1` multiplies a homogeneous
polynomial of degree `n` by `cⁿ`. -/

namespace OpenTanuki.RepresentationTheory

open MvPolynomial
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

section Substitution

variable {R σ : Type*} [CommRing R] [Fintype σ]

/-- The linear substitution replacing each variable `xᵢ` by the `i`-th coordinate of `Aᵀx`. -/
noncomputable def linearSubst (A : Matrix σ σ R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun i => ∑ j, C (A j i) * X j

@[simp] theorem linearSubst_X (A : Matrix σ σ R) (i : σ) :
    linearSubst A (X i) = ∑ j, C (A j i) * X j :=
  aeval_X _ _

@[simp] theorem linearSubst_C (A : Matrix σ σ R) (r : R) : linearSubst A (C r) = C r :=
  aeval_C _ _

variable [DecidableEq σ] in
theorem linearSubst_one : linearSubst (1 : Matrix σ σ R) = AlgHom.id R (MvPolynomial σ R) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [linearSubst_X, AlgHom.id_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

theorem linearSubst_mul (A B : Matrix σ σ R) :
    linearSubst (A * B) = (linearSubst A).comp (linearSubst B) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, linearSubst_X, linearSubst_X, map_sum]
  simp only [map_mul, linearSubst_C, linearSubst_X, Matrix.mul_apply, map_sum, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

variable [DecidableEq σ] in
/-- Linear substitution as a monoid homomorphism from square matrices to algebra endomorphisms. -/
noncomputable def linearSubstHom : Matrix σ σ R →* (MvPolynomial σ R →ₐ[R] MvPolynomial σ R) where
  toFun := linearSubst
  map_one' := linearSubst_one
  map_mul' := linearSubst_mul

variable [DecidableEq σ] in
@[simp] theorem linearSubstHom_apply (A : Matrix σ σ R) : linearSubstHom A = linearSubst A := rfl

/-- Linear substitution preserves homogeneous degree. -/
theorem isHomogeneous_linearSubst {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d)
    (A : Matrix σ σ R) : (linearSubst A p).IsHomogeneous d := by
  have h := hp.aeval (fun i => ∑ j, C (A j i) * X j) fun i =>
    IsHomogeneous.sum _ _ _ fun j _ => (isHomogeneous_X R j).C_mul (A j i)
  rwa [one_mul] at h

variable [DecidableEq σ] in
/-- The substitution action of square matrices on homogeneous polynomials of a fixed degree. -/
noncomputable def substRepresentation (d : ℕ) :
    Representation R (Matrix σ σ R) (homogeneousSubmodule σ R d) where
  toFun A := (linearSubst A).toLinearMap.restrict fun _ hp => isHomogeneous_linearSubst hp A
  map_one' := LinearMap.ext fun p => Subtype.ext <| by
    change linearSubst 1 (p : MvPolynomial σ R) = p
    rw [linearSubst_one, AlgHom.id_apply]
  map_mul' A B := LinearMap.ext fun p => Subtype.ext <| by
    change linearSubst (A * B) (p : MvPolynomial σ R) = linearSubst A (linearSubst B p)
    rw [linearSubst_mul, AlgHom.comp_apply]

variable [DecidableEq σ] in
@[simp] theorem substRepresentation_apply_coe (d : ℕ) (A : Matrix σ σ R)
    (p : homogeneousSubmodule σ R d) :
    (substRepresentation d A p : MvPolynomial σ R) = linearSubst A p := rfl

/-- The vector field `∑ᵢ (Aᵀx)ᵢ ∂ᵢ` as a derivation of the polynomial ring. -/
noncomputable def vectorField (A : Matrix σ σ R) :
    Derivation R (MvPolynomial σ R) (MvPolynomial σ R) :=
  mkDerivation R fun i => ∑ j, C (A j i) * X j

@[simp] theorem vectorField_X (A : Matrix σ σ R) (i : σ) :
    vectorField A (X i) = ∑ j, C (A j i) * X j :=
  mkDerivation_X _ _ _

theorem vectorField_X' (A : Matrix σ σ R) (i : σ) :
    vectorField A (X i) = ∑ j, A j i • X j := by
  simp only [vectorField_X, smul_eq_C_mul]

theorem vectorField_C (A : Matrix σ σ R) (a : R) : vectorField A (C a) = 0 := by
  rw [← MvPolynomial.algebraMap_eq]
  exact (vectorField A).map_algebraMap a

theorem vectorField_apply (A : Matrix σ σ R) (p : MvPolynomial σ R) :
    vectorField A p = ∑ i, (∑ j, C (A j i) * X j) * pderiv i p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [pderiv_C, mul_zero, Finset.sum_const_zero, vectorField_C]
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p k hp =>
    have hk : ∑ i, (∑ j, C (A j i) * X j) * pderiv i (X k : MvPolynomial σ R) =
        ∑ j, C (A j k) * X j := by
      rw [Finset.sum_eq_single k]
      · rw [pderiv_X_self, mul_one]
      · intro i _ hi
        rw [pderiv_X_of_ne (Ne.symm hi), mul_zero]
      · simp
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hp, vectorField_X, ← hk, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [pderiv_mul]
    ring

theorem vectorField_add (A B : Matrix σ σ R) :
    vectorField (A + B) = vectorField A + vectorField B := by
  apply MvPolynomial.derivation_ext
  intro i
  simp only [vectorField_X, Derivation.add_apply, Matrix.add_apply, map_add, add_mul,
    Finset.sum_add_distrib]

theorem vectorField_smul (c : R) (A : Matrix σ σ R) :
    vectorField (c • A) = c • vectorField A := by
  apply MvPolynomial.derivation_ext
  intro i
  simp only [vectorField_X, Derivation.smul_apply, Matrix.smul_apply, smul_eq_mul, map_mul,
    Finset.smul_sum, smul_eq_C_mul, mul_assoc]

theorem vectorField_comp_X (M N : Matrix σ σ R) (k : σ) :
    vectorField M (vectorField N (X k)) = ∑ i, (M * N) i k • X i := by
  rw [vectorField_X', map_sum]
  simp only [Derivation.map_smul, vectorField_X', Finset.smul_sum, smul_smul, Matrix.mul_apply,
    Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm]

variable [DecidableEq σ] in
theorem vectorField_lie (A B : Matrix σ σ R) :
    ⁅vectorField A, vectorField B⁆ = vectorField ⁅A, B⁆ := by
  apply MvPolynomial.derivation_ext
  intro k
  rw [Derivation.commutator_apply, vectorField_comp_X, vectorField_comp_X, vectorField_X',
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_smul]
  rfl

variable [DecidableEq σ] in
/-- The vector fields of square matrices as a Lie algebra homomorphism into the linear
endomorphisms of the polynomial ring. -/
noncomputable def vectorFieldHom : Matrix σ σ R →ₗ⁅R⁆ Module.End R (MvPolynomial σ R) where
  toFun A := (vectorField A).toLinearMap
  map_add' A B := by
    rw [vectorField_add]
    rfl
  map_smul' c A := by
    rw [vectorField_smul]
    rfl
  map_lie' {A B} := by
    apply LinearMap.ext
    intro p
    change vectorField ⁅A, B⁆ p = vectorField A (vectorField B p) - vectorField B (vectorField A p)
    rw [← vectorField_lie, Derivation.commutator_apply]

variable [DecidableEq σ] in
@[simp] theorem vectorFieldHom_apply (A : Matrix σ σ R) (p : MvPolynomial σ R) :
    vectorFieldHom A p = vectorField A p := rfl

/-- The vector field of a matrix preserves homogeneous degree. -/
theorem isHomogeneous_vectorField {p : MvPolynomial σ R} {d : ℕ} (hp : p.IsHomogeneous d)
    (A : Matrix σ σ R) : (vectorField A p).IsHomogeneous d := by
  rw [vectorField_apply]
  apply IsHomogeneous.sum
  intro i _
  rcases d with _ | d
  · have hz : pderiv i p = 0 := by
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at hp
      rw [hp, pderiv_C]
    rw [hz, mul_zero]
    exact isHomogeneous_zero _ _ _
  · have h := (IsHomogeneous.sum Finset.univ (fun j => C (A j i) * X j) 1
      fun j _ => (isHomogeneous_X R j).C_mul (A j i)).mul (hp.pderiv (i := i))
    rwa [Nat.add_sub_cancel, add_comm] at h

variable [DecidableEq σ] in
/-- The vector fields of square matrices acting on homogeneous polynomials of a fixed degree. -/
noncomputable def vectorFieldRep (d : ℕ) :
    Matrix σ σ R →ₗ⁅R⁆ Module.End R (homogeneousSubmodule σ R d) where
  toFun A := (vectorField A).toLinearMap.restrict fun _ hp => isHomogeneous_vectorField hp A
  map_add' A B := LinearMap.ext fun p => Subtype.ext <| by
    change vectorField (A + B) (p : MvPolynomial σ R) = vectorField A p + vectorField B p
    rw [vectorField_add, Derivation.add_apply]
  map_smul' c A := LinearMap.ext fun p => Subtype.ext <| by
    change vectorField (c • A) (p : MvPolynomial σ R) = c • vectorField A p
    rw [vectorField_smul, Derivation.smul_apply]
  map_lie' {A B} := LinearMap.ext fun p => Subtype.ext <| by
    change vectorField ⁅A, B⁆ (p : MvPolynomial σ R) =
      vectorField A (vectorField B p) - vectorField B (vectorField A p)
    rw [← vectorField_lie, Derivation.commutator_apply]

variable [DecidableEq σ] in
@[simp] theorem vectorFieldRep_apply_coe (d : ℕ) (A : Matrix σ σ R)
    (p : homogeneousSubmodule σ R d) :
    (vectorFieldRep d A p : MvPolynomial σ R) = vectorField A p := rfl

theorem pderiv_linearSubst_X (A : Matrix σ σ R) (k j : σ) :
    pderiv k (linearSubst A (X j)) = C (A k j) := by
  rw [linearSubst_X, map_sum, Finset.sum_eq_single k]
  · rw [pderiv_C_mul, pderiv_X_self, mul_one]
  · intro i _ hi
    rw [pderiv_C_mul, pderiv_X_of_ne hi, mul_zero]
  · simp

/-- The chain rule for a linear substitution. -/
theorem pderiv_linearSubst (A : Matrix σ σ R) (k : σ) (p : MvPolynomial σ R) :
    pderiv k (linearSubst A p) = ∑ i, C (A k i) * linearSubst A (pderiv i p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
  | mul_X p j hp =>
    rw [map_mul, pderiv_mul, hp, pderiv_linearSubst_X]
    simp only [pderiv_mul, map_add, map_mul, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    · refine Finset.sum_congr rfl fun i _ => ?_
      ring
    · rw [Finset.sum_eq_single j]
      · rw [pderiv_X_self, map_one, mul_one, mul_comm]
      · intro i _ hi
        rw [pderiv_X_of_ne (Ne.symm hi), map_zero, mul_zero, mul_zero]
      · simp

section SquareZero

variable {S : Type*} [CommRing S] [Algebra R S]

variable [DecidableEq σ] in
/-- Substitution by `1 + δA` with `δ² = 0` adds `δ` times the vector field of `A`. -/
theorem linearSubst_one_add_smul (δ : S) (hδ : δ * δ = 0) (A : Matrix σ σ R)
    (p : MvPolynomial σ R) :
    linearSubst (1 + δ • A.map (algebraMap R S)) (map (algebraMap R S) p) =
      map (algebraMap R S) p + C δ * map (algebraMap R S) (vectorField A p) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    have hz : vectorField A (C a) = 0 := by
      rw [← MvPolynomial.algebraMap_eq]
      exact (vectorField A).map_algebraMap a
    rw [map_C, linearSubst_C, hz, map_zero, mul_zero, add_zero]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p j hp =>
    rw [map_mul, map_mul, hp, map_X, linearSubst_X, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      map_add, map_mul, map_mul, vectorField_X]
    have hsum : (∑ i, C ((1 + δ • A.map (algebraMap R S)) i j) * X i : MvPolynomial σ S) =
        X j + C δ * ∑ i, C (algebraMap R S (A i j)) * X i := by
      simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, map_add, map_mul, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1
      · rw [Finset.sum_eq_single j]
        · simp
        · intro i _ hi
          simp [hi]
        · simp
      · refine Finset.sum_congr rfl fun i _ => ?_
        ring
    rw [hsum]
    simp only [map_sum, map_mul, map_C, map_X]
    have hδ' : (C δ * C δ : MvPolynomial σ S) = 0 := by rw [← map_mul, hδ, map_zero]
    linear_combination (map (algebraMap R S) (vectorField A p) *
      ∑ i, C (algebraMap R S (A i j)) * X i) * hδ'

end SquareZero

end Substitution

section Scaling

variable {R σ : Type*} [CommRing R] [Fintype σ] [DecidableEq σ]

/-- Substituting `c x` for `x` multiplies a homogeneous polynomial of degree `n` by `cⁿ`. -/
theorem linearSubst_smul_one_of_isHomogeneous {p : MvPolynomial σ R} {n : ℕ}
    (hp : p.IsHomogeneous n) (c : R) : linearSubst (c • (1 : Matrix σ σ R)) p = c ^ n • p := by
  have hX : (fun i => ∑ j, C ((c • (1 : Matrix σ σ R)) j i) * X j) = fun i => C c * X i := by
    funext i
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Matrix.one_apply_ne hj]
    · simp
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun α hα => ?_
  have hdeg : α.degree = n := by
    rw [Finsupp.degree_eq_weight_one]
    exact hp (mem_support_iff.mp hα)
  rw [linearSubst, hX, aeval_monomial, smul_monomial, monomial_eq, smul_eq_mul, map_mul,
    MvPolynomial.algebraMap_eq, mul_comm (C (c ^ n)), mul_assoc]
  congr 1
  simp only [mul_pow, Finsupp.prod_mul]
  congr 1
  rw [Finsupp.prod, Finset.prod_pow_eq_pow_sum, ← hdeg, map_pow]
  rfl

end Scaling

section Curves

open DualNumber

variable {K σ : Type*} [Field K] [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
/-- Linear substitution commutes with applying a ring homomorphism to the coefficients. -/
theorem map_linearSubst' {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (A : Matrix σ σ R) (p : MvPolynomial σ R) :
    map φ (linearSubst A p) = linearSubst (A.map φ) (map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, linearSubst_X, map_X, map_sum, map_C, Matrix.map_apply]

/-- Evaluation of polynomials in one variable at `ε` in the dual numbers. -/
private noncomputable def toDual : Polynomial K →+* K[ε] :=
  (Polynomial.aeval (ε : K[ε])).toRingHom

private theorem toDual_X : toDual (Polynomial.X : Polynomial K) = ε := by
  simp [toDual]

private theorem toDual_C (a : K) : toDual (Polynomial.C a) = algebraMap K K[ε] a := by
  simp [toDual]

private theorem snd_toDual (f : Polynomial K) : (toDual f).snd = f.coeff 1 := by
  induction f using Polynomial.induction_on' with
  | add f g hf hg => rw [map_add, TrivSqZeroExt.snd_add, hf, hg, Polynomial.coeff_add]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, toDual_X, toDual_C,
      Polynomial.coeff_C_mul_X_pow]
    rcases n with _ | _ | n
    · simp [TrivSqZeroExt.algebraMap_eq_inl]
    · simp [TrivSqZeroExt.algebraMap_eq_inl]
    · rw [pow_succ, pow_succ, mul_assoc, eps_mul_eps, mul_zero, mul_zero]
      simp

/-- If a subspace `W` of polynomials contains `linearSubst (1 + t A + t² B(t)) p` for infinitely
many `t`, where `B` is a matrix of polynomials in `t`, then `W` contains `vectorField A p`, the
derivative of the curve at `t = 0`. -/
theorem vectorField_mem_of_curve (W : Submodule K (MvPolynomial σ K)) (A : Matrix σ σ K)
    (B : Matrix σ σ (Polynomial K)) (p : MvPolynomial σ K)
    (hS : {t : K | linearSubst (1 + t • A + t ^ 2 • B.map (Polynomial.eval t)) p ∈ W}.Infinite) :
    vectorField A p ∈ W := by
  classical
  let M : Matrix σ σ (Polynomial K) :=
    1 + (Polynomial.X : Polynomial K) • A.map Polynomial.C + (Polynomial.X : Polynomial K) ^ 2 • B
  have hMt (t : K) : M.map (Polynomial.eval t) = 1 + t • A + t ^ 2 • B.map (Polynomial.eval t) := by
    ext a b
    simp only [M, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_C, Polynomial.eval_pow]
    split_ifs <;> simp
  let P := linearSubst M (map Polynomial.C p)
  have hP (t : K) : map (Polynomial.evalRingHom t) P =
      linearSubst (1 + t • A + t ^ 2 • B.map (Polynomial.eval t)) p := by
    rw [map_linearSubst', map_map]
    have : (Polynomial.evalRingHom t).comp Polynomial.C = RingHom.id K := by ext; simp
    rw [this, map_id]
    exact congrArg (fun N => linearSubst N p) (hMt t)
  by_contra hv
  obtain ⟨φ, hφv, hφW⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hv inferInstance
  have hφ0 : ∀ w ∈ W, φ w = 0 := fun w hw => by
    have : φ w ∈ W.map φ := Submodule.mem_map_of_mem hw
    rw [hφW] at this
    exact (Submodule.mem_bot K).mp this
  have hmono (q : MvPolynomial σ K) :
      φ q = ∑ α ∈ q.support, q.coeff α * φ (monomial α 1) := by
    conv_lhs => rw [q.as_sum, map_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have e : monomial α (q.coeff α) = q.coeff α • monomial α 1 := by
      rw [smul_monomial, smul_eq_mul, mul_one]
    rw [e, map_smul, smul_eq_mul]
  let F : Polynomial K := ∑ α ∈ P.support, Polynomial.C (φ (monomial α 1)) * P.coeff α
  have hF (t : K) : F.eval t = φ (map (Polynomial.evalRingHom t) P) := by
    rw [hmono, Finset.sum_subset (support_map_subset _ P)]
    · simp only [F, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
        coeff_map, Polynomial.coe_evalRingHom]
      exact Finset.sum_congr rfl fun α _ => mul_comm _ _
    · intro α _ hα
      rw [notMem_support_iff.mp hα, zero_mul]
  have hF0 : F = 0 := Polynomial.eq_zero_of_infinite_isRoot F (hS.mono fun t ht => by
    change F.eval t = 0
    rw [hF, hP]
    exact hφ0 _ ht)
  have hdual : map toDual P =
      map (algebraMap K K[ε]) p + C ε * map (algebraMap K K[ε]) (vectorField A p) := by
    rw [map_linearSubst', map_map]
    have h1 : toDual.comp Polynomial.C = algebraMap K K[ε] := RingHom.ext fun a => toDual_C a
    have h2 : M.map toDual = 1 + (ε : K[ε]) • A.map (algebraMap K K[ε]) := by
      refine Matrix.ext fun a b => ?_
      simp only [M, Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
        smul_eq_mul, map_add, map_mul, map_pow, toDual_X, toDual_C]
      rw [sq, eps_mul_eps, zero_mul, add_zero]
      split_ifs <;> simp
    rw [h1, h2]
    exact linearSubst_one_add_smul ε eps_mul_eps A p
  have hcoeff (α : σ →₀ ℕ) : (P.coeff α).coeff 1 = (vectorField A p).coeff α := by
    have h := congrArg (fun q => (q.coeff α).snd) hdual
    simpa [MvPolynomial.coeff_map, snd_toDual, TrivSqZeroExt.algebraMap_eq_inl] using h
  have hF1 : F.coeff 1 = φ (vectorField A p) := by
    simp only [F, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, hcoeff]
    rw [hmono, Finset.sum_subset (s₁ := (vectorField A p).support) (s₂ := P.support)]
    · exact Finset.sum_congr rfl fun α _ => mul_comm _ _
    · intro α hα
      rw [mem_support_iff] at hα ⊢
      intro h0
      apply hα
      rw [← hcoeff, h0, Polynomial.coeff_zero]
    · intro α _ hα
      rw [notMem_support_iff.mp hα, zero_mul]
  rw [hF0, Polynomial.coeff_zero] at hF1
  exact hφv hF1.symm

end Curves

end OpenTanuki.RepresentationTheory
