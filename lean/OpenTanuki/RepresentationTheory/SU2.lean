import OpenTanuki.RepresentationTheory.AlgebraicGroupRep
import OpenTanuki.RepresentationTheory.Sl2TensorProduct
import OpenTanuki.RepresentationTheory.Equivariant
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup

/-! The representations of SU(2) on binary forms.

`SU2Rep K n` is the space of binary forms of degree `n` (spin `n/2`) over a commutative ring `K`,
with the basis of monomials `x^a y^(n-a)` in the order `a = 0, …, n`. Square matrices act by the
substitution `p ↦ p(Aᵀx)`, which restricts to the special linear group and to the special
unitary group, and the Lie algebra sl₂ acts by the vector fields `e = x∂_y`, `f = y∂_x`,
`h = x∂_x - y∂_y`, which have integer matrices in the monomial basis. Over a field of
characteristic zero the form `x^n` is a primitive vector of weight `n`, so `SU2Rep K n` is the
irreducible highest-weight module of highest weight `n`. Over a field of characteristic zero
with an involution and a square root `i` of minus one with `i* = -i`, a subspace of binary forms
invariant under the special unitary group is an sl₂ submodule: the Cayley transforms of `tX`, for
`X` traceless and skew-hermitian, are a polynomial curve in the group up to scalars. -/

namespace OpenTanuki.RepresentationTheory

open MvPolynomial Module LieAlgebra.SpecialLinear
open scoped Matrix TensorProduct DirectSum

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Binary forms of degree `n` in the variables `x = X 0` and `y = X 1`, the space of the spin
`n/2` representation of SU(2). -/
abbrev SU2Rep (K : Type*) [CommRing K] (n : ℕ) := homogeneousSubmodule (Fin 2) K n

namespace SU2Rep

section Basis

variable (K : Type*) [CommRing K] (n : ℕ)

/-- The exponent of the monomial `x^a y^(n-a)`. -/
noncomputable def exponent (a : Fin (n + 1)) : Fin 2 →₀ ℕ := Finsupp.single 0 a.val + Finsupp.single 1 (n - a.val)

@[simp] theorem exponent_zero (a : Fin (n + 1)) : exponent n a 0 = a.val := by
  simp [exponent]

@[simp] theorem exponent_one (a : Fin (n + 1)) : exponent n a 1 = n - a.val := by
  simp [exponent]

theorem exponent_injective : Function.Injective (exponent n) := by
  intro a b h
  apply Fin.ext
  simpa using congrArg (fun s : Fin 2 →₀ ℕ => s 0) h

theorem degree_exponent (a : Fin (n + 1)) : (exponent n a).degree = n := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, exponent_zero, exponent_one]
  have := a.isLt
  omega

theorem eq_exponent_of_degree {s : Fin 2 →₀ ℕ} (hs : s.degree = n) :
    s = exponent n ⟨s 0, by rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hs; omega⟩ := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two] at hs
  ext i
  fin_cases i
  · simp
  · simp only [Fin.mk_one, exponent_one]
    omega

/-- The monomial `x^a y^(n-a)`. -/
noncomputable def monomialForm (a : Fin (n + 1)) : MvPolynomial (Fin 2) K :=
  monomial (exponent n a) 1

theorem monomialForm_eq (a : Fin (n + 1)) :
    monomialForm K n a = X 0 ^ a.val * X 1 ^ (n - a.val) := by
  rw [monomialForm, exponent, X_pow_eq_monomial, X_pow_eq_monomial, monomial_mul_monomial, one_mul]

theorem isHomogeneous_monomialForm (a : Fin (n + 1)) :
    (monomialForm K n a).IsHomogeneous n := by
  exact isHomogeneous_monomial (1 : K) (degree_exponent n a)

/-- The coordinates of a binary form in the monomial basis. -/
noncomputable def coordinates : SU2Rep K n ≃ₗ[K] (Fin (n + 1) → K) where
  toFun p a := (p : MvPolynomial (Fin 2) K).coeff (exponent n a)
  invFun c := ⟨∑ a, c a • monomialForm K n a,
    Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (isHomogeneous_monomialForm K n a)⟩
  left_inv p := by
    apply Subtype.ext
    ext s
    simp only [coeff_sum, coeff_smul, monomialForm, coeff_monomial, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    by_cases hs : ∃ a, exponent n a = s
    · obtain ⟨a, rfl⟩ := hs
      rw [Finset.sum_eq_single a]
      · simp
      · intro b _ hb
        simp [(exponent_injective n).ne hb]
      · simp
    · rw [Finset.sum_eq_zero fun a _ => by simp only [show exponent n a ≠ s from fun h => hs ⟨a, h⟩,
        ite_false]]
      by_contra hne
      have hd : s.degree = n := by
        rw [Finsupp.degree_eq_weight_one]
        exact p.property (Ne.symm hne)
      exact hs ⟨_, (eq_exponent_of_degree n hd).symm⟩
  right_inv c := by
    funext a
    change (∑ b, c b • monomialForm K n b).coeff (exponent n a) = c a
    simp only [coeff_sum, coeff_smul, monomialForm, coeff_monomial, smul_eq_mul, mul_ite, mul_one,
      mul_zero]
    rw [Finset.sum_eq_single a]
    · simp
    · intro b _ hb
      simp [(exponent_injective n).ne hb]
    · simp
  map_add' p q := by
    funext a
    simp
  map_smul' c p := by
    funext a
    simp

/-- The basis of monomials `x^a y^(n-a)` in the order `a = 0, …, n`. -/
noncomputable def monomialBasis : Basis (Fin (n + 1)) K (SU2Rep K n) :=
  Basis.ofEquivFun (coordinates K n)

@[simp] theorem monomialBasis_apply (a : Fin (n + 1)) :
    (monomialBasis K n a : MvPolynomial (Fin 2) K) = monomialForm K n a := by
  rw [monomialBasis, Basis.coe_ofEquivFun]
  change ((∑ b, (Pi.single a 1 : Fin (n + 1) → K) b • monomialForm K n b) : MvPolynomial _ K) = _
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [hb]
  · simp

@[simp] theorem monomialBasis_repr (p : SU2Rep K n) (a : Fin (n + 1)) :
    (monomialBasis K n).repr p a = (p : MvPolynomial (Fin 2) K).coeff (exponent n a) := by
  rw [monomialBasis, Basis.ofEquivFun_repr_apply]
  rfl

theorem finrank_eq [Nontrivial K] : finrank K (SU2Rep K n) = n + 1 := by
  rw [finrank_eq_card_basis (monomialBasis K n), Fintype.card_fin]

end Basis

end SU2Rep

namespace SU2Rep

section Lie

variable (K : Type*) [CommRing K] (n : ℕ)

instance : Module.Finite K (SU2Rep K n) := Module.Finite.of_basis (monomialBasis K n)

instance : Module.Free K (SU2Rep K n) := Module.Free.of_basis (monomialBasis K n)

/-- The trace-zero matrices act on binary forms by the vector fields `∑ (Aᵀx)ᵢ ∂ᵢ`. -/
noncomputable instance : LieRingModule (sl (Fin 2) K) (SU2Rep K n) :=
  LieRingModule.compLieHom _ ((vectorFieldRep n).comp (sl (Fin 2) K).incl)

noncomputable instance : LieModule K (sl (Fin 2) K) (SU2Rep K n) :=
  LieModule.compLieHom _ ((vectorFieldRep n).comp (sl (Fin 2) K).incl)

variable {K n}

theorem coe_lie (x : sl (Fin 2) K) (p : SU2Rep K n) :
    ((⁅x, p⁆ : SU2Rep K n) : MvPolynomial (Fin 2) K) = vectorField x.val p := rfl

theorem vectorField_two (A : Matrix (Fin 2) (Fin 2) K) (p : MvPolynomial (Fin 2) K) :
    vectorField A p = (C (A 0 0) * X 0 + C (A 1 0) * X 1) * pderiv 0 p +
      (C (A 0 1) * X 0 + C (A 1 1) * X 1) * pderiv 1 p := by
  simp only [vectorField_apply, Fin.sum_univ_two]

private theorem X_mul_monomial (i : Fin 2) (s : Fin 2 →₀ ℕ) (c : K) :
    (X i : MvPolynomial (Fin 2) K) * monomial s c = monomial (Finsupp.single i 1 + s) c := by
  rw [X, monomial_mul_monomial, one_mul]

private theorem monomial_natCast (s : Fin 2 →₀ ℕ) (k : ℕ) :
    (monomial s (k : K) : MvPolynomial (Fin 2) K) = (k : K) • monomial s 1 := by
  rw [smul_monomial, smul_eq_mul, mul_one]

variable (K n) in
/-- The form `x^n`, a primitive vector of weight `n`. -/
noncomputable def highestForm : SU2Rep K n := monomialBasis K n (Fin.last n)

theorem vectorField_e (p : MvPolynomial (Fin 2) K) :
    vectorField (Sl2.e K).val p = X 0 * pderiv 1 p := by
  rw [vectorField_two]
  simp [Sl2.e]

theorem vectorField_f (p : MvPolynomial (Fin 2) K) :
    vectorField (Sl2.f K).val p = X 1 * pderiv 0 p := by
  rw [vectorField_two]
  simp [Sl2.f]

theorem vectorField_h (p : MvPolynomial (Fin 2) K) :
    vectorField (Sl2.h K).val p = X 0 * pderiv 0 p - X 1 * pderiv 1 p := by
  rw [vectorField_two]
  simp [Sl2.h, sub_eq_add_neg]

private theorem exponent_succ (a : Fin n) :
    Finsupp.single 0 1 + (exponent n a.castSucc - Finsupp.single 1 1) = exponent n a.succ := by
  ext i
  fin_cases i <;> simp [exponent] <;> omega

private theorem exponent_pred (a : Fin n) :
    Finsupp.single 1 1 + (exponent n a.succ - Finsupp.single 0 1) = exponent n a.castSucc := by
  ext i
  fin_cases i <;> simp [exponent]
  omega

theorem lie_e_monomialBasis_castSucc (a : Fin n) :
    ⁅Sl2.e K, monomialBasis K n a.castSucc⁆ = ((n : K) - a.val) • monomialBasis K n a.succ := by
  apply Subtype.ext
  rw [coe_lie, vectorField_e, monomialBasis_apply, Submodule.coe_smul, monomialBasis_apply,
    monomialForm, monomialForm, pderiv_monomial, X_mul_monomial, exponent_succ, exponent_one,
    Fin.val_castSucc, one_mul, ← Nat.cast_sub a.isLt.le, monomial_natCast]

theorem lie_e_highestForm : ⁅Sl2.e K, highestForm K n⁆ = 0 := by
  apply Subtype.ext
  rw [highestForm, coe_lie, vectorField_e, monomialBasis_apply, monomialForm, pderiv_monomial,
    exponent_one, Fin.val_last, Nat.sub_self, Nat.cast_zero, mul_zero, monomial_zero, mul_zero]
  rfl

theorem lie_f_monomialBasis_succ (a : Fin n) :
    ⁅Sl2.f K, monomialBasis K n a.succ⁆ = ((a.val : K) + 1) • monomialBasis K n a.castSucc := by
  apply Subtype.ext
  rw [coe_lie, vectorField_f, monomialBasis_apply, Submodule.coe_smul, monomialBasis_apply,
    monomialForm, monomialForm, pderiv_monomial, X_mul_monomial, exponent_pred, exponent_zero,
    Fin.val_succ, one_mul, ← Nat.cast_succ, monomial_natCast]

theorem lie_f_monomialBasis_zero : ⁅Sl2.f K, monomialBasis K n 0⁆ = 0 := by
  apply Subtype.ext
  rw [coe_lie, vectorField_f, monomialBasis_apply, monomialForm, pderiv_monomial, exponent_zero,
    Fin.val_zero, Nat.cast_zero, mul_zero, monomial_zero, mul_zero]
  rfl

theorem lie_h_monomialBasis (a : Fin (n + 1)) :
    ⁅Sl2.h K, monomialBasis K n a⁆ = (2 * (a.val : K) - n) • monomialBasis K n a := by
  apply Subtype.ext
  rw [coe_lie, vectorField_h, monomialBasis_apply, Submodule.coe_smul, monomialBasis_apply,
    monomialForm, X_mul_pderiv_monomial, X_mul_pderiv_monomial, exponent_zero, exponent_one,
    ← Nat.cast_smul_eq_nsmul K, ← Nat.cast_smul_eq_nsmul K, ← sub_smul,
    Nat.cast_sub (Nat.lt_succ_iff.mp a.isLt)]
  congr 1
  ring

theorem lie_h_highestForm : ⁅Sl2.h K, highestForm K n⁆ = (n : K) • highestForm K n := by
  rw [highestForm, lie_h_monomialBasis, Fin.val_last]
  congr 1
  ring

end Lie

end SU2Rep

section LieEquiv

variable {R L M N P Q : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]
  [AddCommGroup P] [Module R P] [LieRingModule L P] [LieModule R L P]
  [AddCommGroup Q] [Module R Q] [LieRingModule L Q] [LieModule R L Q]

omit [LieAlgebra R L] [LieModule R L M] [LieModule R L N] in
/-- Irreducibility of Lie modules is invariant under equivalence. -/
theorem isIrreducible_of_lieModuleEquiv (e : M ≃ₗ⁅R,L⁆ N) [LieModule.IsIrreducible R L M] :
    LieModule.IsIrreducible R L N := by
  have _ : Nontrivial M := LieModule.nontrivial_of_isIrreducible R L M
  have _ : Nontrivial N := e.toEquiv.symm.nontrivial
  refine LieModule.IsIrreducible.mk fun N' hN' => ?_
  have hc : N'.comap e.toLieModuleHom ≠ ⊥ := by
    intro hbot
    apply hN'
    rw [LieSubmodule.eq_bot_iff] at hbot ⊢
    intro y hy
    have h0 := hbot (e.symm y) (by rw [LieSubmodule.mem_comap]; simpa using hy)
    simpa using congrArg e h0
  have htop := (IsSimpleOrder.eq_bot_or_eq_top (N'.comap e.toLieModuleHom)).resolve_left hc
  rw [eq_top_iff]
  intro y _
  have hy : e.symm y ∈ N'.comap e.toLieModuleHom := htop ▸ LieSubmodule.mem_top _
  rw [LieSubmodule.mem_comap] at hy
  simpa using hy

/-- The tensor product of two equivalences of Lie modules. -/
noncomputable def tensorLieEquiv (e₁ : M ≃ₗ⁅R,L⁆ P) (e₂ : N ≃ₗ⁅R,L⁆ Q) :
    M ⊗[R] N ≃ₗ⁅R,L⁆ P ⊗[R] Q :=
  { TensorProduct.congr e₁.toLinearEquiv e₂.toLinearEquiv with
    map_lie' := (TensorProduct.LieModule.map e₁.toLieModuleHom e₂.toLieModuleHom).map_lie' }

@[simp] theorem tensorLieEquiv_tmul (e₁ : M ≃ₗ⁅R,L⁆ P) (e₂ : N ≃ₗ⁅R,L⁆ Q) (m : M) (n : N) :
    tensorLieEquiv e₁ e₂ (m ⊗ₜ n) = e₁ m ⊗ₜ e₂ n := rfl

end LieEquiv

namespace SU2Rep

section HighestWeight

variable {K : Type*} [Field K] [CharZero K] {n : ℕ}

omit [CharZero K] in
theorem highestForm_ne_zero : highestForm K n ≠ 0 := (monomialBasis K n).ne_zero _

omit [CharZero K] in
/-- The form `x^n` is a primitive vector of weight `n`. -/
theorem hasPrimitiveVectorWith_highestForm :
    (Sl2.isSl2Triple K).HasPrimitiveVectorWith (highestForm K n) (n : K) :=
  ⟨highestForm_ne_zero, lie_h_highestForm, lie_e_highestForm⟩

variable (K n) in
/-- Binary forms of degree `n` are the highest-weight sl₂ module of highest weight `n`, with the
divided-power vector `fʲv₀/j!` sent to the multiple `C(n, j) x^(n-j) y^j` of a monomial. -/
noncomputable def equivHighestWeight : Sl2.V K n ≃ₗ⁅K, sl (Fin 2) K⁆ SU2Rep K n := by
  let φ := Sl2.primitiveLift (hasPrimitiveVectorWith_highestForm (K := K) (n := n))
  have _ : FiniteDimensional K (Sl2.V K n) :=
    (Sl2.dividedPowerBasis K n).finiteDimensional_of_finite
  have hinj : Function.Injective φ := Sl2.injective_primitiveLift _
  have hdim : finrank K (Sl2.V K n) = finrank K (SU2Rep K n) := by
    rw [finrank_eq_card_basis (Sl2.dividedPowerBasis K n), finrank_eq, Fintype.card_fin]
  have hsurj : Function.Surjective φ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim (f := φ.toLinearMap)).mp hinj
  exact { LinearEquiv.ofBijective φ.toLinearMap ⟨hinj, hsurj⟩ with map_lie' := φ.map_lie' }

/-- The binary forms of each degree form an irreducible sl₂ module in characteristic zero. -/
instance isIrreducible : LieModule.IsIrreducible K (sl (Fin 2) K) (SU2Rep K n) :=
  have _ := Sl2.isIrreducible_highestWeight K n
  isIrreducible_of_lieModuleEquiv (equivHighestWeight K n)

variable (K) in
/-- The Clebsch–Gordan decomposition of a tensor product of binary forms. -/
theorem tensor_equiv (m n : ℕ) :
    Nonempty (SU2Rep K m ⊗[K] SU2Rep K n ≃ₗ⁅K, sl (Fin 2) K⁆
      ⨁ k : Fin (min m n + 1), SU2Rep K (m + n - 2 * k.val)) := by
  obtain ⟨e⟩ := Sl2.tensor_equiv K m n
  exact ⟨(tensorLieEquiv (equivHighestWeight K m) (equivHighestWeight K n)).symm.trans
    (e.trans (directSumLieEquiv fun k => equivHighestWeight K (m + n - 2 * k.val)))⟩

end HighestWeight

end SU2Rep

section Transvectant

variable {K : Type*} [CommRing K]

/-- The `r`-th transvectant of two binary forms, defined recursively by
`(f, g)₀ = f g` and `(f, g)ᵣ₊₁ = (∂ₓf, ∂ᵧg)ᵣ - (∂ᵧf, ∂ₓg)ᵣ`. -/
noncomputable def transvectant :
    ℕ → MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K →ₗ[K] MvPolynomial (Fin 2) K
  | 0 => LinearMap.mul K _
  | r + 1 => (transvectant r).compl₁₂ (pderiv 0).toLinearMap (pderiv 1).toLinearMap -
      (transvectant r).compl₁₂ (pderiv 1).toLinearMap (pderiv 0).toLinearMap

@[simp] theorem transvectant_zero (f g : MvPolynomial (Fin 2) K) : transvectant 0 f g = f * g :=
  rfl

theorem transvectant_succ (r : ℕ) (f g : MvPolynomial (Fin 2) K) :
    transvectant (r + 1) f g =
      transvectant r (pderiv 0 f) (pderiv 1 g) - transvectant r (pderiv 1 f) (pderiv 0 g) :=
  rfl

/-- The commutator of a partial derivative with the vector field of a matrix. -/
theorem pderiv_vectorField {σ : Type*} [Fintype σ] (A : Matrix σ σ K) (k : σ)
    (p : MvPolynomial σ K) :
    pderiv k (vectorField A p) = vectorField A (pderiv k p) + ∑ i, A k i • pderiv i p := by
  rw [vectorField_apply, vectorField_apply, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pderiv_mul, map_sum, pderiv_comm k i]
  have hk : ∑ j, pderiv k (C (A j i) * X j : MvPolynomial σ K) = C (A k i) := by
    classical
    simp only [pderiv_C_mul, pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ k (fun x => C (A x i))]
    simp
  rw [hk, smul_eq_C_mul]
  ring

/-- The transvectant is equivariant for the vector fields of trace-zero matrices, and for an
arbitrary matrix up to `r` times its trace. -/
theorem transvectant_vectorField (A : Matrix (Fin 2) (Fin 2) K) (r : ℕ)
    (f g : MvPolynomial (Fin 2) K) :
    transvectant r (vectorField A f) g + transvectant r f (vectorField A g) =
      vectorField A (transvectant r f g) + (r * A.trace) • transvectant r f g := by
  induction r generalizing f g with
  | zero =>
    simp only [transvectant_zero, Derivation.leibniz, smul_eq_mul, Nat.cast_zero, zero_mul,
      zero_smul, add_zero]
    ring
  | succ r ih =>
    simp only [transvectant_succ, pderiv_vectorField, Fin.sum_univ_two, map_add, map_smul,
      LinearMap.add_apply, LinearMap.smul_apply, map_sub, Matrix.trace_fin_two]
    have h1 := ih (pderiv 0 f) (pderiv 1 g)
    have h2 := ih (pderiv 1 f) (pderiv 0 g)
    rw [← sub_eq_iff_eq_add] at h1 h2
    simp only [Matrix.trace_fin_two] at h1 h2
    push_cast
    linear_combination (norm := module) h1 - h2

/-- The transvectant is covariant for substitutions, with the factor `det(A)^r`. -/
theorem transvectant_linearSubst (A : Matrix (Fin 2) (Fin 2) K) (r : ℕ)
    (f g : MvPolynomial (Fin 2) K) :
    transvectant r (linearSubst A f) (linearSubst A g) =
      A.det ^ r • linearSubst A (transvectant r f g) := by
  induction r generalizing f g with
  | zero => simp
  | succ r ih =>
    simp only [transvectant_succ, pderiv_linearSubst, Fin.sum_univ_two, ← smul_eq_C_mul, map_add,
      map_smul, LinearMap.add_apply, LinearMap.smul_apply, ih, map_sub, Matrix.det_fin_two]
    module

/-- The transvectant of two homogeneous forms is homogeneous of degree `m + n - 2r`. -/
theorem isHomogeneous_transvectant {r m n : ℕ} (hm : r ≤ m) (hn : r ≤ n)
    {f g : MvPolynomial (Fin 2) K} (hf : f.IsHomogeneous m) (hg : g.IsHomogeneous n) :
    (transvectant r f g).IsHomogeneous (m + n - 2 * r) := by
  induction r generalizing m n f g with
  | zero => simpa using hf.mul hg
  | succ r ih =>
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [transvectant_succ, show m + 1 + (n + 1) - 2 * (r + 1) = m + n - 2 * r by omega]
    exact (ih (by omega) (by omega) hf.pderiv hg.pderiv).sub
      (ih (by omega) (by omega) hf.pderiv hg.pderiv)

end Transvectant

section TransvectantValues

variable {K : Type*} [CommRing K]

/-- The integer coefficient of the transvectant of two monomials, defined by the recursion of
the transvectant. -/
def transvectantCoeff : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  | 0, _, _, _, _ => 1
  | r + 1, a, α, b, β => a * β * transvectantCoeff r (a - 1) α b (β - 1) -
      α * b * transvectantCoeff r a (α - 1) (b - 1) β

private theorem pderiv_zero_monomial_pow (a α : ℕ) :
    pderiv 0 (X 0 ^ a * X 1 ^ α : MvPolynomial (Fin 2) K) = (a : K) • (X 0 ^ (a - 1) * X 1 ^ α) := by
  rw [pderiv_mul, pderiv_pow, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide)]
  simp only [mul_one, mul_zero, add_zero, smul_eq_C_mul, map_natCast]
  ring

private theorem pderiv_one_monomial_pow (a α : ℕ) :
    pderiv 1 (X 0 ^ a * X 1 ^ α : MvPolynomial (Fin 2) K) = (α : K) • (X 0 ^ a * X 1 ^ (α - 1)) := by
  rw [pderiv_mul, pderiv_pow, pderiv_pow, pderiv_X_self, pderiv_X_of_ne (by decide)]
  simp only [mul_one, mul_zero, smul_eq_C_mul, map_natCast]
  ring

/-- The transvectant of two monomials is an integer multiple of a monomial. -/
theorem transvectant_monomial (r a α b β : ℕ) :
    transvectant r (X 0 ^ a * X 1 ^ α : MvPolynomial (Fin 2) K) (X 0 ^ b * X 1 ^ β) =
      (transvectantCoeff r a α b β : K) • (X 0 ^ (a + b - r) * X 1 ^ (α + β - r)) := by
  induction r generalizing a α b β with
  | zero => simp [transvectantCoeff, pow_add]; ring
  | succ r ih =>
    rw [transvectant_succ, pderiv_zero_monomial_pow, pderiv_one_monomial_pow,
      pderiv_one_monomial_pow, pderiv_zero_monomial_pow]
    simp only [map_smul, LinearMap.smul_apply, ih, smul_smul]
    have e1 : ((β : K) * ((a : K) * (transvectantCoeff r (a - 1) α b (β - 1) : K))) •
        (X 0 ^ (a - 1 + b - r) * X 1 ^ (α + (β - 1) - r) : MvPolynomial (Fin 2) K) =
        ((a * β * transvectantCoeff r (a - 1) α b (β - 1) : ℤ) : K) •
          (X 0 ^ (a + b - (r + 1)) * X 1 ^ (α + β - (r + 1))) := by
      rcases Nat.eq_zero_or_pos a with rfl | ha
      · simp
      rcases Nat.eq_zero_or_pos β with rfl | hβ
      · simp
      rw [show a - 1 + b - r = a + b - (r + 1) by omega,
        show α + (β - 1) - r = α + β - (r + 1) by omega]
      push_cast
      ring_nf
    have e2 : ((b : K) * ((α : K) * (transvectantCoeff r a (α - 1) (b - 1) β : K))) •
        (X 0 ^ (a + (b - 1) - r) * X 1 ^ (α - 1 + β - r) : MvPolynomial (Fin 2) K) =
        ((α * b * transvectantCoeff r a (α - 1) (b - 1) β : ℤ) : K) •
          (X 0 ^ (a + b - (r + 1)) * X 1 ^ (α + β - (r + 1))) := by
      rcases Nat.eq_zero_or_pos α with rfl | hα
      · simp
      rcases Nat.eq_zero_or_pos b with rfl | hb
      · simp
      rw [show a + (b - 1) - r = a + b - (r + 1) by omega,
        show α - 1 + β - r = α + β - (r + 1) by omega]
      push_cast
      ring_nf
    rw [e1, e2, ← sub_smul, transvectantCoeff, Int.cast_sub]

theorem transvectantCoeff_pure (r m n : ℕ) :
    transvectantCoeff r m 0 0 n = (m.descFactorial r * n.descFactorial r : ℕ) := by
  induction r generalizing m n with
  | zero => simp [transvectantCoeff]
  | succ r ih =>
    rw [transvectantCoeff, ih]
    rcases m with _ | m
    · simp
    rcases n with _ | n
    · simp
    simp only [Nat.succ_descFactorial_succ, Nat.add_sub_cancel, Nat.cast_mul, Nat.cast_zero,
      zero_mul, sub_zero, Nat.cast_add, Nat.cast_one]
    ring

/-- The transvectant of `x^m` and `y^n` is a product of falling factorials times a monomial. -/
theorem transvectant_X_pow (r m n : ℕ) :
    transvectant r (X 0 ^ m : MvPolynomial (Fin 2) K) (X 1 ^ n) =
      ((m.descFactorial r * n.descFactorial r : ℕ) : K) • (X 0 ^ (m - r) * X 1 ^ (n - r)) := by
  have h := transvectant_monomial (K := K) r m 0 0 n
  simp only [pow_zero, mul_one, one_mul, add_zero, zero_add, transvectantCoeff_pure,
    Int.cast_natCast] at h
  exact h

end TransvectantValues

namespace SU2Rep

section Transvectant

variable {K : Type*} [CommRing K]

/-- The transvectant as a bilinear map of binary forms of degrees `m` and `n` into binary forms
of degree `m + n - 2r`. -/
noncomputable def transvectantBilin (r m n : ℕ) (hm : r ≤ m) (hn : r ≤ n) :
    SU2Rep K m →ₗ[K] SU2Rep K n →ₗ[K] SU2Rep K (m + n - 2 * r) :=
  LinearMap.mk₂ K (fun f g => ⟨transvectant r f g, isHomogeneous_transvectant hm hn
    ((mem_homogeneousSubmodule m _).mp f.2) ((mem_homogeneousSubmodule n _).mp g.2)⟩)
    (fun f f' g => Subtype.ext (by simp)) (fun c f g => Subtype.ext (by simp))
    (fun f g g' => Subtype.ext (by simp)) (fun c f g => Subtype.ext (by simp))

@[simp] theorem transvectantBilin_apply_coe (r m n : ℕ) (hm : r ≤ m) (hn : r ≤ n)
    (f : SU2Rep K m) (g : SU2Rep K n) :
    (transvectantBilin r m n hm hn f g : MvPolynomial (Fin 2) K) = transvectant r f g := rfl

theorem transvectantBilin_lie (r m n : ℕ) (hm : r ≤ m) (hn : r ≤ n) (x : sl (Fin 2) K)
    (f : SU2Rep K m) (g : SU2Rep K n) :
    transvectantBilin r m n hm hn ⁅x, f⁆ g + transvectantBilin r m n hm hn f ⁅x, g⁆ =
      ⁅x, transvectantBilin r m n hm hn f g⁆ := by
  apply Subtype.ext
  have ht : Matrix.trace x.val = 0 := x.property
  simp only [Submodule.coe_add, transvectantBilin_apply_coe, coe_lie]
  rw [transvectant_vectorField, ht, mul_zero, zero_smul, add_zero]

/-- The transvectant as an sl₂-equivariant map out of the tensor product. -/
noncomputable def transvectantHom (r m n : ℕ) (hm : r ≤ m) (hn : r ≤ n) :
    SU2Rep K m ⊗[K] SU2Rep K n →ₗ⁅K, sl (Fin 2) K⁆ SU2Rep K (m + n - 2 * r) :=
  { TensorProduct.lift (transvectantBilin r m n hm hn) with
    map_lie' := fun {x t} => by
      induction t using TensorProduct.inductionOn with
      | tmul f g =>
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom,
          TensorProduct.LieModule.lie_tmul_right, map_add, TensorProduct.lift.tmul]
        exact transvectantBilin_lie r m n hm hn x f g
      | add t u ht hu =>
        simp only [AddHom.toFun_eq_coe, LinearMap.coe_toAddHom] at ht hu ⊢
        rw [show ⁅x, t + u⁆ = ⁅x, t⁆ + ⁅x, u⁆ from lie_add x t u, map_add, ht, hu, map_add,
          lie_add] }

@[simp] theorem transvectantHom_tmul (r m n : ℕ) (hm : r ≤ m) (hn : r ≤ n) (f : SU2Rep K m)
    (g : SU2Rep K n) :
    transvectantHom r m n hm hn (f ⊗ₜ g) = transvectantBilin r m n hm hn f g :=
  TensorProduct.lift.tmul _ _

/-- The transvectant of `x^m` and `y^n` is nonzero in characteristic zero when `r` is at most
both degrees. -/
theorem transvectantHom_ne_zero [IsDomain K] [CharZero K] (r m n : ℕ) (hm : r ≤ m)
    (hn : r ≤ n) : transvectantHom (K := K) r m n hm hn ≠ 0 := by
  intro h
  have h1 : transvectantHom (K := K) r m n hm hn
      (monomialBasis K m (Fin.last m) ⊗ₜ monomialBasis K n 0) = 0 := by
    rw [h]
    rfl
  have h0 := congrArg Subtype.val h1
  simp only [transvectantHom_tmul, transvectantBilin_apply_coe, monomialBasis_apply,
    monomialForm_eq, Fin.val_last, Nat.sub_self, pow_zero, mul_one, Fin.val_zero, one_mul,
    ZeroMemClass.coe_zero, transvectant_X_pow] at h0
  have hc : ((m.descFactorial r * n.descFactorial r : ℕ) : K) ≠ 0 := by
    rw [Nat.cast_ne_zero]
    exact mul_ne_zero (fun hz => absurd (Nat.descFactorial_eq_zero_iff_lt.mp hz) (by omega))
      (fun hz => absurd (Nat.descFactorial_eq_zero_iff_lt.mp hz) (by omega))
  have hx : (X 0 ^ (m - r) * X 1 ^ (n - r) : MvPolynomial (Fin 2) K) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (X_ne_zero _)) (pow_ne_zero _ (X_ne_zero _))
  exact smul_ne_zero hc hx h0

private theorem single_add_single_eq_exponent (k a b : ℕ) (o : Fin (k + 1)) :
    Finsupp.single 0 a + Finsupp.single 1 b = exponent k o ↔ a = o.val ∧ b = k - o.val := by
  constructor
  · intro h
    have h0 := congrArg (fun s : Fin 2 →₀ ℕ => s 0) h
    have h1 := congrArg (fun s : Fin 2 →₀ ℕ => s 1) h
    simp only [Finsupp.add_apply, exponent_zero, exponent_one] at h0 h1
    simp at h0 h1
    exact ⟨h0, h1⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The coordinates of the transvectant in the monomial bases. -/
theorem monomialBasis_repr_transvectant (r m n : ℕ) (hm : r ≤ m) (hn : r ≤ n)
    (i : Fin (m + 1)) (j : Fin (n + 1)) (o : Fin (m + n - 2 * r + 1)) :
    (monomialBasis K _).repr (transvectantBilin r m n hm hn (monomialBasis K m i)
      (monomialBasis K n j)) o =
      if o.val + r = i.val + j.val then (transvectantCoeff r i (m - i) j (n - j) : K) else 0 := by
  rw [monomialBasis_repr, transvectantBilin_apply_coe, monomialBasis_apply, monomialBasis_apply,
    monomialForm_eq, monomialForm_eq, transvectant_monomial, coeff_smul, X_pow_eq_monomial,
    X_pow_eq_monomial, monomial_mul_monomial, one_mul, coeff_monomial]
  have hi := i.isLt
  have hj := j.isLt
  have ho := o.isLt
  have key : (Finsupp.single 0 (i.val + j.val - r) + Finsupp.single 1 (m - i.val + (n - j.val) - r)
      = exponent (m + n - 2 * r) o) ↔ o.val + r = i.val + j.val := by
    rw [single_add_single_eq_exponent]
    omega
  by_cases h : o.val + r = i.val + j.val
  · simp only [key.mpr h, h, ite_true, smul_eq_mul, mul_one]
  · simp only [mt key.mp h, h, ite_false, smul_zero]

end Transvectant

section Group

variable (K : Type*) [CommRing K] (n : ℕ)

/-- The special linear group acts on binary forms by the substitution `(x, y) ↦ (x, y) g`. -/
noncomputable def slRepresentation :
    Representation K (Matrix.SpecialLinearGroup (Fin 2) K) (SU2Rep K n) :=
  (substRepresentation n).comp Matrix.SpecialLinearGroup.coeMonoidHom

/-- The special unitary group acts on binary forms by the substitution `(x, y) ↦ (x, y) g`. -/
noncomputable def representation [StarRing K] :
    Representation K (Matrix.specialUnitaryGroup (Fin 2) K) (SU2Rep K n) :=
  (substRepresentation n).comp (Matrix.specialUnitaryGroup (Fin 2) K).subtype

variable {K n}

@[simp] theorem slRepresentation_apply_coe (g : Matrix.SpecialLinearGroup (Fin 2) K)
    (p : SU2Rep K n) :
    (slRepresentation K n g p : MvPolynomial (Fin 2) K) = linearSubst g.val p := rfl

@[simp] theorem representation_apply_coe [StarRing K] (g : Matrix.specialUnitaryGroup (Fin 2) K)
    (p : SU2Rep K n) :
    (representation K n g p : MvPolynomial (Fin 2) K) = linearSubst g.val p := rfl

/-- The transvectant is equivariant for the special linear group. -/
noncomputable def transvectantEquivariant (r m n : ℕ) (hm : r ≤ m) (hn : r ≤ n) :
    EquivariantBilin (slRepresentation K m) (slRepresentation K n)
      (slRepresentation K (m + n - 2 * r)) :=
  { transvectantBilin r m n hm hn with
    equivariant := fun g f h => Subtype.ext <| by
      change transvectant r (linearSubst g.val f) (linearSubst g.val h) =
        linearSubst g.val (transvectant r f h)
      rw [transvectant_linearSubst, g.property, one_pow, one_smul] }

/-- The transvectant is equivariant for the special unitary group. -/
noncomputable def transvectantEquivariantSU [StarRing K] (r m n : ℕ) (hm : r ≤ m) (hn : r ≤ n) :
    EquivariantBilin (representation K m) (representation K n)
      (representation K (m + n - 2 * r)) :=
  { transvectantBilin r m n hm hn with
    equivariant := fun g f h => Subtype.ext <| by
      change transvectant r (linearSubst g.val f) (linearSubst g.val h) =
        linearSubst g.val (transvectant r f h)
      rw [transvectant_linearSubst, (Matrix.mem_specialUnitaryGroup_iff.mp g.property).2, one_pow,
        one_smul] }

end Group

section IntegerMatrices

/-- The integer matrix of `e = x∂_y` in the monomial basis. -/
def eMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => if i.val = j.val + 1 then (n : ℤ) - j.val else 0

/-- The integer matrix of `f = y∂_x` in the monomial basis. -/
def fMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => if i.val + 1 = j.val then (i.val : ℤ) + 1 else 0

/-- The integer matrix of `h = x∂_x - y∂_y` in the monomial basis. -/
def hMatrix (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.diagonal fun i => 2 * (i.val : ℤ) - n

variable (K : Type*) [CommRing K] (n : ℕ)

theorem ofLieModule_e :
    LieMatrixRep.ofLieModule (L := sl (Fin 2) K) (monomialBasis K n) (Sl2.e K) =
      (eMatrix n).map (Int.cast : ℤ → K) := by
  ext i j
  rw [LieMatrixRep.ofLieModule_apply, Matrix.map_apply, eMatrix, Matrix.of_apply]
  refine Fin.lastCases ?_ (fun a => ?_) j
  · have hi : ¬ i.val = n + 1 := by omega
    rw [← highestForm, lie_e_highestForm, map_zero, Finsupp.zero_apply, Fin.val_last]
    simp [hi]
  · rw [lie_e_monomialBasis_castSucc, map_smul, Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, Fin.val_castSucc]
    by_cases h : a.succ = i
    · subst h
      simp
    · have h' : ¬ i.val = a.val + 1 := fun h' => h (Fin.ext h'.symm)
      simp [h, h']

theorem ofLieModule_f :
    LieMatrixRep.ofLieModule (L := sl (Fin 2) K) (monomialBasis K n) (Sl2.f K) =
      (fMatrix n).map (Int.cast : ℤ → K) := by
  ext i j
  rw [LieMatrixRep.ofLieModule_apply, Matrix.map_apply, fMatrix, Matrix.of_apply]
  refine Fin.cases ?_ (fun a => ?_) j
  · rw [lie_f_monomialBasis_zero, map_zero, Finsupp.zero_apply, Fin.val_zero]
    simp
  · rw [lie_f_monomialBasis_succ, map_smul, Basis.repr_self, Finsupp.smul_apply,
      Finsupp.single_apply, Fin.val_succ]
    by_cases h : a.castSucc = i
    · subst h
      simp
    · have h' : i.val ≠ a.val := fun h' => h (Fin.ext h'.symm)
      simp [h, h']

theorem ofLieModule_h :
    LieMatrixRep.ofLieModule (L := sl (Fin 2) K) (monomialBasis K n) (Sl2.h K) =
      (hMatrix n).map (Int.cast : ℤ → K) := by
  ext i j
  rw [LieMatrixRep.ofLieModule_apply, Matrix.map_apply, hMatrix, lie_h_monomialBasis, map_smul,
    Basis.repr_self, Finsupp.smul_apply, Finsupp.single_apply, Matrix.diagonal_apply]
  by_cases h : j = i
  · subst h
    simp
  · simp [h, Ne.symm h]

end IntegerMatrices

end SU2Rep

namespace SU2Rep

section GroupLie

variable {K : Type*} [Field K] [CharZero K] [StarRing K]

/-- The numerator `(1 - t² det X) 1 - 2t X` of the Cayley transform `(1 - tX)(1 + tX)⁻¹` of a
traceless `2 × 2` matrix `X`. -/
def cayleyNum (X : Matrix (Fin 2) (Fin 2) K) (t : K) : Matrix (Fin 2) (Fin 2) K :=
  (1 - t ^ 2 * X.det) • 1 - (2 * t) • X

omit [CharZero K] in
theorem star_det_of_star_eq_neg {X : Matrix (Fin 2) (Fin 2) K} (hX : star X = -X) :
    star X.det = X.det := by
  rw [← Matrix.det_conjTranspose, ← Matrix.star_eq_conjTranspose, hX, Matrix.det_neg]
  simp

omit [CharZero K] in
theorem star_cayleyNum {X : Matrix (Fin 2) (Fin 2) K} (hX : star X = -X) {t : K}
    (ht : star t = t) : star (cayleyNum X t) = (1 - t ^ 2 * X.det) • 1 + (2 * t) • X := by
  rw [cayleyNum, star_sub, star_smul, star_smul, star_one, hX, star_sub, star_one, star_mul,
    star_pow, ht, star_det_of_star_eq_neg hX, star_mul, ht, star_ofNat, smul_neg, sub_neg_eq_add,
    mul_comm (X.det) (t ^ 2), mul_comm t 2]

omit [CharZero K] [StarRing K] in
theorem eq_of_trace_eq_zero {X : Matrix (Fin 2) (Fin 2) K} (htr : X.trace = 0) :
    X = !![X 0 0, X 0 1; X 1 0, -X 0 0] := by
  rw [Matrix.trace_fin_two] at htr
  ext a b
  fin_cases a <;> fin_cases b <;> simp
  linear_combination htr

omit [CharZero K] in
theorem cayleyNum_mul_star {X : Matrix (Fin 2) (Fin 2) K} (hX : star X = -X) (htr : X.trace = 0)
    {t : K} (ht : star t = t) :
    cayleyNum X t * star (cayleyNum X t) = ((1 + t ^ 2 * X.det) ^ 2) • 1 := by
  rw [star_cayleyNum hX ht, cayleyNum, Matrix.det_fin_two, eq_of_trace_eq_zero htr]
  ext a b
  fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring

omit [CharZero K] [StarRing K] in
theorem det_cayleyNum {X : Matrix (Fin 2) (Fin 2) K} (htr : X.trace = 0) (t : K) :
    (cayleyNum X t).det = (1 + t ^ 2 * X.det) ^ 2 := by
  rw [cayleyNum, Matrix.det_fin_two, Matrix.det_fin_two, eq_of_trace_eq_zero htr]
  simp
  ring

/-- For a traceless skew-hermitian `X`, a subspace of binary forms invariant under the special
unitary group contains the image under the vector field of `X` of each of its elements. -/
theorem vectorField_mem_of_forall_representation_mem {n : ℕ} (W : Submodule K (SU2Rep K n))
    (hW : ∀ g : Matrix.specialUnitaryGroup (Fin 2) K, ∀ v ∈ W, representation K n g v ∈ W)
    {X : Matrix (Fin 2) (Fin 2) K} (hX : star X = -X) (htr : X.trace = 0) {v : SU2Rep K n}
    (hv : v ∈ W) :
    vectorField X (v : MvPolynomial (Fin 2) K) ∈ W.map (homogeneousSubmodule (Fin 2) K n).subtype := by
  set δ := X.det with hδ
  let W' := W.map (homogeneousSubmodule (Fin 2) K n).subtype
  have hfin : {t : K | 1 + t ^ 2 * δ = 0}.Finite := by
    have hq : (1 + Polynomial.C δ * Polynomial.X ^ 2 : Polynomial K) ≠ 0 := by
      intro h0
      have := congrArg (fun q => q.coeff 0) h0
      simp at this
    refine (Polynomial.finite_setOfPred_isRoot hq).subset fun t ht => ?_
    simp only [Set.mem_ofPred_eq] at ht ⊢
    simp [Polynomial.IsRoot, ht, mul_comm δ]
  have hinf : (Set.range (Nat.cast : ℕ → K) \ {t : K | 1 + t ^ 2 * δ = 0}).Infinite :=
    (Set.infinite_range_of_injective Nat.cast_injective).sdiff hfin
  have hcurve : vectorField ((-2 : K) • X) (v : MvPolynomial (Fin 2) K) ∈ W' := by
    refine vectorField_mem_of_curve W' ((-2 : K) • X)
      (((-δ) • (1 : Matrix (Fin 2) (Fin 2) K)).map Polynomial.C) v (hinf.mono fun t ht => ?_)
    obtain ⟨⟨k, rfl⟩, ht⟩ := ht
    simp only [Set.mem_ofPred_eq] at ht ⊢
    have hst : star (k : K) = k := star_natCast k
    have hN : (1 : Matrix (Fin 2) (Fin 2) K) + (k : K) • (-2 : K) • X + (k : K) ^ 2 •
        (((-δ) • (1 : Matrix (Fin 2) (Fin 2) K)).map Polynomial.C).map
          (Polynomial.eval (k : K)) = cayleyNum X k := by
      rw [Matrix.map_map]
      have : (Polynomial.eval (k : K) ∘ Polynomial.C : K → K) = id := by funext x; simp
      rw [this, Matrix.map_id, cayleyNum, ← hδ]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      ring
    rw [hN]
    set u := 1 + (k : K) ^ 2 * δ with hu
    have hsu : star u = u := by
      rw [hu, star_add, star_one, star_mul, star_pow, hst, hδ, star_det_of_star_eq_neg hX,
        mul_comm]
    have hg : u⁻¹ • cayleyNum X k ∈ Matrix.specialUnitaryGroup (Fin 2) K := by
      refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Matrix.mem_unitaryGroup_iff.mpr ?_, ?_⟩
      · rw [star_smul, Matrix.smul_mul, Matrix.mul_smul, cayleyNum_mul_star hX htr hst, ← hδ,
          ← hu, star_inv₀, hsu, smul_smul, smul_smul]
        field_simp
        simp
      · rw [Matrix.det_smul, det_cayleyNum htr, ← hδ, ← hu, Fintype.card_fin]
        field_simp
    have hmem := hW ⟨_, hg⟩ v hv
    have hc : cayleyNum X k = (u • (1 : Matrix (Fin 2) (Fin 2) K)) * (u⁻¹ • cayleyNum X k) := by
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_inv_cancel₀ ht, one_smul]
    rw [hc, linearSubst_mul, AlgHom.comp_apply,
      linearSubst_smul_one_of_isHomogeneous (isHomogeneous_linearSubst v.property _)]
    exact W'.smul_mem _ (Submodule.mem_map_of_mem hmem)
  have h := W'.smul_mem (-(1 / 2 : K)) hcurve
  rw [← Derivation.smul_apply, ← vectorField_smul, smul_smul] at h
  norm_num at h
  exact h

/-- A subspace of binary forms that is invariant under the special unitary group, over a field of
characteristic zero with an involution and a square root `i` of minus one with `i* = -i`, is
invariant under the Lie algebra sl₂: every traceless matrix is `X + iY` with `X`, `Y` traceless and
skew-hermitian. -/
theorem lie_mem_of_forall_representation_mem {n : ℕ} {i : K} (hi : i * i = -1)
    (hstar : star i = -i) (W : Submodule K (SU2Rep K n))
    (hW : ∀ g : Matrix.specialUnitaryGroup (Fin 2) K, ∀ v ∈ W, representation K n g v ∈ W)
    (A : sl (Fin 2) K) {v : SU2Rep K n} (hv : v ∈ W) : ⁅A, v⁆ ∈ W := by
  have htrA : A.val.trace = 0 := A.property
  set X := (1 / 2 : K) • (A.val - star A.val) with hXd
  set Y := (-(i / 2)) • (A.val + star A.val) with hYd
  have h2 : star (2 : K) = 2 := star_ofNat 2
  have htrS : (star A.val).trace = 0 := by
    rw [Matrix.star_eq_conjTranspose, Matrix.trace_conjTranspose, htrA, star_zero]
  have hX : star X = -X := by
    rw [hXd, star_smul, star_sub, star_star, star_div₀, star_one, h2, smul_sub, smul_sub,
      neg_sub]
  have hY : star Y = -Y := by
    rw [hYd, star_smul, star_add, star_star, star_neg, star_div₀, hstar, h2, add_comm, neg_div,
      neg_neg, neg_smul, neg_neg]
  have hXtr : X.trace = 0 := by
    rw [hXd, Matrix.trace_smul, Matrix.trace_sub, htrA, htrS, sub_zero, smul_zero]
  have hYtr : Y.trace = 0 := by
    rw [hYd, Matrix.trace_smul, Matrix.trace_add, htrA, htrS, add_zero, smul_zero]
  have hA : A.val = X + i • Y := by
    rw [hXd, hYd, smul_smul]
    have : i * -(i / 2) = 1 / 2 := by linear_combination (-1 / 2 : K) * hi
    rw [this, ← smul_add]
    ext a b
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul]
    ring
  have hXm := vectorField_mem_of_forall_representation_mem W hW hX hXtr hv
  have hYm := vectorField_mem_of_forall_representation_mem W hW hY hYtr hv
  have hsum := (W.map (homogeneousSubmodule (Fin 2) K n).subtype).add_mem hXm
    ((W.map (homogeneousSubmodule (Fin 2) K n).subtype).smul_mem i hYm)
  rw [← Derivation.smul_apply, ← Derivation.add_apply, ← vectorField_smul, ← vectorField_add,
    ← hA] at hsum
  obtain ⟨w, hw, hw'⟩ := hsum
  rw [← coe_lie] at hw'
  rwa [← Subtype.ext hw']

end GroupLie

end SU2Rep

end OpenTanuki.RepresentationTheory
