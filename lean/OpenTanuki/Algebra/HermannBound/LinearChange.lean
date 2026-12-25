import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# A linear change of variables that makes a polynomial monic in one variable

Let `F` be a field and let `p` be a nonzero polynomial in the variables `X₀, ..., X_n` over `F`,
of total degree `e`. Mathlib's `MvPolynomial.finSuccEquiv` views `p` as a polynomial in `X₀` with
coefficients in `F[X₁, ..., X_n]`. In general its leading coefficient is not a unit, so Euclidean
division by `p` in `X₀` is not available.

For `x : Fin (n + 1) → F` with `x 0 ≠ 0`, the shear substitution maps `X₀` to `x₀ X₀` and `X_i`
to `X_i + x_i X₀` for `i ≠ 0`. It is an automorphism of `F[X₀, ..., X_n]` over `F`, whose inverse
is the shear with parameters `x₀⁻¹` and `-x_i x₀⁻¹`, and neither it nor its inverse raises total
degrees. Write `p_e` for the homogeneous component of `p` of degree `e`. The coefficient of `X₀^e`
in the sheared polynomial is the constant `p_e(x)`, and no higher power of `X₀` occurs. Over an
infinite field some `x` satisfies `x₀ p_e(x) ≠ 0`, because `X₀ p_e` is a nonzero polynomial. For
such `x` the sheared polynomial has a unit leading coefficient in `X₀`. This is the change of
variables (3.2) in M. Aschenbrenner, *Ideal membership in polynomial rings over the integers*,
J. Amer. Math. Soc. 17 (2004), 407-441, §3.
-/

namespace OpenTanuki.Hermann

open MvPolynomial

variable {F : Type*} [Field F]

/-- A substitution that maps every variable to a homogeneous polynomial of degree `1` does not
raise the total degree. -/
theorem totalDegree_aeval_le_of_isHomogeneous {σ τ : Type*} (g : σ → MvPolynomial τ F)
    (hg : ∀ i, (g i).IsHomogeneous 1) (p : MvPolynomial σ F) :
    (aeval g p).totalDegree ≤ p.totalDegree := by
  conv_lhs => rw [← sum_homogeneousComponent p]
  rw [map_sum]
  apply totalDegree_finsetSum_le
  intro k hk
  have h := ((homogeneousComponent_isHomogeneous k p).aeval g hg).totalDegree_le
  rw [Finset.mem_range] at hk
  omega

/-- The homogeneous component of top degree of a nonzero polynomial is nonzero. -/
theorem homogeneousComponent_totalDegree_ne_zero {σ : Type*} {p : MvPolynomial σ F}
    (hp : p ≠ 0) : homogeneousComponent p.totalDegree p ≠ 0 := by
  obtain ⟨s, hs, hsdeg⟩ := Finset.exists_mem_eq_sup p.support (support_nonempty.mpr hp)
    (fun s => s.sum fun _ e => e)
  intro h
  have hc : (homogeneousComponent p.totalDegree p).coeff s = 0 := by rw [h]; rfl
  have hdeg : s.degree = p.totalDegree := by rw [totalDegree, hsdeg]; rfl
  simp only [coeff_homogeneousComponent, hdeg, ↓reduceIte] at hc
  exact (mem_support_iff.mp hs) hc

/-- Substituting `X_i ↦ x_i T` into a polynomial `p` gives a polynomial in one variable `T` whose
coefficient of `T^k` is the value at `x` of the homogeneous component of `p` of degree `k`. -/
theorem coeff_aeval_C_mul_X {σ : Type*} (x : σ → F) (p : MvPolynomial σ F) (k : ℕ) :
    (aeval (fun i => Polynomial.C (x i) * Polynomial.X) p).coeff k =
      eval x (homogeneousComponent k p) := by
  induction p using MvPolynomial.induction_on' with
  | monomial s a =>
    rw [homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).mpr
      (isHomogeneous_monomial a rfl)), aeval_monomial]
    have hprod : (s.prod fun i e => (Polynomial.C (x i) * Polynomial.X) ^ e) =
        Polynomial.C (s.prod fun i e => x i ^ e) * Polynomial.X ^ s.degree := by
      simp only [Finsupp.prod, mul_pow, Finset.prod_mul_distrib, ← Polynomial.C_pow,
        ← map_prod, Finset.prod_pow_eq_pow_sum]
      rfl
    rw [hprod, Polynomial.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
      ← mul_assoc, ← Polynomial.C_mul, Polynomial.coeff_C_mul_X_pow]
    split_ifs <;> simp [eval_monomial]
  | add p q hp hq => simp [hp, hq]

/-- The images of the variables under the shear substitution with parameters `x`: the variable
`X₀` goes to `x₀ X₀` and the variable `X_i`, for `i ≠ 0`, goes to `X_i + x_i X₀`. -/
noncomputable def shearImage {n : ℕ} (x : Fin (n + 1) → F) (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) F :=
  if i = 0 then C (x 0) * X 0 else X i + C (x i) * X 0

/-- The shear substitution with parameters `x`, the algebra endomorphism of `F[X₀, ..., X_n]`
over `F` that maps `X₀` to `x₀ X₀` and `X_i` to `X_i + x_i X₀` for `i ≠ 0`. -/
noncomputable def shear {n : ℕ} (x : Fin (n + 1) → F) :
    MvPolynomial (Fin (n + 1)) F →ₐ[F] MvPolynomial (Fin (n + 1)) F :=
  aeval (shearImage x)

/-- The parameters `x₀⁻¹` and `-x_i x₀⁻¹` of the shear inverse to the shear with parameters
`x`. -/
noncomputable def shearInv {n : ℕ} (x : Fin (n + 1) → F) : Fin (n + 1) → F :=
  fun i => if i = 0 then (x 0)⁻¹ else -(x i * (x 0)⁻¹)

/-- The shear maps every variable to a homogeneous polynomial of degree `1`. -/
theorem shearImage_isHomogeneous {n : ℕ} (x : Fin (n + 1) → F) (i : Fin (n + 1)) :
    (shearImage x i).IsHomogeneous 1 := by
  unfold shearImage
  split_ifs
  · exact (isHomogeneous_X F 0).C_mul _
  · exact (isHomogeneous_X F i).add ((isHomogeneous_X F 0).C_mul _)

/-- The shear does not raise the total degree. -/
theorem totalDegree_shear_le {n : ℕ} (x : Fin (n + 1) → F) (p : MvPolynomial (Fin (n + 1)) F) :
    (shear x p).totalDegree ≤ p.totalDegree :=
  totalDegree_aeval_le_of_isHomogeneous _ (shearImage_isHomogeneous x) p

/-- The shear with parameters `shearInv x` is a right inverse of the shear with parameters `x`
when `x₀ ≠ 0`. -/
theorem shear_comp_shearInv {n : ℕ} (x : Fin (n + 1) → F) (hx : x 0 ≠ 0) :
    (shear x).comp (shear (shearInv x)) = AlgHom.id F _ := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, shear, aeval_X, AlgHom.id_apply]
  by_cases hi : i = 0
  · subst hi
    simp only [shearImage, shearInv, ↓reduceIte, map_mul, aeval_C, aeval_X, algebraMap_eq]
    rw [← mul_assoc, ← C_mul, inv_mul_cancel₀ hx, C_1, one_mul]
  · simp only [shearImage, shearInv, hi, ↓reduceIte, map_add, map_mul, aeval_C,
      aeval_X, algebraMap_eq]
    rw [add_assoc, ← mul_assoc, ← C_mul, ← add_mul, ← C_add]
    rw [show x i + -(x i * (x 0)⁻¹) * x 0 = 0 by
      rw [neg_mul, inv_mul_cancel_right₀ hx, add_neg_cancel], C_0, zero_mul, add_zero]

/-- The first inverse parameter is nonzero. -/
theorem shearInv_zero_ne_zero {n : ℕ} (x : Fin (n + 1) → F) (hx : x 0 ≠ 0) :
    shearInv x 0 ≠ 0 := by
  simpa [shearInv] using hx

/-- Inverting the parameters twice gives the original parameters. -/
theorem shearInv_shearInv {n : ℕ} (x : Fin (n + 1) → F) (hx : x 0 ≠ 0) :
    shearInv (shearInv x) = x := by
  funext i
  by_cases hi : i = 0
  · subst hi; simp [shearInv]
  · simp [shearInv, hi, inv_mul_cancel_right₀ hx]

/-- The shear with parameters `x`, for `x₀ ≠ 0`, as an algebra automorphism of
`F[X₀, ..., X_n]` over `F`. Its inverse is the shear with parameters `shearInv x`. -/
noncomputable def shearEquiv {n : ℕ} (x : Fin (n + 1) → F) (hx : x 0 ≠ 0) :
    MvPolynomial (Fin (n + 1)) F ≃ₐ[F] MvPolynomial (Fin (n + 1)) F :=
  AlgEquiv.ofAlgHom (shear x) (shear (shearInv x)) (shear_comp_shearInv x hx) (by
    have h := shear_comp_shearInv (shearInv x) (shearInv_zero_ne_zero x hx)
    rwa [shearInv_shearInv x hx] at h)

/-- Viewed as a polynomial in `X₀`, a constant `a` is the constant polynomial `a`. -/
theorem finSuccEquiv_C_eq {n : ℕ} (a : F) :
    finSuccEquiv F n (C a) = Polynomial.C (C a) := by
  rw [finSuccEquiv_apply]; simp

/-- Setting `X₁, ..., X_n` to `0` after the shear with parameters `x` is the substitution
`X_i ↦ x_i T`, where `T` stands for `X₀`. -/
theorem mapAlgHom_finSuccEquiv_shear {n : ℕ} (x : Fin (n + 1) → F) :
    (Polynomial.mapAlgHom (aeval (0 : Fin n → F))).comp
        ((finSuccEquiv F n).toAlgHom.comp (shear x)) =
      aeval (fun i => Polynomial.C (x i) * Polynomial.X) := by
  apply MvPolynomial.algHom_ext
  intro i
  simp only [AlgHom.comp_apply, shear, aeval_X]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [shearImage, finSuccEquiv_X_zero, finSuccEquiv_C_eq, Polynomial.coe_mapAlgHom]
  · simp [shearImage, Fin.succ_ne_zero, finSuccEquiv_X_zero, finSuccEquiv_X_succ,
      finSuccEquiv_C_eq, Polynomial.coe_mapAlgHom]

/-- Over an infinite field, every nonzero polynomial becomes, after a suitable shear, a polynomial
in `X₀` over `F[X₁, ..., X_n]` whose leading coefficient is a unit. -/
theorem exists_shear_isUnit_leadingCoeff [Infinite F] {n : ℕ}
    {p : MvPolynomial (Fin (n + 1)) F} (hp : p ≠ 0) :
    ∃ x : Fin (n + 1) → F, x 0 ≠ 0 ∧
      IsUnit (finSuccEquiv F n (shear x p)).leadingCoeff := by
  set e := p.totalDegree
  set h := homogeneousComponent e p
  have hh : h ≠ 0 := homogeneousComponent_totalDegree_ne_zero hp
  have hXh : X 0 * h ≠ 0 := mul_ne_zero (X_ne_zero 0) hh
  obtain ⟨x, hx⟩ : ∃ x, eval x (X 0 * h) ≠ 0 := by
    by_contra! hall
    exact hXh (MvPolynomial.funext fun x => by simpa using hall x)
  rw [eval_mul, eval_X] at hx
  have hx0 : x 0 ≠ 0 := left_ne_zero_of_mul hx
  have hxh : eval x h ≠ 0 := right_ne_zero_of_mul hx
  refine ⟨x, hx0, ?_⟩
  set P := finSuccEquiv F n (shear x p)
  have hdeg : P.natDegree ≤ e := by
    rw [natDegree_finSuccEquiv]
    exact (degreeOf_le_totalDegree _ 0).trans (totalDegree_shear_le x p)
  have hconst : P.coeff e = C (constantCoeff (P.coeff e)) := by
    by_cases hc : P.coeff e = 0
    · rw [hc]; simp
    · have h1 : (P.coeff e).totalDegree + e ≤ (shear x p).totalDegree :=
        totalDegree_coeff_finSuccEquiv_add_le (shear x p) e hc
      have h2 := totalDegree_shear_le x p
      exact totalDegree_eq_zero_iff_eq_C.mp (by omega)
  have hval : constantCoeff (P.coeff e) = eval x h := by
    have h1 := congrArg (fun f => (f p).coeff e) (mapAlgHom_finSuccEquiv_shear x)
    simp only [AlgHom.comp_apply, Polynomial.coe_mapAlgHom, Polynomial.coeff_map,
      coeff_aeval_C_mul_X] at h1
    rw [← h1]
    simp [P]
  have hcoeff : P.coeff e ≠ 0 := by
    rw [hconst, hval, Ne, C_eq_zero]
    exact hxh
  have hnat : P.natDegree = e := Polynomial.natDegree_eq_of_le_of_coeff_ne_zero hdeg hcoeff
  rw [Polynomial.leadingCoeff, hnat, hconst, hval]
  exact (isUnit_iff_ne_zero.mpr hxh).map C

end OpenTanuki.Hermann
