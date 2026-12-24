import OpenTanuki.RepresentationTheory.SO3
import OpenTanuki.RepresentationTheory.Matrix
import OpenTanuki.AlgebraicGroups.Coverings

/-! Wigner D-matrices as polynomial maps.

For SU(2), the matrix of the substitution action of a 2 × 2 matrix `g` on binary forms of degree
`n` in the monomial basis has entries that are homogeneous integer polynomials of degree `n` in
the four entries of `g`; it is multiplicative for all matrices over every commutative ring. For
SO(3), the matrix of `p ↦ p(gᵀx)` on harmonic polynomials of degree `l` in the rational basis of
solid harmonics has entries that are homogeneous rational polynomials of degree `l` in the nine
entries of `g`; evaluated at a special orthogonal matrix over a field of characteristic zero it is
the matrix of the representation, so it is multiplicative on the group.

In quaternion coordinates, over a commutative ring containing a square root `i` of minus one, the
quaternion `a + bi + cj + dk` has the complex matrix `[[a + bi, -(c + di)], [c - di, a - bi]]`,
an algebra homomorphism from the quaternions; the Wigner D-matrix of spin `n/2` composed with it
has entries that are homogeneous polynomials of degree `n` in `a, b, c, d` and is multiplicative
for all quaternions. The Wigner D-matrix of SO(3) for degree `l` composed with the catalogue's
quaternion rotation matrix, the covering `SU(2) → SO(3)`, has entries that are homogeneous
rational polynomials of degree `2l` in `a, b, c, d` and is multiplicative on unit quaternions.
Since `-1` acts on binary forms of degree `n` by `(-1)ⁿ` while `±q` cover the same rotation, the
spin `n/2` representation of the unit quaternions does not factor through SO(3) for odd `n`. -/

namespace OpenTanuki.RepresentationTheory

open MvPolynomial Module
open scoped Matrix

section Generic

variable {R S σ : Type*} [CommRing R] [CommRing S] [Fintype σ]

/-- Linear substitution commutes with applying a ring homomorphism to the coefficients. -/
theorem map_linearSubst (φ : R →+* S) (A : Matrix σ σ R) (p : MvPolynomial σ R) :
    map φ (linearSubst A p) = linearSubst (A.map φ) (map φ p) := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, linearSubst_X, map_X, map_sum, map_C, Matrix.map_apply]

end Generic

/-- The generic `d × d` matrix with an independent variable for each entry. -/
noncomputable def genericMatrix (R : Type*) [CommRing R] (d : ℕ) :
    Matrix (Fin d) (Fin d) (MvPolynomial (Fin d × Fin d) R) :=
  Matrix.of fun a b => X (a, b)

theorem genericMatrix_map_aeval {R K : Type*} [CommRing R] [CommRing K] [Algebra R K] {d : ℕ}
    (g : Matrix (Fin d) (Fin d) K) :
    (genericMatrix R d).map (aeval fun ab : Fin d × Fin d => g ab.1 ab.2) = g := by
  ext a b
  simp [genericMatrix]

section SU2

/-- The Wigner D-matrix of spin `n/2` as integer polynomials in the entries `g₀₀, g₀₁, g₁₀, g₁₁`
of a 2 × 2 matrix: the coefficients of the monomials of `(x, y) ↦ (x, y) g` applied to
`x^j y^(n-j)`. -/
noncomputable def wignerSU2 (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin 2 × Fin 2) ℤ) :=
  Matrix.of fun i j =>
    (linearSubst (genericMatrix ℤ 2) (map (algebraMap ℤ _) (SU2Rep.monomialForm ℤ n j))).coeff
      (SU2Rep.exponent n i)

/-- Evaluating the Wigner D-matrix at a matrix gives the matrix of its substitution action in the
monomial basis. -/
theorem aeval_wignerSU2 {K : Type*} [CommRing K] (n : ℕ) (g : Matrix (Fin 2) (Fin 2) K) :
    (wignerSU2 n).map (aeval fun ab : Fin 2 × Fin 2 => g ab.1 ab.2) =
      MatrixRep.ofRepresentation (SU2Rep.monomialBasis K n) (substRepresentation n) g := by
  ext i j
  rw [Matrix.map_apply, MatrixRep.ofRepresentation_apply, SU2Rep.monomialBasis_repr,
    substRepresentation_apply_coe, SU2Rep.monomialBasis_apply, wignerSU2, Matrix.of_apply]
  have h := map_linearSubst (aeval fun ab : Fin 2 × Fin 2 => g ab.1 ab.2).toRingHom
    (genericMatrix ℤ 2) (map (algebraMap ℤ _) (SU2Rep.monomialForm ℤ n j))
  have h2 := congrArg (fun q => q.coeff (SU2Rep.exponent n i)) h
  simp only [coeff_map] at h2
  rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at h2
  rw [h2]
  have hg : (genericMatrix ℤ 2).map (aeval fun ab : Fin 2 × Fin 2 => g ab.1 ab.2) = g :=
    genericMatrix_map_aeval g
  have hm : map ((aeval fun ab : Fin 2 × Fin 2 => g ab.1 ab.2 :
      MvPolynomial (Fin 2 × Fin 2) ℤ →ₐ[ℤ] K) : MvPolynomial (Fin 2 × Fin 2) ℤ →+* K)
      (map (algebraMap ℤ (MvPolynomial (Fin 2 × Fin 2) ℤ)) (SU2Rep.monomialForm ℤ n j)) =
      SU2Rep.monomialForm K n j := by
    simp [SU2Rep.monomialForm, map_monomial]
  rw [hg, hm]

/-- The Wigner D-matrices of SU(2) are multiplicative for all 2 × 2 matrices over every
commutative ring. -/
theorem aeval_wignerSU2_mul {K : Type*} [CommRing K] (n : ℕ) (g h : Matrix (Fin 2) (Fin 2) K) :
    (wignerSU2 n).map (aeval fun ab : Fin 2 × Fin 2 => (g * h) ab.1 ab.2) =
      (wignerSU2 n).map (aeval fun ab : Fin 2 × Fin 2 => g ab.1 ab.2) *
        (wignerSU2 n).map (aeval fun ab : Fin 2 × Fin 2 => h ab.1 ab.2) := by
  rw [aeval_wignerSU2, aeval_wignerSU2, aeval_wignerSU2, map_mul]

end SU2

section BaseChange

variable {K : Type*} [Field K] [CharZero K]

theorem map_sectoral (m : ℕ) :
    map (algebraMap ℚ K) (cosPoly m) = cosPoly m ∧ map (algebraMap ℚ K) (sinPoly m) = sinPoly m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [cosPoly_succ, sinPoly_succ, cosPoly_succ, sinPoly_succ]
    simp only [map_sub, map_add, map_mul, map_X, ih.1, ih.2, and_self]

theorem map_zonalCoeff (n m k : ℕ) :
    algebraMap ℚ K (zonalCoeff n m k) = zonalCoeff n m k := by
  simp [zonalCoeff]

theorem map_zonalPoly (n m : ℕ) :
    map (algebraMap ℚ K) (zonalPoly n m) = zonalPoly n m := by
  simp only [zonalPoly, map_sum, map_monomial, map_zonalCoeff]

theorem map_zsSubst (P : MvPolynomial (Fin 2) ℚ) :
    map (algebraMap ℚ K) (zsSubst P) = zsSubst (map (algebraMap ℚ K) P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, hp, map_X]
    fin_cases i <;> simp

theorem map_solidHarmonic (l : ℕ) (j : Fin (2 * l + 1)) :
    map (algebraMap ℚ K) (solidHarmonic l j) = solidHarmonic l j := by
  unfold solidHarmonic cosHarmonic sinHarmonic
  split_ifs <;> simp only [map_mul, map_zsSubst, map_zonalPoly, (map_sectoral _).1,
    (map_sectoral _).2]

end BaseChange

namespace SO3Rep

section Wigner

variable {K : Type*} [Field K] [CharZero K]

/-- The index set of the coefficients that determine a harmonic polynomial of degree `l`. -/
abbrev LowIndex (l : ℕ) := Fin (l + 1) ⊕ Fin l

/-- The exponents `x^a y^(l-a)` and `x^a y^(l-1-a) z` of the low coefficients. -/
noncomputable def lowExponent (l : ℕ) : LowIndex l → (Fin 3 →₀ ℕ)
  | Sum.inl a => ex3 a (l - a) 0
  | Sum.inr a => ex3 a (l - 1 - a) 1

omit [CharZero K] in
theorem lowCoeffs_apply (l : ℕ) (p : MvPolynomial (Fin 3) K) (s : LowIndex l) :
    lowCoeffs l p s = p.coeff (lowExponent l s) := by
  cases s <;> rfl

/-- The matrix of low coefficients of the rational basis of solid harmonics. -/
noncomputable def lowMatrix (l : ℕ) : Matrix (LowIndex l) (Fin (2 * l + 1)) ℚ :=
  fun s j => (solidHarmonic l j).coeff (lowExponent l s)

theorem ker_lowMatrix (l : ℕ) : LinearMap.ker (lowMatrix l).mulVecLin = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro c hc
  have hsum : ∑ j, c j • solidHarmonic (K := ℚ) l j ∈ harmonicSubmodule ℚ l :=
    Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (solidHarmonic_mem l j)
  have hlow : lowCoeffs l (∑ j, c j • solidHarmonic (K := ℚ) l j) = 0 := by
    funext s
    have := congrFun hc s
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, lowMatrix,
      Pi.zero_apply] at this
    rw [lowCoeffs_apply, coeff_sum, Pi.zero_apply]
    simp only [coeff_smul, smul_eq_mul]
    rw [← this]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have h0 := eq_zero_of_lowCoeffs hsum hlow
  exact funext fun j => (Fintype.linearIndependent_iff.mp (linearIndependent_solidHarmonic l)) c h0 j

/-- A left inverse of the matrix of low coefficients. -/
noncomputable def lowInverse (l : ℕ) : Matrix (Fin (2 * l + 1)) (LowIndex l) ℚ :=
  LinearMap.toMatrix' (Classical.choose
    (LinearMap.exists_leftInverse_of_injective (lowMatrix l).mulVecLin (ker_lowMatrix l)))

theorem lowInverse_mul (l : ℕ) : lowInverse l * lowMatrix l = 1 := by
  have h := Classical.choose_spec
    (LinearMap.exists_leftInverse_of_injective (lowMatrix l).mulVecLin (ker_lowMatrix l))
  have h2 := congrArg LinearMap.toMatrix' h
  rw [LinearMap.toMatrix'_comp, LinearMap.toMatrix'_id] at h2
  have h3 : LinearMap.toMatrix' (lowMatrix l).mulVecLin = lowMatrix l :=
    LinearMap.toMatrix'_toLin' _
  rw [h3] at h2
  exact h2

/-- The Wigner D-matrix of SO(3) for degree `l` as rational polynomials in the nine entries of a
3 × 3 matrix, in the rational basis of solid harmonics. -/
noncomputable def wignerSO3 (l : ℕ) :
    Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) (MvPolynomial (Fin 3 × Fin 3) ℚ) :=
  Matrix.of fun i j => ∑ s, C (lowInverse l i s) *
    (linearSubst (genericMatrix ℚ 3) (map (algebraMap ℚ _) (solidHarmonic l j))).coeff
      (lowExponent l s)

theorem aeval_coeff_linearSubst (g : Matrix (Fin 3) (Fin 3) K) (p : MvPolynomial (Fin 3) ℚ)
    (e : Fin 3 →₀ ℕ) :
    aeval (fun ab : Fin 3 × Fin 3 => g ab.1 ab.2)
        ((linearSubst (genericMatrix ℚ 3) (map (algebraMap ℚ _) p)).coeff e) =
      (linearSubst g (map (algebraMap ℚ K) p)).coeff e := by
  have h := map_linearSubst ((aeval fun ab : Fin 3 × Fin 3 => g ab.1 ab.2 :
    MvPolynomial (Fin 3 × Fin 3) ℚ →ₐ[ℚ] K) : MvPolynomial (Fin 3 × Fin 3) ℚ →+* K)
    (genericMatrix ℚ 3) (map (algebraMap ℚ _) p)
  have h2 := congrArg (fun q => q.coeff e) h
  simp only [coeff_map] at h2
  rw [RingHom.coe_coe] at h2
  rw [h2, show (genericMatrix ℚ 3).map (aeval fun ab : Fin 3 × Fin 3 => g ab.1 ab.2) = g from
    genericMatrix_map_aeval g, map_map]
  rw [RingHom.ext_rat (((aeval fun ab : Fin 3 × Fin 3 => g ab.1 ab.2 :
    MvPolynomial (Fin 3 × Fin 3) ℚ →ₐ[ℚ] K) : MvPolynomial (Fin 3 × Fin 3) ℚ →+* K).comp
      (algebraMap ℚ (MvPolynomial (Fin 3 × Fin 3) ℚ))) (algebraMap ℚ K)]

/-- Evaluated at a special orthogonal matrix over a field of characteristic zero, the Wigner
D-matrix is the matrix of the representation in the rational basis. -/
theorem aeval_wignerSO3 (l : ℕ) (g : Matrix.specialOrthogonalGroup (Fin 3) K) :
    (wignerSO3 l).map (aeval fun ab : Fin 3 × Fin 3 => (g : Matrix (Fin 3) (Fin 3) K) ab.1 ab.2) =
      MatrixRep.ofRepresentation (basis K l) (representation K l) g := by
  ext i j
  rw [Matrix.map_apply, MatrixRep.ofRepresentation_apply, wignerSO3, Matrix.of_apply, map_sum]
  simp only [map_mul, aeval_C, aeval_coeff_linearSubst, map_solidHarmonic]
  set c := (basis K l).repr (representation K l g (basis K l j))
  have hsum : linearSubst (g : Matrix (Fin 3) (Fin 3) K) (solidHarmonic l j) =
      ∑ k, c k • solidHarmonic l k := by
    have h := (basis K l).sum_repr (representation K l g (basis K l j))
    have h' := congrArg Subtype.val h
    simp only [Submodule.coe_sum, Submodule.coe_smul, basis_apply,
      representation_apply_coe] at h'
    exact h'.symm
  rw [hsum]
  simp only [coeff_sum, coeff_smul, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hL (k : Fin (2 * l + 1)) (s : LowIndex l) :
      (solidHarmonic (K := K) l k).coeff (lowExponent l s) = (lowMatrix l s k : K) := by
    rw [lowMatrix, ← map_solidHarmonic (K := K), coeff_map]
    rfl
  simp only [hL]
  have hinv := congrArg (fun A : Matrix _ _ ℚ => (A i : Fin (2 * l + 1) → ℚ)) (lowInverse_mul l)
  calc ∑ k, ∑ s, algebraMap ℚ K (lowInverse l i s) * (c k * (lowMatrix l s k : K))
      = ∑ k, (((lowInverse l * lowMatrix l) i k : ℚ) : K) * c k := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Matrix.mul_apply, Rat.cast_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Rat.cast_mul, eq_ratCast]
        ring
    _ = c i := by
        rw [lowInverse_mul]
        simp only [Matrix.one_apply]
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hk
          simp [Ne.symm hk]
        · simp

/-- The Wigner D-matrices of SO(3) are multiplicative on the special orthogonal group. -/
theorem aeval_wignerSO3_mul (l : ℕ) (g h : Matrix.specialOrthogonalGroup (Fin 3) K) :
    (wignerSO3 l).map
        (aeval fun ab : Fin 3 × Fin 3 => ((g * h : Matrix.specialOrthogonalGroup (Fin 3) K) :
          Matrix (Fin 3) (Fin 3) K) ab.1 ab.2) =
      (wignerSO3 l).map (aeval fun ab : Fin 3 × Fin 3 => (g : Matrix (Fin 3) (Fin 3) K) ab.1 ab.2) *
        (wignerSO3 l).map (aeval fun ab : Fin 3 × Fin 3 => (h : Matrix (Fin 3) (Fin 3) K) ab.1 ab.2) := by
  rw [aeval_wignerSO3, aeval_wignerSO3, aeval_wignerSO3, map_mul]

end Wigner

end SO3Rep

section Degree

variable {R : Type*} [CommRing R] {d : ℕ}

/-- Every coefficient of `P` is a homogeneous polynomial of degree `e` in the entries of the
generic matrix. -/
def CoeffHomogeneous (P : MvPolynomial (Fin d) (MvPolynomial (Fin d × Fin d) R)) (e : ℕ) :
    Prop :=
  ∀ m, (P.coeff m).IsHomogeneous e

theorem CoeffHomogeneous.add {P Q : MvPolynomial (Fin d) (MvPolynomial (Fin d × Fin d) R)}
    {e : ℕ} (hP : CoeffHomogeneous P e) (hQ : CoeffHomogeneous Q e) :
    CoeffHomogeneous (P + Q) e := fun m => by
  simp only [AddMonoidAlgebra.coeff_add, Finsupp.coe_add, Pi.add_apply]
  exact (hP m).add (hQ m)

theorem CoeffHomogeneous.mul {P Q : MvPolynomial (Fin d) (MvPolynomial (Fin d × Fin d) R)}
    {e f : ℕ} (hP : CoeffHomogeneous P e) (hQ : CoeffHomogeneous Q f) :
    CoeffHomogeneous (P * Q) (e + f) := fun m => by
  classical
  rw [coeff_mul]
  exact IsHomogeneous.sum _ _ _ fun x _ => (hP x.1).mul (hQ x.2)

theorem coeffHomogeneous_one :
    CoeffHomogeneous (1 : MvPolynomial (Fin d) (MvPolynomial (Fin d × Fin d) R)) 0 := fun m => by
  classical
  rw [coeff_one]
  split_ifs
  · exact isHomogeneous_one _ _
  · exact isHomogeneous_zero _ _ _

theorem coeffHomogeneous_C_mul {P : MvPolynomial (Fin d) (MvPolynomial (Fin d × Fin d) R)}
    {e : ℕ} (c : R) (hP : CoeffHomogeneous P e) : CoeffHomogeneous (C (C c) * P) e := fun m => by
  rw [coeff_C_mul]
  simpa using (isHomogeneous_C _ c).mul (hP m)

/-- The linear form `∑ⱼ gⱼᵢ xⱼ` substituted for `xᵢ` has coefficients of degree one. -/
theorem coeffHomogeneous_linear (i : Fin d) :
    CoeffHomogeneous (∑ j, C (genericMatrix R d j i) * X j :
      MvPolynomial (Fin d) (MvPolynomial (Fin d × Fin d) R)) 1 := fun m => by
  classical
  rw [coeff_sum]
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  rw [coeff_C_mul, coeff_X]
  split_ifs
  · simpa [genericMatrix] using isHomogeneous_X R (j, i)
  · simpa using isHomogeneous_zero _ _ 1

theorem coeffHomogeneous_prod (t : Finset (Fin d)) (f : Fin d → ℕ) :
    CoeffHomogeneous (∏ i ∈ t, (∑ j, C (genericMatrix R d j i) * X j) ^ f i :
      MvPolynomial (Fin d) (MvPolynomial (Fin d × Fin d) R)) (∑ i ∈ t, f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simpa using coeffHomogeneous_one
  | insert a t ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine CoeffHomogeneous.mul ?_ ih
    induction f a with
    | zero => simpa using coeffHomogeneous_one
    | succ n ihn =>
      rw [pow_succ]
      exact ihn.mul (coeffHomogeneous_linear a)

/-- Substituting the generic linear change of variables into a homogeneous polynomial of degree
`n` gives coefficients that are homogeneous of degree `n` in the entries of the matrix. -/
theorem coeffHomogeneous_linearSubst {p : MvPolynomial (Fin d) R} {n : ℕ}
    (hp : p.IsHomogeneous n) :
    CoeffHomogeneous (linearSubst (genericMatrix R d) (map (algebraMap R _) p)) n := by
  classical
  rw [p.as_sum, map_sum, map_sum]
  have hsum : ∀ (s : Finset (Fin d →₀ ℕ)), (∀ α ∈ s, Finsupp.degree α = n) →
      CoeffHomogeneous (∑ α ∈ s, linearSubst (genericMatrix R d)
        (map (algebraMap R (MvPolynomial (Fin d × Fin d) R)) (monomial α (p.coeff α)))) n := by
    intro s hs
    induction s using Finset.induction_on with
    | empty => exact fun m => by simpa using isHomogeneous_zero _ _ n
    | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine CoeffHomogeneous.add ?_ (ih fun α hα => hs α (Finset.mem_insert_of_mem hα))
      rw [map_monomial, linearSubst, aeval_monomial]
      have hdeg := hs a (Finset.mem_insert_self a s)
      have h := coeffHomogeneous_C_mul (p.coeff a) (coeffHomogeneous_prod (R := R) a.support a)
      have hdeg' : ∑ i ∈ a.support, a i = n := by rw [← hdeg]; rfl
      rw [hdeg'] at h
      simpa [Finsupp.prod] using h
  exact hsum _ fun α hα => by
    have := hp (mem_support_iff.mp hα)
    rw [Finsupp.degree_eq_weight_one]
    exact this

/-- The entries of the Wigner D-matrix of spin `n/2` are homogeneous integer polynomials of degree
`n` in the four entries of the matrix. -/
theorem isHomogeneous_wignerSU2 (n : ℕ) (i j : Fin (n + 1)) : (wignerSU2 n i j).IsHomogeneous n := by
  rw [wignerSU2, Matrix.of_apply]
  exact coeffHomogeneous_linearSubst (SU2Rep.isHomogeneous_monomialForm ℤ n j) _

/-- The entries of the Wigner D-matrix of SO(3) for degree `l` are homogeneous rational polynomials
of degree `l` in the nine entries of the matrix. -/
theorem isHomogeneous_wignerSO3 (l : ℕ) (i j : Fin (2 * l + 1)) :
    (SO3Rep.wignerSO3 l i j).IsHomogeneous l := by
  rw [SO3Rep.wignerSO3, Matrix.of_apply]
  refine IsHomogeneous.sum _ _ _ fun s _ => ?_
  simpa using (isHomogeneous_C _ _).mul (coeffHomogeneous_linearSubst
    (mem_harmonicSubmodule.mp (solidHarmonic_mem (K := ℚ) l j)).1 (SO3Rep.lowExponent l s))

end Degree

section Quaternion

open Quaternion

variable {K : Type*} [CommRing K]

/-- The complex `2 × 2` matrix `[[a + bi, -(c + di)], [c - di, a - bi]]` of the quaternion
`a + bi + cj + dk`, for an element `i` of the coefficient ring. -/
def quaternionComplexMatrix (i : K) (q : ℍ[K]) : Matrix (Fin 2) (Fin 2) K :=
  !![q.re + i * q.imI, -(q.imJ + i * q.imK); q.imJ - i * q.imK, q.re - i * q.imI]

/-- For a square root `i` of minus one, the complex matrix of quaternions is multiplicative. -/
theorem quaternionComplexMatrix_mul {i : K} (hi : i * i = -1) (q r : ℍ[K]) :
    quaternionComplexMatrix i (q * r) = quaternionComplexMatrix i q * quaternionComplexMatrix i r := by
  have h2 : i ^ 2 = -1 := by rw [sq, hi]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [quaternionComplexMatrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;>
    simp only [h2] <;> ring

theorem quaternionComplexMatrix_one (i : K) : quaternionComplexMatrix i 1 = 1 := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [quaternionComplexMatrix]

omit [CommRing K] in
theorem aeval_aeval_comp {R A B σ τ : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A]
    [Algebra R B] [Algebra A B] [IsScalarTower R A B] (g : σ → MvPolynomial τ A) (x : τ → B)
    (p : MvPolynomial σ R) :
    aeval x (aeval g p) = aeval (fun s => aeval x (g s)) p := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, IsScalarTower.algebraMap_apply R A (MvPolynomial τ A) a,
      MvPolynomial.algebraMap_eq, aeval_C, ← IsScalarTower.algebraMap_apply]
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p s hp => simp only [map_mul, hp, aeval_X]

/-- The generic quaternion with coordinates `X 0, X 1, X 2, X 3`. -/
noncomputable def genericQuaternion (K : Type*) [CommRing K] : ℍ[MvPolynomial (Fin 4) K] :=
  ⟨X 0, X 1, X 2, X 3⟩

/-- The Wigner D-matrix of spin `n/2` in quaternion coordinates: the entries of the Wigner
D-matrix at the complex matrix of the quaternion `a + bi + cj + dk`, as polynomials in
`a = X 0, b = X 1, c = X 2, d = X 3` over a commutative ring containing `i`. -/
noncomputable def wignerSU2Quat (i : K) (n : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) (MvPolynomial (Fin 4) K) :=
  (wignerSU2 n).map (aeval fun ab : Fin 2 × Fin 2 =>
    quaternionComplexMatrix (C i) (genericQuaternion K) ab.1 ab.2)

theorem aeval_quaternionComplexMatrix (i : K) (q : ℍ[K]) (a b : Fin 2) :
    aeval ![q.re, q.imI, q.imJ, q.imK]
        (quaternionComplexMatrix (C i) (genericQuaternion K) a b) =
      quaternionComplexMatrix i q a b := by
  fin_cases a <;> fin_cases b <;> simp [quaternionComplexMatrix, genericQuaternion]

/-- Evaluated at the coordinates of a quaternion, the Wigner D-matrix in quaternion coordinates is
the matrix of the substitution action of the complex matrix of the quaternion on binary forms. -/
theorem aeval_wignerSU2Quat (i : K) (n : ℕ) (q : ℍ[K]) :
    (wignerSU2Quat i n).map (aeval ![q.re, q.imI, q.imJ, q.imK]) =
      (wignerSU2 n).map (aeval fun ab : Fin 2 × Fin 2 => quaternionComplexMatrix i q ab.1 ab.2) := by
  ext a b
  simp only [wignerSU2Quat, Matrix.map_apply]
  rw [aeval_aeval_comp]
  simp only [aeval_quaternionComplexMatrix]

/-- The entries of the Wigner D-matrix of spin `n/2` in quaternion coordinates are homogeneous
polynomials of degree `n` in the four coordinates. -/
theorem isHomogeneous_wignerSU2Quat (i : K) (n : ℕ) (a b : Fin (n + 1)) :
    (wignerSU2Quat i n a b).IsHomogeneous n := by
  have h := (isHomogeneous_wignerSU2 n a b).aeval (fun ab : Fin 2 × Fin 2 =>
    quaternionComplexMatrix (C i) (genericQuaternion K) ab.1 ab.2) (n := 1) fun ab => by
      obtain ⟨a, b⟩ := ab
      fin_cases a <;> fin_cases b <;>
        simp only [quaternionComplexMatrix, genericQuaternion, Fin.zero_eta, Fin.mk_one,
          Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.empty_val', Matrix.cons_val_fin_one]
      · exact (isHomogeneous_X K 0).add ((isHomogeneous_X K 1).C_mul i)
      · exact ((isHomogeneous_X K 2).add ((isHomogeneous_X K 3).C_mul i)).neg
      · exact (isHomogeneous_X K 2).sub ((isHomogeneous_X K 3).C_mul i)
      · exact (isHomogeneous_X K 0).sub ((isHomogeneous_X K 1).C_mul i)
  rwa [one_mul] at h

/-- The Wigner D-matrices of SU(2) in quaternion coordinates are multiplicative for all
quaternions, in particular on the unit quaternions. -/
theorem aeval_wignerSU2Quat_mul {i : K} (hi : i * i = -1) (n : ℕ) (q r : ℍ[K]) :
    (wignerSU2Quat i n).map (aeval ![(q * r).re, (q * r).imI, (q * r).imJ, (q * r).imK]) =
      (wignerSU2Quat i n).map (aeval ![q.re, q.imI, q.imJ, q.imK]) *
        (wignerSU2Quat i n).map (aeval ![r.re, r.imI, r.imJ, r.imK]) := by
  rw [aeval_wignerSU2Quat, aeval_wignerSU2Quat, aeval_wignerSU2Quat,
    quaternionComplexMatrix_mul hi, aeval_wignerSU2_mul]

end Quaternion

section QuaternionSO3

open Quaternion AlgebraicGroups

variable {K : Type*} [Field K] [CharZero K]

/-- The quaternion rotation matrix is multiplicative: `v ↦ (qr) v (qr)‾` is the composite of the
two sandwich maps. -/
theorem rotation_mul {S : Type*} [CommRing S] (q r : ℍ[S]) :
    Spin3.rotation (q * r) = Spin3.rotation q * Spin3.rotation r := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Spin3.rotation, Catalogue.quaternionRotationMatrix, vecOfMatrix, Matrix.mul_apply,
      Fin.sum_univ_three] <;> ring

/-- The quaternion rotation matrix of a unit quaternion is special orthogonal. -/
theorem rotation_mem_specialOrthogonalGroup {S : Type*} [CommRing S] {q : ℍ[S]}
    (hq : q * star q = 1) : Spin3.rotation q ∈ Matrix.specialOrthogonalGroup (Fin 3) S := by
  have hn : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    have h := congrArg (fun x : ℍ[S] => x.re) hq
    simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
      Quaternion.imK_star, Quaternion.re_one] at h
    linear_combination h
  refine Matrix.mem_specialOrthogonalGroup_iff.mpr ⟨(Matrix.mem_orthogonalGroup_iff' _ _).mpr ?_, ?_⟩
  · ext a b
    fin_cases a <;> fin_cases b <;>
      simp [Spin3.rotation, Catalogue.quaternionRotationMatrix, vecOfMatrix, Matrix.mul_apply,
        Fin.sum_univ_three] <;> first | ring1 |
        linear_combination (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 + 1) * hn
  · rw [Matrix.det_fin_three]
    simp [Spin3.rotation, Catalogue.quaternionRotationMatrix, vecOfMatrix]
    linear_combination ((q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) ^ 2 +
      (q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) + 1) * hn

/-- The Wigner D-matrix of SO(3) for degree `l` composed with the catalogue's quaternion rotation
matrix, as rational polynomials in the coordinates `X 0, X 1, X 2, X 3` of a quaternion. -/
noncomputable def wignerSO3Quat (l : ℕ) :
    Matrix (Fin (2 * l + 1)) (Fin (2 * l + 1)) (MvPolynomial (Fin 4) ℚ) :=
  (SO3Rep.wignerSO3 l).map (aeval fun ab : Fin 3 × Fin 3 =>
    Catalogue.quaternionRotationMatrix ℚ (finProdFinEquiv ab))

theorem aeval_quaternionRotationMatrix (q : ℍ[K]) (ab : Fin 3 × Fin 3) :
    aeval ![q.re, q.imI, q.imJ, q.imK]
        (Catalogue.quaternionRotationMatrix ℚ (finProdFinEquiv ab)) =
      Spin3.rotation q ab.1 ab.2 := by
  obtain ⟨a, b⟩ := ab
  fin_cases a <;> fin_cases b <;>
    simp [Spin3.rotation, Catalogue.quaternionRotationMatrix, vecOfMatrix]

theorem aeval_wignerSO3Quat (l : ℕ) (q : ℍ[K]) :
    (wignerSO3Quat l).map (aeval ![q.re, q.imI, q.imJ, q.imK]) =
      (SO3Rep.wignerSO3 l).map (aeval fun ab : Fin 3 × Fin 3 => Spin3.rotation q ab.1 ab.2) := by
  ext a b
  simp only [wignerSO3Quat, Matrix.map_apply]
  rw [aeval_aeval_comp]
  simp only [aeval_quaternionRotationMatrix]

/-- Evaluated at a unit quaternion, the Wigner D-matrix of SO(3) in quaternion coordinates is the
matrix, in the rational basis of solid harmonics, of the rotation that the quaternion covers. -/
theorem aeval_wignerSO3Quat_eq (l : ℕ) {q : ℍ[K]} (hq : q * star q = 1) :
    (wignerSO3Quat l).map (aeval ![q.re, q.imI, q.imJ, q.imK]) =
      MatrixRep.ofRepresentation (SO3Rep.basis K l) (representation K l)
        ⟨Spin3.rotation q, rotation_mem_specialOrthogonalGroup hq⟩ := by
  rw [aeval_wignerSO3Quat, ← SO3Rep.aeval_wignerSO3]

/-- The Wigner D-matrices of SO(3) in quaternion coordinates are multiplicative on unit
quaternions. -/
theorem aeval_wignerSO3Quat_mul (l : ℕ) {q r : ℍ[K]} (hq : q * star q = 1)
    (hr : r * star r = 1) :
    (wignerSO3Quat l).map (aeval ![(q * r).re, (q * r).imI, (q * r).imJ, (q * r).imK]) =
      (wignerSO3Quat l).map (aeval ![q.re, q.imI, q.imJ, q.imK]) *
        (wignerSO3Quat l).map (aeval ![r.re, r.imI, r.imJ, r.imK]) := by
  have hqr : (q * r) * star (q * r) = 1 := by
    rw [star_mul, mul_assoc, ← mul_assoc r, hr, one_mul, hq]
  rw [aeval_wignerSO3Quat_eq l hqr, aeval_wignerSO3Quat_eq l hq, aeval_wignerSO3Quat_eq l hr,
    ← map_mul]
  congr 1
  exact Subtype.ext (rotation_mul q r)

/-- The entries of the quaternion rotation matrix are homogeneous of degree two. -/
theorem isHomogeneous_quaternionRotationMatrix (i : Fin (3 * 3)) :
    (Catalogue.quaternionRotationMatrix ℚ i).IsHomogeneous 2 := by
  have hX (a b : Fin 4) : (X a * X b : MvPolynomial (Fin 4) ℚ).IsHomogeneous 2 :=
    (isHomogeneous_X ℚ a).mul (isHomogeneous_X ℚ b)
  have hsq (a : Fin 4) : (X a ^ 2 : MvPolynomial (Fin 4) ℚ).IsHomogeneous 2 :=
    isHomogeneous_X_pow a 2
  have h2 {p : MvPolynomial (Fin 4) ℚ} (hp : p.IsHomogeneous 2) : (2 * p).IsHomogeneous 2 := by
    rw [show (2 : MvPolynomial (Fin 4) ℚ) = C 2 from (map_ofNat C 2).symm]
    exact hp.C_mul 2
  obtain ⟨⟨a, b⟩, rfl⟩ := finProdFinEquiv.surjective i
  fin_cases a <;> fin_cases b <;>
    simp only [Catalogue.quaternionRotationMatrix, vecOfMatrix, Equiv.symm_apply_apply,
      Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.empty_val',
      Matrix.cons_val_fin_one, Matrix.head_cons, Matrix.tail_cons]
  all_goals first
    | exact (((hsq 0).add (hsq 1)).sub (hsq 2)).sub (hsq 3)
    | exact (((hsq 0).sub (hsq 1)).add (hsq 2)).sub (hsq 3)
    | exact (((hsq 0).sub (hsq 1)).sub (hsq 2)).add (hsq 3)
    | exact h2 ((hX _ _).sub (hX _ _))
    | exact h2 ((hX _ _).add (hX _ _))

/-- The entries of the Wigner D-matrix of SO(3) for degree `l` in quaternion coordinates are
homogeneous rational polynomials of degree `2l`. -/
theorem isHomogeneous_wignerSO3Quat (l : ℕ) (a b : Fin (2 * l + 1)) :
    (wignerSO3Quat l a b).IsHomogeneous (2 * l) :=
  (isHomogeneous_wignerSO3 l a b).aeval _ fun _ => isHomogeneous_quaternionRotationMatrix _

end QuaternionSO3

section HalfIntegerSpin

open Quaternion AlgebraicGroups

variable {K : Type*} [Field K] [CharZero K]

/-- The quaternions `q` and `-q` cover the same rotation. -/
theorem rotation_neg {S : Type*} [CommRing S] (q : ℍ[S]) : Spin3.rotation (-q) = Spin3.rotation q := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Spin3.rotation, Catalogue.quaternionRotationMatrix, vecOfMatrix]

/-- The quaternion `-1` acts on binary forms of degree `n` by `(-1)ⁿ`; for odd `n` the spin `n/2`
representation `q ↦ ρₙ(M(q))` of the unit quaternions therefore does not factor through the
covering `q ↦ rotation q` onto SO(3): the half-integer spins come from SU(2) and not from SO(3).
The argument uses only `M(±1) = ±1`, so it holds for every element `i`. -/
theorem not_exists_factor_rotation (i : K) {n : ℕ} (hn : Odd n) :
    ¬ ∃ σ : Matrix (Fin 3) (Fin 3) K → Module.End K (SU2Rep K n), ∀ q : ℍ[K], q * star q = 1 →
      substRepresentation n (quaternionComplexMatrix i q) = σ (Spin3.rotation q) := by
  rintro ⟨σ, hσ⟩
  have h1 := hσ 1 (by simp)
  have h2 := hσ (-1) (by simp)
  rw [rotation_neg, ← h1] at h2
  have hM : quaternionComplexMatrix i (-1 : ℍ[K]) = -1 := by
    ext a b
    fin_cases a <;> fin_cases b <;> simp [quaternionComplexMatrix]
  rw [hM, quaternionComplexMatrix_one] at h2
  have hx := congrArg (fun φ : Module.End K (SU2Rep K n) =>
    ((φ (SU2Rep.monomialBasis K n (Fin.last n)) : MvPolynomial (Fin 2) K))) h2
  simp only [substRepresentation_apply_coe, SU2Rep.monomialBasis_apply, SU2Rep.monomialForm_eq,
    Fin.val_last, Nat.sub_self, pow_zero, mul_one, linearSubst_one, AlgHom.id_apply] at hx
  rw [map_pow, linearSubst_X] at hx
  simp only [Fin.sum_univ_two, Matrix.neg_apply, Matrix.one_apply_eq,
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), neg_zero, map_neg, map_one, map_zero,
    neg_mul, one_mul, zero_mul, add_zero, neg_pow, hn.neg_one_pow] at hx
  have h0 := congrArg (eval ![(1 : K), 0]) hx
  simp at h0
  norm_num at h0

end HalfIntegerSpin

end OpenTanuki.RepresentationTheory
