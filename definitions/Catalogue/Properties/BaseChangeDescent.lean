import Catalogue.Properties.Support.UnprovedFoundations

/-! Descent of connectedness along an extension of the base ring.

Let `G` be an affine matrix group over a commutative ring `F`, and let `K` be a commutative
`F`-algebra with an `F`-linear map `λ : K → F` such that `λ(1) = 1`, for instance a field extension
of a field `F`, or `ℂ` over `ℝ` with the real part.

* `coeffMap λ`: the map `K[X] → F[X]` applying `λ` to every coefficient; it is `F[X]`-linear on
  polynomials with coefficients in `F`, `λ(c · p) = λ(c) · p` (`coeffMap_mul_map`).
* `baseChangeMap G K`: the homomorphism `F[G] → K[G_K]` of coordinate rings that maps the
  coefficients to `K`. It is injective (`injective_baseChangeMap`): applying `λ` coefficientwise
  carries the ideal of `G_K` into the ideal of `G`.
* `isConnectedAlgGroup_of_isDomain_baseChange`: `G` is connected when the coordinate ring of `G_K`
  is an integral domain. -/

namespace Catalogue.Properties.BaseChangeDescent

open OpenTanuki.AlgebraicGroups OpenTanuki.GroupTheory.Coordinates MvPolynomial

universe u v w

variable {F : Type u} [CommRing F] {K : Type w} [CommRing K] [Algebra F K]

section CoeffMap

variable {σ : Type*}

/-- The map `K[X] → F[X]` that applies an `F`-linear map `λ : K → F` to every coefficient. -/
noncomputable def coeffMap (l : K →ₗ[F] F) (p : MvPolynomial σ K) : MvPolynomial σ F :=
  AddMonoidAlgebra.ofCoeff (Finsupp.mapRange l (map_zero l) p.coeff)

theorem coeff_coeffMap (l : K →ₗ[F] F) (p : MvPolynomial σ K) (s : σ →₀ ℕ) :
    (coeffMap l p).coeff s = l (p.coeff s) := by
  simp [coeffMap]

theorem coeffMap_add (l : K →ₗ[F] F) (p q : MvPolynomial σ K) :
    coeffMap l (p + q) = coeffMap l p + coeffMap l q := by
  ext s
  simp only [coeff_coeffMap, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, map_add]

theorem coeffMap_zero (l : K →ₗ[F] F) : coeffMap l (0 : MvPolynomial σ K) = 0 := by
  ext s
  simp only [coeff_coeffMap, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, map_zero]

/-- Let `λ : K → F` be `F`-linear, let `c` be a polynomial over `K`, and let `p` be a polynomial
over `F`. Then applying `λ` to the coefficients of `c p` gives `λ(c) p`. -/
theorem coeffMap_mul_map (l : K →ₗ[F] F) (c : MvPolynomial σ K) (p : MvPolynomial σ F) :
    coeffMap l (c * MvPolynomial.map (algebraMap F K) p) = coeffMap l c * p := by
  classical
  ext s
  rw [coeff_coeffMap, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_coeffMap, mul_comm (c.coeff x.1), ← Algebra.smul_def, map_smul,
    smul_eq_mul, mul_comm]

/-- Let `λ : K → F` be `F`-linear with `λ(1) = 1`. Then applying `λ` to the coefficients of a
polynomial over `F`, viewed over `K`, gives the polynomial back. -/
theorem coeffMap_map (l : K →ₗ[F] F) (hl : l 1 = 1) (p : MvPolynomial σ F) :
    coeffMap l (MvPolynomial.map (algebraMap F K) p) = p := by
  classical
  have h1 : coeffMap l (1 : MvPolynomial σ K) = 1 := by
    ext s
    rw [coeff_coeffMap, coeff_one, coeff_one]
    split_ifs
    · exact hl
    · exact map_zero l
  have := coeffMap_mul_map l 1 p
  rwa [one_mul, h1, one_mul] at this

end CoeffMap

variable {n : ℕ}

/-- The determinant equation is defined over every commutative ring: its image over `K` is the
determinant equation over `K`. -/
theorem map_determinantEquation (F : Type u) [CommRing F] (K : Type w) [CommRing K] [Algebra F K]
    (n : ℕ) : MvPolynomial.map (algebraMap F K) (MatrixAlgGroup.determinantEquation F n) =
      MatrixAlgGroup.determinantEquation K n := by
  have hm : (MvPolynomial.map (algebraMap F K)).mapMatrix
      (matrixVariables (n := n) F (Fin.castSucc : Fin (n * n) → Fin (n * n + 1))) =
      matrixVariables (n := n) K Fin.castSucc := by
    ext i j
    simp [matrixVariables, Matrix.mvPolynomialX_apply]
  rw [MatrixAlgGroup.determinantEquation, MatrixAlgGroup.determinantEquation, map_sub, map_mul,
    RingHom.map_det, hm, map_X, map_one]

/-- Let `λ : K → F` be `F`-linear. Then applying `λ` to the coefficients of `c y`, for `y` in the
ideal of `G_K` and any polynomial `c` over `K`, gives an element of the ideal of `G`. -/
theorem coeffMap_mul_mem (G : MatrixAlgGroup.{u, v} F n) (l : K →ₗ[F] F)
    {y : MvPolynomial (Fin (n * n + 1)) K} (hy : y ∈ (G.baseChange K).equationsIdeal)
    (c : MvPolynomial (Fin (n * n + 1)) K) : coeffMap l (c * y) ∈ G.equationsIdeal := by
  induction hy using Submodule.span_induction generalizing c with
  | mem x hx =>
    rcases hx with rfl | ⟨i, rfl⟩
    · rw [← map_determinantEquation F K n, coeffMap_mul_map]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert _ _))
    · change coeffMap l (c * MvPolynomial.map (algebraMap F K) (G.equations i)) ∈ _
      rw [coeffMap_mul_map]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩))
  | zero =>
    rw [mul_zero, coeffMap_zero]
    exact Ideal.zero_mem _
  | add x y _ _ hx hy =>
    rw [mul_add, coeffMap_add]
    exact Ideal.add_mem _ (hx c) (hy c)
  | smul a x _ hx =>
    rw [smul_eq_mul, ← mul_assoc]
    exact hx (c * a)

/-- The homomorphism `F[G] → K[G_K]` of coordinate rings that maps the coefficients of the
polynomials to `K`. -/
noncomputable def baseChangeMap (G : MatrixAlgGroup.{u, v} F n) (K : Type w) [CommRing K]
    [Algebra F K] : G.coordinateRing →+* (G.baseChange K).coordinateRing :=
  Ideal.Quotient.lift G.equationsIdeal
    ((Ideal.Quotient.mk (G.baseChange K).equationsIdeal).comp
      (MvPolynomial.map (algebraMap F K))) fun p hp => by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    have hle : G.equationsIdeal ≤ (G.baseChange K).equationsIdeal.comap
        (MvPolynomial.map (algebraMap F K)) := by
      refine Ideal.span_le.mpr ?_
      rintro _ (rfl | ⟨i, rfl⟩)
      · rw [SetLike.mem_coe, Ideal.mem_comap, map_determinantEquation F K n]
        exact Ideal.subset_span (Set.mem_insert _ _)
      · exact Ideal.subset_span (Set.mem_insert_of_mem _ ⟨i, rfl⟩)
    exact hle hp

/-- Let `G` be an affine matrix group over `F`, and let `K` be a commutative `F`-algebra with an
`F`-linear map `λ : K → F` such that `λ(1) = 1`. Then the homomorphism `F[G] → K[G_K]` of
coordinate rings is injective. -/
theorem injective_baseChangeMap (G : MatrixAlgGroup.{u, v} F n) (l : K →ₗ[F] F) (hl : l 1 = 1) :
    Function.Injective (baseChangeMap G K) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  have hmem : MvPolynomial.map (algebraMap F K) p ∈ (G.baseChange K).equationsIdeal :=
    Ideal.Quotient.eq_zero_iff_mem.mp ha
  have := coeffMap_mul_mem G l hmem 1
  rw [one_mul, coeffMap_map l hl] at this
  exact Ideal.Quotient.eq_zero_iff_mem.mpr this

/-- Let `G` be an affine matrix group over `F`, and let `K` be a commutative `F`-algebra with an
`F`-linear map `λ : K → F` such that `λ(1) = 1`, for which the coordinate ring of the base change
`G_K` is an integral domain. Then `G` is connected. -/
theorem isConnectedAlgGroup_of_isDomain_baseChange (G : MatrixAlgGroup.{u, v} F n)
    (l : K →ₗ[F] F) (hl : l 1 = 1) [IsDomain (G.baseChange K).coordinateRing] :
    IsConnectedAlgGroup G :=
  isConnectedAlgGroup_of_injective G (baseChangeMap G K) (injective_baseChangeMap G l hl)

/-- Let `F` be a field and `K` a field containing `F`. Then some `F`-linear map `λ : K → F` has
`λ(1) = 1`. -/
theorem exists_linearMap_one (F : Type u) [Field F] (K : Type w) [Field K] [Algebra F K] :
    ∃ l : K →ₗ[F] F, l 1 = 1 := by
  obtain ⟨l, hl⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap F K)
    (LinearMap.ker_eq_bot.mpr (algebraMap F K).injective)
  refine ⟨l, ?_⟩
  have := LinearMap.congr_fun hl 1
  rwa [LinearMap.comp_apply, Algebra.linearMap_apply, map_one, LinearMap.id_apply] at this

/-- Let `G` be an affine matrix group over a field `F`, and let `K` be a field containing `F` for
which the coordinate ring of the base change `G_K` is an integral domain. Then `G` is
connected. -/
theorem isConnectedAlgGroup_of_isDomain_baseChange_field {F : Type u} [Field F] {K : Type w}
    [Field K] [Algebra F K] (G : MatrixAlgGroup.{u, v} F n)
    [IsDomain (G.baseChange K).coordinateRing] : IsConnectedAlgGroup G := by
  obtain ⟨l, hl⟩ := exists_linearMap_one F K
  exact isConnectedAlgGroup_of_isDomain_baseChange G l hl

end Catalogue.Properties.BaseChangeDescent
