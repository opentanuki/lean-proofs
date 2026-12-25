import OpenTanuki.Algebra.TranscendenceExtra
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.AlgebraicIndependent.Adjoin
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! Coordinate derivations on fields of rational functions and on their algebraic extensions.

Let `K` be a field and let `K(z)` be the field of rational functions over `K` in variables `z_j`,
indexed by a set `σ`. The partial derivative `∂/∂z_j` of polynomials extends to a `K`-linear
derivation of `K(z)` by the quotient rule, and it is the only such derivation with
`∂_j z_k = 1` for `j = k` and `0` otherwise. In characteristic zero these derivations extend
further, and again uniquely, to every algebraic extension of `K(z)`, for example to its algebraic
closure.

Both extensions are instances of one principle. Let `R → S → T` be homomorphisms of commutative
rings such that `T` is formally étale over `S`. Then the module of Kähler differentials of `T`
over `R` is the base change `T ⊗_S Ω_{S/R}`. Hence every `R`-linear derivation of `S` with values
in a `T`-module `M` extends to an `R`-linear derivation of `T`, and two derivations of `T` that
agree on the image of `S` are equal. Localizations are formally étale, and so is every separable
algebraic field extension. The field `K(z)` is a localization of the polynomial ring `K[z]`, which
gives the coordinate derivations on `K(z)`. In characteristic zero every algebraic extension is
separable, which gives the extension to algebraic extensions.

More concretely, let `L` be a field containing `K`, and let `z_j` be elements of `L`
algebraically independent over `K` such that `L` is algebraic over the subfield `K(z)` they
generate. The derivations of `K(z)` transport to this subfield along the isomorphism with the field
of rational functions. In characteristic zero they then extend to `K`-linear derivations `∂_j` of
`L`. These satisfy `∂_j z_k = 1` for `j = k` and `0` otherwise, and `∂_j (f(z)) = (∂f/∂z_j)(z)`
for every polynomial `f`.

For finitely many variables this removes the derivation hypothesis from the comparison of
transcendence degree with ranks of derivatives in `TranscendenceExtra`. Let `u` be a finite family
in `L`. Then the transcendence degree of `K(u)` over `K` equals the rank of the matrix
`(∂_j u_i)`. If each `u_i` is the value `f_i(z)` of a polynomial, this matrix is the Jacobian
matrix `(∂f_i/∂z_j)` evaluated at `z`, so the transcendence degree of the values equals the rank of
the Jacobian matrix at `z`. -/

namespace OpenTanuki

open KaehlerDifferential TensorProduct MvPolynomial

universe u v

/-! ## Derivations along formally étale algebras -/

section FormallyEtale

variable {R S T M : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra R T]
  [Algebra S T] [IsScalarTower R S T] [AddCommGroup M] [Module T M] [Module S M] [Module R M]
  [IsScalarTower S T M] [IsScalarTower R S M] [IsScalarTower R T M]

/-- The extension of a derivation along a formally étale algebra. Let `R → S → T` be ring
homomorphisms with `T` formally étale over `S`, and let `d` be an `R`-linear derivation of `S`
with values in a `T`-module `M`. The extension is the `R`-linear derivation of `T` obtained from
`d` through the isomorphism `T ⊗_S Ω_{S/R} ≅ Ω_{T/R}`. -/
noncomputable def extendDerivation [Algebra.FormallyEtale S T] (d : Derivation R S M) :
    Derivation R T M :=
  ((d.liftKaehlerDifferential.liftBaseChange T) ∘ₗ
    (tensorKaehlerEquivOfFormallyEtale R S T).symm.toLinearMap).compDer (KaehlerDifferential.D R T)

/-- The extension of a derivation `d` along a formally étale algebra `S → T` agrees with `d` on
the image of `S`. -/
@[simp] theorem extendDerivation_algebraMap [Algebra.FormallyEtale S T] (d : Derivation R S M)
    (s : S) : extendDerivation d (algebraMap S T s) = d s := by
  simp [extendDerivation, tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

/-- Uniqueness of derivations along a formally étale algebra. Let `R → S → T` be ring
homomorphisms with `T` formally étale over `S`. Two `R`-linear derivations of `T` with values in a
`T`-module that agree on the image of `S` are equal. -/
theorem derivation_ext_of_formallyEtale [Algebra.FormallyEtale S T] (D₁ D₂ : Derivation R T M)
    (h : ∀ s, D₁ (algebraMap S T s) = D₂ (algebraMap S T s)) : D₁ = D₂ := by
  set e := tensorKaehlerEquivOfFormallyEtale R S T
  have key : D₁.liftKaehlerDifferential ∘ₗ e.toLinearMap =
      D₂.liftKaehlerDifferential ∘ₗ e.toLinearMap := by
    refine TensorProduct.AlgebraTensorModule.ext fun t ω => ?_
    have h1 : ∀ D : Derivation R T M, (D.liftKaehlerDifferential ∘ₗ e.toLinearMap) (t ⊗ₜ ω) =
        t • (D.liftKaehlerDifferential ∘ₗ e.toLinearMap) (1 ⊗ₜ ω) := by
      intro D
      rw [← map_smul, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
    rw [h1, h1]
    congr 1
    let f : Derivation R T M → Ω[S⁄R] →ₗ[S] M := fun D =>
      ((D.liftKaehlerDifferential ∘ₗ e.toLinearMap).restrictScalars S) ∘ₗ
        (TensorProduct.mk S T Ω[S⁄R] 1)
    have : f D₁ = f D₂ := by
      apply Derivation.liftKaehlerDifferential_unique
      ext s
      simp [f, e, h]
    exact congr($this ω)
  have : D₁.liftKaehlerDifferential = D₂.liftKaehlerDifferential := by
    have := congr($key ∘ₗ e.symm.toLinearMap)
    simpa [LinearMap.comp_assoc] using this
  rw [← D₁.liftKaehlerDifferential_comp, ← D₂.liftKaehlerDifferential_comp, this]

/-- Existence and uniqueness of extensions along a formally étale algebra. Let `R → S → T` be
ring homomorphisms with `T` formally étale over `S`, and let `d` be an `R`-linear derivation of
`S` with values in a `T`-module `M`. Then exactly one `R`-linear derivation of `T` with values in
`M` agrees with `d` on the image of `S`. -/
theorem existsUnique_extendDerivation [Algebra.FormallyEtale S T] (d : Derivation R S M) :
    ∃! D : Derivation R T M, ∀ s, D (algebraMap S T s) = d s :=
  ⟨extendDerivation d, extendDerivation_algebraMap d, fun D hD =>
    derivation_ext_of_formallyEtale D _ fun s => by rw [hD, extendDerivation_algebraMap]⟩

end FormallyEtale

/-! ## Transport along isomorphisms and agreement on generated subfields -/

section Transport

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- The transport of a derivation `D` of `A` along an isomorphism of algebras `e : A ≃ B`: the
derivation `b ↦ e (D (e⁻¹ b))` of `B`. -/
def transportDerivation (e : A ≃ₐ[R] B) (D : Derivation R A A) : Derivation R B B where
  toFun b := e (D (e.symm b))
  map_add' x y := by simp
  map_smul' c x := by simp
  map_one_eq_zero' := by simp
  leibniz' x y := by
    change e (D (e.symm (x * y))) = x * e (D (e.symm y)) + y * e (D (e.symm x))
    simp only [map_mul, Derivation.leibniz, smul_eq_mul, map_add, AlgEquiv.apply_symm_apply]

@[simp] theorem transportDerivation_apply (e : A ≃ₐ[R] B) (D : Derivation R A A) (b : B) :
    transportDerivation e D b = e (D (e.symm b)) := rfl

end Transport

/-- Two derivations of a field that agree on a set agree on the subfield it generates. Let
`K ⊆ L` be fields and let `D₁`, `D₂` be `K`-linear derivations of `L`. If `D₁ s = D₂ s` for every
`s` in a set `S`, then `D₁ x = D₂ x` for every `x` in the field `K(S)`. -/
theorem derivation_eqOn_adjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    (D₁ D₂ : Derivation K L L) {S : Set L} (h : ∀ s ∈ S, D₁ s = D₂ s) {x : L}
    (hx : x ∈ IntermediateField.adjoin K S) : D₁ x = D₂ x := by
  induction hx using IntermediateField.adjoin_induction with
  | mem x hx => exact h x hx
  | algebraMap k => simp
  | add x y _ _ hx hy => rw [map_add, map_add, hx, hy]
  | inv x _ hx => rw [Derivation.leibniz_inv, Derivation.leibniz_inv, hx]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, Derivation.leibniz, hx, hy]

/-! ## Coordinate derivations on a field of rational functions -/

section RationalFunctions

variable (K σ : Type*) [Field K]

/-- The coordinate derivation `∂/∂z_j` of the field `K(z)` of rational functions in variables
`z_j`, `j ∈ σ`. It is the extension of the partial derivative `∂/∂z_j` of polynomials, and it is
given by the quotient rule. -/
noncomputable def coordDerivation (j : σ) :
    Derivation K (FractionRing (MvPolynomial σ K)) (FractionRing (MvPolynomial σ K)) :=
  extendDerivation (S := MvPolynomial σ K)
    ((Algebra.linearMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))).compDer
      (pderiv (R := K) j))

variable {K σ}

/-- On polynomials, the coordinate derivation `∂/∂z_j` of `K(z)` is the partial derivative. -/
@[simp] theorem coordDerivation_algebraMap (j : σ) (p : MvPolynomial σ K) :
    coordDerivation K σ j (algebraMap _ _ p) = algebraMap _ _ (pderiv j p) := by
  simp [coordDerivation]

/-- The coordinate derivations of `K(z)` on the variables: `∂_j z_k` is `1` for `j = k` and `0`
otherwise. -/
theorem coordDerivation_X [DecidableEq σ] (j k : σ) :
    coordDerivation K σ j (algebraMap _ _ (X k : MvPolynomial σ K)) = if j = k then 1 else 0 := by
  rw [coordDerivation_algebraMap, pderiv_X]
  by_cases h : j = k
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- The quotient rule. For polynomials `p` and `q`, the coordinate derivation `∂_j` of `K(z)`
maps `p / q` to `(∂_j p · q - p · ∂_j q) / q²`. -/
theorem coordDerivation_div (j : σ) (p q : MvPolynomial σ K) :
    coordDerivation K σ j (algebraMap _ (FractionRing (MvPolynomial σ K)) p / algebraMap _ _ q) =
      (algebraMap _ _ (pderiv j p) * algebraMap _ _ q - algebraMap _ _ p *
        algebraMap _ _ (pderiv j q)) / algebraMap _ _ q ^ 2 := by
  rw [Derivation.leibniz_div, coordDerivation_algebraMap, coordDerivation_algebraMap, smul_eq_mul,
    smul_eq_mul, smul_eq_mul, inv_pow, inv_mul_eq_div]
  ring

/-- Uniqueness of the coordinate derivations of `K(z)`. A `K`-linear derivation `D` of `K(z)`
with `D z_k = 1` for `k = j` and `0` otherwise is the coordinate derivation `∂_j`. -/
theorem eq_coordDerivation [DecidableEq σ] (j : σ)
    (D : Derivation K (FractionRing (MvPolynomial σ K)) (FractionRing (MvPolynomial σ K)))
    (hD : ∀ k, D (algebraMap _ _ (X k : MvPolynomial σ K)) = if j = k then 1 else 0) :
    D = coordDerivation K σ j := by
  refine derivation_ext_of_formallyEtale (S := MvPolynomial σ K) D _ fun p => ?_
  let D' : Derivation K (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) :=
    D.compAlgebraMap (MvPolynomial σ K)
  let C' : Derivation K (MvPolynomial σ K) (FractionRing (MvPolynomial σ K)) :=
    (coordDerivation K σ j).compAlgebraMap (MvPolynomial σ K)
  have : D' = C' := MvPolynomial.derivation_ext fun k => by
    simp only [D', C', Derivation.compAlgebraMap_apply]
    rw [hD, coordDerivation_X]
  exact congr($this p)

end RationalFunctions

/-! ## Algebraic extensions in characteristic zero -/

section Algebraic

variable {K : Type u} {L : Type v} {σ : Type*} [Field K] [Field L] [Algebra K L] [CharZero K]

/-- The coordinate derivation `∂_j` of a field `L` that is algebraic over the subfield `K(z)`
generated by elements `z_j` algebraically independent over `K`, where `K` has characteristic
zero. On `K(z)` it is the coordinate derivation of the field of rational functions, transported
along the isomorphism `z_j ↦ z_j`, and it is extended to `L` along the separable algebraic
extension `L / K(z)`. -/
noncomputable def algebraicDerivation {z : σ → L} (hz : AlgebraicIndependent K z)
    (halg : ∀ y : L, IsAlgebraic (IntermediateField.adjoin K (Set.range z)) y) (j : σ) :
    Derivation K L L :=
  haveI : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  haveI : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range z)) L := ⟨halg⟩
  haveI : Algebra.FormallyEtale (IntermediateField.adjoin K (Set.range z)) L :=
    Algebra.FormallyEtale.of_isSeparable _ _
  extendDerivation (S := IntermediateField.adjoin K (Set.range z))
    ((Algebra.linearMap (IntermediateField.adjoin K (Set.range z)) L).compDer
      (transportDerivation hz.aevalEquivField (coordDerivation K σ j)))

/-- On the subfield `K(z)`, the coordinate derivation `∂_j` of `L` is the coordinate derivation
of the field of rational functions, transported along the isomorphism `z_j ↦ z_j`. -/
theorem algebraicDerivation_apply_adjoin {z : σ → L} (hz : AlgebraicIndependent K z)
    (halg : ∀ y : L, IsAlgebraic (IntermediateField.adjoin K (Set.range z)) y) (j : σ)
    (x : IntermediateField.adjoin K (Set.range z)) :
    algebraicDerivation hz halg j x =
      (hz.aevalEquivField (coordDerivation K σ j (hz.aevalEquivField.symm x)) : L) := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range z)) L := ⟨halg⟩
  have : Algebra.FormallyEtale (IntermediateField.adjoin K (Set.range z)) L :=
    Algebra.FormallyEtale.of_isSeparable _ _
  exact extendDerivation_algebraMap (R := K) (T := L) (M := L)
    ((Algebra.linearMap (IntermediateField.adjoin K (Set.range z)) L).compDer
      (transportDerivation hz.aevalEquivField (coordDerivation K σ j))) x

/-- The chain rule at `z`. For every polynomial `f` over `K`, the coordinate derivation `∂_j` of
`L` maps the value `f(z)` to the value `(∂f/∂z_j)(z)` of the partial derivative. -/
theorem algebraicDerivation_aeval {z : σ → L} (hz : AlgebraicIndependent K z)
    (halg : ∀ y : L, IsAlgebraic (IntermediateField.adjoin K (Set.range z)) y) (j : σ)
    (f : MvPolynomial σ K) :
    algebraicDerivation hz halg j (aeval z f) = aeval z (pderiv j f) := by
  have hf : aeval z f = ((hz.aevalEquivField (algebraMap _ _ f) :
      IntermediateField.adjoin K (Set.range z)) : L) := by
    rw [hz.aevalEquivField_algebraMap_apply_coe]
  rw [hf, algebraicDerivation_apply_adjoin, AlgEquiv.symm_apply_apply,
    coordDerivation_algebraMap, hz.aevalEquivField_algebraMap_apply_coe]

/-- The coordinate derivations of `L` on the elements `z_k`: `∂_j z_k` is `1` for `j = k` and
`0` otherwise. -/
theorem algebraicDerivation_apply [DecidableEq σ] {z : σ → L} (hz : AlgebraicIndependent K z)
    (halg : ∀ y : L, IsAlgebraic (IntermediateField.adjoin K (Set.range z)) y) (j k : σ) :
    algebraicDerivation hz halg j (z k) = if j = k then 1 else 0 := by
  have := algebraicDerivation_aeval hz halg j (X k)
  rw [aeval_X, pderiv_X] at this
  rw [this]
  by_cases h : j = k
  · subst h
    simp
  · simp [h, Ne.symm h]

/-- Uniqueness of the coordinate derivations of an algebraic extension. Let `K` have
characteristic zero, let `z_j` be elements of `L` algebraically independent over `K` such that `L`
is algebraic over `K(z)`, and let `D` be a `K`-linear derivation of `L` with `D z_k = 1` for
`k = j` and `0` otherwise. Then `D` is the coordinate derivation `∂_j`. -/
theorem eq_algebraicDerivation [DecidableEq σ] {z : σ → L} (hz : AlgebraicIndependent K z)
    (halg : ∀ y : L, IsAlgebraic (IntermediateField.adjoin K (Set.range z)) y) (j : σ)
    (D : Derivation K L L) (hD : ∀ k, D (z k) = if j = k then 1 else 0) :
    D = algebraicDerivation hz halg j := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : Algebra.IsAlgebraic (IntermediateField.adjoin K (Set.range z)) L := ⟨halg⟩
  have : Algebra.FormallyEtale (IntermediateField.adjoin K (Set.range z)) L :=
    Algebra.FormallyEtale.of_isSeparable _ _
  refine derivation_ext_of_formallyEtale (S := IntermediateField.adjoin K (Set.range z)) D _
    fun x => derivation_eqOn_adjoin D _ ?_ x.2
  rintro _ ⟨k, rfl⟩
  rw [hD, algebraicDerivation_apply]

/-- Existence of coordinate derivations. Let `K` have characteristic zero, and let `z_j` be
elements of `L` algebraically independent over `K` such that `L` is algebraic over `K(z)`. Then
there are `K`-linear derivations `D_j` of `L` with `D_j z_k = 1` for `j = k` and `0` otherwise. -/
theorem exists_coordinate_derivations [DecidableEq σ] {z : σ → L} (hz : AlgebraicIndependent K z)
    (halg : ∀ y : L, IsAlgebraic (IntermediateField.adjoin K (Set.range z)) y) :
    ∃ D : σ → Derivation K L L, ∀ j k, D j (z k) = if j = k then 1 else 0 :=
  ⟨algebraicDerivation hz halg, algebraicDerivation_apply hz halg⟩

/-! ## Transcendence degree as the rank of a matrix of derivatives -/

/-- The rank of the matrix of coordinate derivatives is the transcendence degree. Let `K` have
characteristic zero, let `z_j`, for `j` in a finite set, be elements of `L` algebraically
independent over `K` such that `L` is algebraic over `K(z)`, and let `∂_j` be the coordinate
derivations of `L`. Then for every finite family `u` in `L`, the rank of the matrix `(∂_j u_i)`
equals the transcendence degree of `K(u)` over `K`. -/
theorem rank_algebraicDerivation_eq_trdeg {κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ]
    {z : σ → L} (hz : AlgebraicIndependent K z)
    (halg : ∀ y : L, IsAlgebraic (IntermediateField.adjoin K (Set.range z)) y) (u : κ → L) :
    ((Matrix.of fun i j => algebraicDerivation hz halg j (u i)).rank : Cardinal) =
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range u)) :=
  rank_derivation_eq_trdeg hz halg _ (algebraicDerivation_apply hz halg) u

/-- The transcendence degree of values of polynomials is the rank of their Jacobian matrix at
`z`. Let `K` have characteristic zero, let `z_j`, for `j` in a finite set, be elements of `L`
algebraically independent over `K` such that `L` is algebraic over `K(z)`, and let `f` be a finite
family of polynomials over `K` in the variables `z_j`. Then the transcendence degree over `K` of
the field generated by the values `f_i(z)` equals the rank over `L` of the Jacobian matrix
`(∂f_i/∂z_j)` evaluated at `z`. -/
theorem trdeg_adjoin_aeval_eq_rank_jacobian {κ : Type*} [Fintype σ] [DecidableEq σ] [Fintype κ]
    {z : σ → L} (hz : AlgebraicIndependent K z)
    (halg : ∀ y : L, IsAlgebraic (IntermediateField.adjoin K (Set.range z)) y)
    (f : κ → MvPolynomial σ K) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range fun i => aeval z (f i))) =
      (((jacobianMatrix f).map (aeval z)).rank : Cardinal) := by
  rw [← rank_algebraicDerivation_eq_trdeg hz halg]
  congr 3
  ext i j
  simp [algebraicDerivation_aeval]

/-- Transcendence degree is at most the rank of any matrix of derivatives that are coordinate
derivations. This is `trdeg_adjoin_le_rank_derivation` with the derivations supplied: under the
hypotheses of `rank_algebraicDerivation_eq_trdeg`, the transcendence degree of `K(u)` over `K` is
at most the rank of `(∂_j u_i)`. -/
theorem trdeg_adjoin_le_rank_algebraicDerivation {κ : Type*} [Fintype σ] [DecidableEq σ]
    [Fintype κ] {z : σ → L} (hz : AlgebraicIndependent K z)
    (halg : ∀ y : L, IsAlgebraic (IntermediateField.adjoin K (Set.range z)) y) (u : κ → L) :
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range u)) ≤
      ((Matrix.of fun i j => algebraicDerivation hz halg j (u i)).rank : Cardinal) :=
  (rank_algebraicDerivation_eq_trdeg hz halg u).ge

end Algebraic

/-! ## The algebraic closure of a field of rational functions -/

section Closure

variable (K : Type u) (σ : Type v) [Field K]

/-- The algebraic closure of the field `K(z)` of rational functions in variables `z_j`,
`j ∈ σ`. -/
abbrev RatFuncClosure : Type (max u v) := AlgebraicClosure (FractionRing (MvPolynomial σ K))

/-- The variable `z_j` as an element of the algebraic closure of `K(z)`. -/
noncomputable def closureVar (j : σ) : RatFuncClosure K σ :=
  algebraMap (FractionRing (MvPolynomial σ K)) _ (algebraMap _ _ (X j : MvPolynomial σ K))

/-- The variables are algebraically independent over `K` in the algebraic closure of `K(z)`. -/
theorem algebraicIndependent_closureVar : AlgebraicIndependent K (closureVar K σ) := by
  have h := algebraicIndependent_fractionRing_X σ K
  exact h.map' (f := IsScalarTower.toAlgHom K (FractionRing (MvPolynomial σ K))
    (RatFuncClosure K σ)) fun a b hab =>
      (algebraMap (FractionRing (MvPolynomial σ K)) (RatFuncClosure K σ)).injective hab

/-- The algebraic closure of `K(z)` is algebraic over the subfield generated by the variables. -/
theorem isAlgebraic_adjoin_closureVar (y : RatFuncClosure K σ) :
    IsAlgebraic (IntermediateField.adjoin K (Set.range (closureVar K σ))) y := by
  set hz := algebraicIndependent_closureVar K σ
  have hy : IsAlgebraic (FractionRing (MvPolynomial σ K)) y := Algebra.IsAlgebraic.isAlgebraic y
  have haeval : (aeval (closureVar K σ) : MvPolynomial σ K →ₐ[K] RatFuncClosure K σ) =
      (IsScalarTower.toAlgHom K (FractionRing (MvPolynomial σ K)) (RatFuncClosure K σ)).comp
        (IsScalarTower.toAlgHom K (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))) :=
    MvPolynomial.algHom_ext fun j => by simp [closureVar]
  have hpoly : ((algebraMap (IntermediateField.adjoin K (Set.range (closureVar K σ)))
      (RatFuncClosure K σ)).comp (hz.aevalEquivField : _ →+* _)).comp
        (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))) =
      (algebraMap (FractionRing (MvPolynomial σ K)) (RatFuncClosure K σ)).comp
        (algebraMap (MvPolynomial σ K) (FractionRing (MvPolynomial σ K))) := by
    refine RingHom.ext fun p => ?_
    change ((hz.aevalEquivField (algebraMap _ _ p) :
      IntermediateField.adjoin K (Set.range (closureVar K σ))) : RatFuncClosure K σ) = _
    rw [hz.aevalEquivField_algebraMap_apply_coe]
    exact congr($haeval p)
  exact hy.ringHom_of_comp_eq (hz.aevalEquivField : _ →+* _) (RingHom.id _)
    hz.aevalEquivField.injective (IsLocalization.ringHom_ext (nonZeroDivisors _) hpoly)

/-- The coordinate derivation `∂_j` of the algebraic closure of `K(z)`, for `K` of characteristic
zero. -/
noncomputable def closureDerivation [CharZero K] (j : σ) :
    Derivation K (RatFuncClosure K σ) (RatFuncClosure K σ) :=
  algebraicDerivation (algebraicIndependent_closureVar K σ) (isAlgebraic_adjoin_closureVar K σ) j

variable {K σ}

/-- The coordinate derivations of the algebraic closure of `K(z)` on the variables: `∂_j z_k` is
`1` for `j = k` and `0` otherwise. -/
theorem closureDerivation_closureVar [CharZero K] [DecidableEq σ] (j k : σ) :
    closureDerivation K σ j (closureVar K σ k) = if j = k then 1 else 0 :=
  algebraicDerivation_apply _ _ j k

/-- Transcendence degree in the algebraic closure of `K(z)`. Let `K` have characteristic zero and
let the variables `z_j` be finitely many. For every finite family `u` of elements of the algebraic
closure of `K(z)`, the transcendence degree of `K(u)` over `K` equals the rank of the matrix
`(∂_j u_i)` of coordinate derivatives. -/
theorem rank_closureDerivation_eq_trdeg [CharZero K] [Fintype σ] [DecidableEq σ] {κ : Type*}
    [Fintype κ] (u : κ → RatFuncClosure K σ) :
    ((Matrix.of fun i j => closureDerivation K σ j (u i)).rank : Cardinal) =
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range u)) :=
  rank_algebraicDerivation_eq_trdeg _ _ u

end Closure

end OpenTanuki
