import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.RingTheory.MvPolynomial.Tower
import Mathlib.RingTheory.Localization.FractionRing

/-! The Jacobian criterion for algebraic independence in characteristic zero, in the direction
that bounds transcendence degree from below.

Let `R → A` be an injective homomorphism of commutative rings, where `A` is a domain of
characteristic zero, and let `u₁, …, u_ρ` be elements of `A`. Suppose there are `R`-linear
derivations `D_j` of `A` such that the vectors `(D_j u_i)_j`, one for each `i`, are linearly
independent over `A`. Then `u` is algebraically independent over `R`. Indeed, take a nonzero
polynomial relation `P` of least total degree. The chain rule gives
`∑ i, (∂P/∂y_i)(u) • D_j u_i = 0` for every `j`, so every partial derivative of `P` vanishes at
`u`. Each partial derivative has smaller total degree, so it is zero by minimality, and in
characteristic zero this forces `P` to be a nonzero constant, which is absurd.

For polynomials `f₁, …, f_ρ` in variables `z_j` over a domain `R` of characteristic zero, the
derivations are the partial derivatives `∂/∂z_j`, and the vectors above are the rows of the
Jacobian matrix `(∂f_i/∂z_j)`. A nonzero `ρ × ρ` minor of this matrix makes the `f_i`
algebraically independent over `R`. Their values at any algebraically independent point, for
example at the variables of a field of rational functions or of its algebraic closure, are then
algebraically independent too. A minor can be tested at a single point after reducing the
coefficients along any ring homomorphism. For integer polynomials and a point of `𝔽₂ⁿ`, a nonzero
value of the reduced minor shows that the integer minor is a nonzero polynomial. The values of
the polynomials at a point algebraically independent over a domain `K` of characteristic zero are
then algebraically independent over `K`.

Finally, a matrix over a field of rank at least `ρ` has a nonzero `ρ × ρ` minor. Hence if the
matrix of derivatives `(D_j u_i)` over a field `A` has rank at least `ρ`, then some `ρ` of the
`u_i` are algebraically independent. Likewise, if the reduced Jacobian matrix of `f₁, …, f_m` at a
point has rank at least `ρ` over a field, then some `ρ` of the values `f_i(x)` at an
algebraically independent point `x` are algebraically independent, and the field they generate
has transcendence degree at least `ρ`. -/

namespace OpenTanuki

open MvPolynomial

universe u v w

/-! The chain rule and two facts about partial derivatives. -/

section ChainRule

variable {R A M σ : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M]
  [Module R M]

/-- The chain rule for a derivation. Let `D` be an `R`-linear derivation of an `R`-algebra `A`
with values in an `A`-module, let `u` be a finite family in `A`, and let `p` be a polynomial over
`R` in variables `y_i` indexed by the same type as `u`. Then
`D (p(u)) = ∑ i, (∂p/∂y_i)(u) • D (u i)`. -/
theorem derivation_aeval [Fintype σ] (D : Derivation R A M) (u : σ → A) (p : MvPolynomial σ R) :
    D (aeval u p) = ∑ i, aeval u (pderiv i p) • D (u i) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp [Derivation.map_algebraMap]
  | add p q hp hq => simp [hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p n hp =>
    have h1 : ∀ i, aeval u (pderiv i (p * X n)) =
        aeval u (pderiv i p) * u n + (if n = i then aeval u p else 0) := by
      intro i
      rw [pderiv_mul, pderiv_X, Pi.single_apply]
      split_ifs <;> simp
    simp_rw [h1]
    rw [map_mul, aeval_X, Derivation.leibniz, hp]
    simp only [add_smul, Finset.sum_add_distrib, Finset.smul_sum, smul_smul, mul_comm (u n),
      ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [add_comm]

end ChainRule

section Degree

variable {R σ : Type*} [CommRing R]

/-- A partial derivative of a polynomial `p` has total degree at most the total degree of `p`
minus one. -/
theorem totalDegree_pderiv_le_sub_one (i : σ) (p : MvPolynomial σ R) :
    (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
  classical
  unfold totalDegree
  apply Finset.sup_le
  intro m hm
  rw [mem_support_iff, coeff_pderiv] at hm
  have h1 : m + Finsupp.single i 1 ∈ p.support := by
    rw [mem_support_iff]
    intro h
    exact hm (by rw [h, zero_mul])
  have h2 := le_totalDegree h1
  rw [Finsupp.sum_add_index' (by simp) (by intros; rfl), Finsupp.sum_single_index rfl] at h2
  unfold totalDegree at h2
  omega

/-- Over a domain of characteristic zero, a polynomial whose partial derivatives all vanish is
constant. -/
theorem eq_C_of_forall_pderiv_eq_zero [IsDomain R] [CharZero R] {p : MvPolynomial σ R}
    (h : ∀ i, pderiv i p = 0) : p = C (p.coeff 0) := by
  classical
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! H
      exact hm (Finsupp.ext fun i => (H i).symm)
    have hle : Finsupp.single i 1 ≤ m :=
      Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi)
    have : (pderiv i p).coeff (m - Finsupp.single i 1) = 0 := by rw [h i]; rfl
    rw [coeff_pderiv, tsub_add_cancel_of_le hle] at this
    rcases mul_eq_zero.mp this with h' | h'
    · exact h'
    · exact absurd h' (Nat.cast_add_one_ne_zero _)

end Degree

/-! The criterion for derivations. -/

section Derivations

variable {R A ι κ : Type*} [CommRing R] [CommRing A] [IsDomain A] [CharZero A] [Algebra R A]

/-- The Jacobian criterion for derivations and a finite family. This is the case of
`algebraicIndependent_of_linearIndependent_derivation` where `u` is finite. -/
theorem algebraicIndependent_of_linearIndependent_derivation_of_finite [Finite ι]
    (hR : Function.Injective (algebraMap R A)) {u : ι → A} (D : κ → Derivation R A A)
    (h : LinearIndependent A fun i j => D j (u i)) : AlgebraicIndependent R u := by
  have := Fintype.ofFinite ι
  have : IsDomain R := Function.Injective.isDomain (algebraMap R A) hR
  have : CharZero R := ⟨fun a b hab => by
    have := congrArg (algebraMap R A) hab
    simpa using this⟩
  rw [algebraicIndependent_iff]
  have hder : ∀ p : MvPolynomial ι R, aeval u p = 0 → ∀ i, aeval u (pderiv i p) = 0 := by
    intro p hp
    refine (Fintype.linearIndependent_iff.mp h) (fun i => aeval u (pderiv i p)) ?_
    funext j
    have := derivation_aeval (D j) u p
    rw [hp, map_zero] at this
    simpa [Finset.sum_apply, smul_eq_mul] using this.symm
  have hconst : ∀ p : MvPolynomial ι R, aeval u p = 0 → (∀ i, pderiv i p = 0) → p = 0 := by
    intro p hp hd
    have hC := eq_C_of_forall_pderiv_eq_zero hd
    rw [hC, aeval_C] at hp
    rw [hC, hR (hp.trans (map_zero _).symm), C_0]
  suffices ∀ n (p : MvPolynomial ι R), p.totalDegree ≤ n → aeval u p = 0 → p = 0 from
    fun p hp => this _ p le_rfl hp
  intro n
  induction n with
  | zero =>
    intro p hp hp0
    refine hconst p hp0 fun i => ?_
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.le_zero.mp hp), pderiv_C]
  | succ n ih =>
    intro p hp hp0
    exact hconst p hp0 fun i =>
      ih _ ((totalDegree_pderiv_le_sub_one i p).trans (by omega)) (hder p hp0 i)

/-- The Jacobian criterion for derivations. Let `R → A` be injective, where `A` is a domain of
characteristic zero, and let `u` be a family in `A`. Let `D` be a family of `R`-linear
derivations of `A`. If the vectors `(D j (u i))_j`, one for each `i`, are linearly independent
over `A`, then `u` is algebraically independent over `R`. -/
theorem algebraicIndependent_of_linearIndependent_derivation
    (hR : Function.Injective (algebraMap R A)) {u : ι → A} (D : κ → Derivation R A A)
    (h : LinearIndependent A fun i j => D j (u i)) : AlgebraicIndependent R u :=
  algebraicIndependent_of_finite_type fun _ ht =>
    have := ht.to_subtype
    algebraicIndependent_of_linearIndependent_derivation_of_finite hR D
      (h.comp Subtype.val Subtype.val_injective)

/-- The Jacobian criterion for derivations, with a determinant. Let `R → A` be injective, where
`A` is a domain of characteristic zero, and let `u` and `D` be families in `A` and of `R`-linear
derivations of `A`, indexed by the same finite type. If the square matrix `(D j (u i))_{i,j}` has
nonzero determinant, then `u` is algebraically independent over `R`. -/
theorem algebraicIndependent_of_det_derivation_ne_zero [Fintype ι] [DecidableEq ι]
    (hR : Function.Injective (algebraMap R A)) {u : ι → A} (D : ι → Derivation R A A)
    (h : (Matrix.of fun i j => D j (u i)).det ≠ 0) : AlgebraicIndependent R u :=
  algebraicIndependent_of_linearIndependent_derivation hR D
    (Matrix.linearIndependent_rows_of_det_ne_zero h)

end Derivations

/-! The Jacobian matrix of a family of polynomials. -/

section Jacobian

variable {R σ κ ι : Type*} [CommRing R]

/-- The Jacobian matrix of a family `f` of polynomials. Its rows are indexed by the family and its
columns by the variables, and its entry in row `i` and column `j` is `∂f_i/∂z_j`. -/
noncomputable def jacobianMatrix (f : κ → MvPolynomial σ R) : Matrix κ σ (MvPolynomial σ R) :=
  Matrix.of fun i j => pderiv j (f i)

@[simp] theorem jacobianMatrix_apply (f : κ → MvPolynomial σ R) (i : κ) (j : σ) :
    jacobianMatrix f i j = pderiv j (f i) := rfl

/-- The Jacobian matrix of a subfamily `f ∘ r` consists of the rows of the Jacobian matrix of `f`
selected by `r`. -/
theorem jacobianMatrix_comp (f : κ → MvPolynomial σ R) (r : ι → κ) :
    jacobianMatrix (f ∘ r) = (jacobianMatrix f).submatrix r id := rfl

/-- Reducing the coefficients along a ring homomorphism `φ` commutes with taking the Jacobian
matrix. -/
theorem jacobianMatrix_map {S : Type*} [CommRing S] (φ : R →+* S) (f : κ → MvPolynomial σ R) :
    jacobianMatrix (fun i => map φ (f i)) = (jacobianMatrix f).map (map φ) := by
  ext i j
  simp [pderiv_map]

/-- Reducing the coefficients along a ring homomorphism `φ` commutes with taking a minor of the
Jacobian matrix. -/
theorem det_jacobianMatrix_map [Fintype ι] [DecidableEq ι] {S : Type*} [CommRing S]
    (φ : R →+* S) (f : ι → MvPolynomial σ R) (e : ι → σ) :
    ((jacobianMatrix fun i => map φ (f i)).submatrix id e).det =
      map φ ((jacobianMatrix f).submatrix id e).det := by
  rw [RingHom.map_det, jacobianMatrix_map]
  rfl

/-- A minor of the Jacobian matrix that is nonzero at one point is a nonzero polynomial. Let `φ`
be a ring homomorphism from `R` to `S` and let `a` be a point with coordinates in `S`. Select rows
`r` and columns `e` of the Jacobian matrix of `f`. If the minor of the reduced Jacobian matrix of
`f`, evaluated at `a`, is nonzero in `S`, then the corresponding minor of the Jacobian matrix of
`f` is a nonzero polynomial over `R`. -/
theorem det_jacobianMatrix_ne_zero_of_eval [Fintype ι] [DecidableEq ι] {S : Type*} [CommRing S]
    (φ : R →+* S) (a : σ → S) (f : κ → MvPolynomial σ R) (r : ι → κ) (e : ι → σ)
    (h : (((jacobianMatrix fun i => map φ (f i)).map (eval a)).submatrix r e).det ≠ 0) :
    ((jacobianMatrix (f ∘ r)).submatrix id e).det ≠ 0 := by
  intro h0
  apply h
  have := RingHom.map_det ((eval a).comp (map φ)) ((jacobianMatrix (f ∘ r)).submatrix id e)
  rw [h0, map_zero] at this
  rw [this]
  congr 1
  ext i l
  simp [pderiv_map]

end Jacobian

/-! The criterion for polynomials. -/

section Polynomials

variable {R σ κ ι : Type*} [CommRing R] [IsDomain R] [CharZero R]

/-- The Jacobian criterion. Let `R` be a domain of characteristic zero and `f` a family of
polynomials over `R`. If the rows of the Jacobian matrix of `f` are linearly independent over the
polynomial ring, then `f` is algebraically independent over `R`. -/
theorem algebraicIndependent_of_linearIndependent_jacobianMatrix
    {f : ι → MvPolynomial σ R}
    (h : LinearIndependent (MvPolynomial σ R) fun i => jacobianMatrix f i) :
    AlgebraicIndependent R f :=
  algebraicIndependent_of_linearIndependent_derivation (C_injective σ R) (fun j => pderiv j) h

/-- The Jacobian criterion with a minor. Let `R` be a domain of characteristic zero and `f` a
finite family of polynomials over `R`. If the columns `e` of the Jacobian matrix of `f` form a
square matrix with nonzero determinant, then `f` is algebraically independent over `R`. -/
theorem algebraicIndependent_of_jacobian_det_ne_zero [Fintype ι] [DecidableEq ι]
    {f : ι → MvPolynomial σ R} (e : ι → σ) (h : ((jacobianMatrix f).submatrix id e).det ≠ 0) :
    AlgebraicIndependent R f :=
  algebraicIndependent_of_det_derivation_ne_zero (C_injective σ R) (fun l => pderiv (e l)) h

/-- The values of polynomials with a nonzero Jacobian minor at an algebraically independent point.
Let `R` be a domain of characteristic zero, `f` a finite family of polynomials over `R`, and `e`
columns of its Jacobian matrix forming a square matrix with nonzero determinant. Let `x` be a
point of an `R`-algebra whose coordinates are algebraically independent over `R`. Then the values
`f_i(x)` are algebraically independent over `R`. -/
theorem algebraicIndependent_aeval_of_jacobian_det_ne_zero [Fintype ι] [DecidableEq ι]
    {f : ι → MvPolynomial σ R} (e : ι → σ) (h : ((jacobianMatrix f).submatrix id e).det ≠ 0)
    {F : Type*} [CommRing F] [Algebra R F] {x : σ → F} (hx : AlgebraicIndependent R x) :
    AlgebraicIndependent R fun i => aeval x (f i) :=
  (algebraicIndependent_of_jacobian_det_ne_zero e h).map' (f := aeval x) hx

/-- The variables are algebraically independent in the field of rational functions over a domain
`R`. -/
theorem algebraicIndependent_fractionRing_X (σ R : Type*) [CommRing R] [IsDomain R] :
    AlgebraicIndependent R fun j : σ =>
      algebraMap (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)) (X j) :=
  (algebraicIndependent_X σ R).map'
    (f := IsScalarTower.toAlgHom R (MvPolynomial σ R) (FractionRing (MvPolynomial σ R)))
    (IsFractionRing.injective _ _)

/-- The Jacobian criterion with a minor tested at one point. Let `R` be a domain of characteristic
zero, `f` a family of polynomials over `R`, `φ` a ring homomorphism from `R` to `S`, and `a` a
point with coordinates in `S`. Select rows `r` and columns `e` of the Jacobian matrix of `f`, and
suppose that the minor of the reduced Jacobian matrix, evaluated at `a`, is nonzero. Then the
values `f_{r i}(x)` at a point `x` with coordinates algebraically independent over `R` are
algebraically independent over `R`. With `φ` the identity, this is the test at a point of `Rⁿ`. -/
theorem algebraicIndependent_aeval_of_eval_jacobian_det_ne_zero [Fintype ι] [DecidableEq ι]
    {S : Type*} [CommRing S] (φ : R →+* S) (a : σ → S) (f : κ → MvPolynomial σ R) (r : ι → κ)
    (e : ι → σ) (h : (((jacobianMatrix fun i => map φ (f i)).map (eval a)).submatrix r e).det ≠ 0)
    {F : Type*} [CommRing F] [Algebra R F] {x : σ → F} (hx : AlgebraicIndependent R x) :
    AlgebraicIndependent R fun i => aeval x (f (r i)) :=
  algebraicIndependent_aeval_of_jacobian_det_ne_zero e
    (det_jacobianMatrix_ne_zero_of_eval φ a f r e h) hx

end Polynomials

/-! Integer polynomials. -/

section Integer

variable {σ κ ι S K F : Type*}

/-- The Jacobian criterion for integer polynomials with a minor tested after reduction. Let `f`
be a family of polynomials with integer coefficients, let `S` be a commutative ring, for example
`𝔽₂`, and let `a` be a point with coordinates in `S`. Select rows `r` and columns `e` of the
Jacobian matrix, and suppose that the minor of the Jacobian matrix of the reductions of `f` to `S`,
evaluated at `a`, is nonzero. Let `K` be a domain of characteristic zero and `x` a point of a
`K`-algebra with coordinates algebraically independent over `K`. Then the values `f_{r i}(x)`, with
the coefficients of `f` read in `K`, are algebraically independent over `K`. -/
theorem algebraicIndependent_aeval_of_jacobian_minor [Fintype ι] [DecidableEq ι] [CommRing S]
    [CommRing K] [IsDomain K] [CharZero K] [CommRing F] [Algebra K F] (f : κ → MvPolynomial σ ℤ)
    (r : ι → κ) (e : ι → σ) (a : σ → S)
    (h : (((jacobianMatrix fun i => map (Int.castRingHom S) (f i)).map (eval a)).submatrix
      r e).det ≠ 0)
    {x : σ → F} (hx : AlgebraicIndependent K x) :
    AlgebraicIndependent K fun i => aeval x (map (Int.castRingHom K) (f (r i))) := by
  have h0 := det_jacobianMatrix_ne_zero_of_eval (Int.castRingHom S) a f r e h
  have hK : ((jacobianMatrix fun i => map (Int.castRingHom K) (f (r i))).submatrix id e).det ≠
      0 := by
    rw [det_jacobianMatrix_map]
    intro h1
    apply h0
    exact map_injective _ (Int.cast_injective (α := K)) (h1.trans (map_zero _).symm)
  exact algebraicIndependent_aeval_of_jacobian_det_ne_zero e hK hx

/-- An algebraically independent family lying in an intermediate field `E` has at most as many
members as the transcendence degree of `E`. -/
theorem lift_cardinalMk_le_trdeg_of_mem {K : Type u} {L : Type v} {ι : Type w} [Field K] [Field L]
    [Algebra K L] {x : ι → L} (hx : AlgebraicIndependent K x) (E : IntermediateField K L)
    (hmem : ∀ i, x i ∈ E) :
    Cardinal.lift.{v} (Cardinal.mk ι) ≤ Cardinal.lift.{w} (Algebra.trdeg K E) :=
  (AlgebraicIndependent.of_comp E.val (x := fun i => (⟨x i, hmem i⟩ : E)) hx
    ).lift_cardinalMk_le_trdeg

/-- A finite algebraically independent family lying in an intermediate field `E` has at most as
many members as the transcendence degree of `E`. -/
theorem card_le_trdeg_of_mem {K : Type u} {L : Type v} {ι : Type w} [Fintype ι] [Field K]
    [Field L] [Algebra K L] {x : ι → L} (hx : AlgebraicIndependent K x) (E : IntermediateField K L)
    (hmem : ∀ i, x i ∈ E) : (Fintype.card ι : Cardinal.{v}) ≤ Algebra.trdeg K E := by
  have := lift_cardinalMk_le_trdeg_of_mem hx E hmem
  rwa [Cardinal.mk_fintype, Cardinal.lift_natCast, ← Cardinal.lift_natCast.{w, v},
    Cardinal.lift_le] at this

/-- A lower bound on transcendence degree from a Jacobian minor of integer polynomials. Under the
hypotheses of `algebraicIndependent_aeval_of_jacobian_minor`, with values in a field `L`
containing `K`, the field generated over `K` by all values `f_k(x)` has transcendence degree at
least the size of the minor. -/
theorem card_le_trdeg_adjoin_of_jacobian_minor {L : Type v} [Fintype ι] [DecidableEq ι]
    [CommRing S] [Field K] [CharZero K] [Field L] [Algebra K L] (f : κ → MvPolynomial σ ℤ)
    (r : ι → κ) (e : ι → σ) (a : σ → S)
    (h : (((jacobianMatrix fun i => map (Int.castRingHom S) (f i)).map (eval a)).submatrix
      r e).det ≠ 0)
    {x : σ → L} (hx : AlgebraicIndependent K x) :
    (Fintype.card ι : Cardinal.{v}) ≤ Algebra.trdeg K
      (IntermediateField.adjoin K (Set.range fun k => aeval x (map (Int.castRingHom K) (f k)))) :=
  card_le_trdeg_of_mem (algebraicIndependent_aeval_of_jacobian_minor f r e a h hx) _
    fun i => IntermediateField.subset_adjoin K _ ⟨r i, rfl⟩

end Integer

/-! Ranks and minors. -/

section Rank

variable {S V : Type*} [Field S] [AddCommGroup V] [Module S V]

/-- If the span of a finite family `v` of vectors has dimension at least `ρ`, then some `ρ`
members of `v` are linearly independent. -/
theorem exists_linearIndependent_comp_of_le_finrank {σ : Type*} [Finite σ] (v : σ → V) {ρ : ℕ}
    (h : ρ ≤ Module.finrank S (Submodule.span S (Set.range v))) :
    ∃ e : Fin ρ → σ, LinearIndependent S (v ∘ e) := by
  obtain ⟨τ, a, ha, hspan, hli⟩ := exists_linearIndependent' S v
  have : Finite τ := Finite.of_injective a ha
  have := Fintype.ofFinite τ
  rw [← hspan, finrank_span_eq_card hli] at h
  let g : Fin ρ ↪ τ := (Fin.castLEEmb h).trans (Fintype.equivFin τ).symm.toEmbedding
  exact ⟨a ∘ g, hli.comp g g.injective⟩

/-- A matrix over a field of rank at least `ρ` has a nonzero `ρ × ρ` minor. -/
theorem exists_submatrix_det_ne_zero_of_le_rank {κ σ : Type*} [Fintype κ] [Fintype σ]
    (M : Matrix κ σ S) {ρ : ℕ} (h : ρ ≤ M.rank) :
    ∃ (r : Fin ρ → κ) (e : Fin ρ → σ), (M.submatrix r e).det ≠ 0 := by
  rw [Matrix.rank_eq_finrank_span_cols] at h
  obtain ⟨e, he⟩ := exists_linearIndependent_comp_of_le_finrank M.col h
  have hN : (M.submatrix id e).rank = ρ := by
    rw [Matrix.rank_eq_finrank_span_cols]
    have : (M.submatrix id e).col = M.col ∘ e := by ext l i; rfl
    rw [this, finrank_span_eq_card he, Fintype.card_fin]
  rw [Matrix.rank_eq_finrank_span_row] at hN
  obtain ⟨r, hr⟩ := exists_linearIndependent_comp_of_le_finrank (M.submatrix id e).row hN.ge
  refine ⟨r, e, ?_⟩
  have hunit : IsUnit (M.submatrix r e) := by
    rw [← Matrix.linearIndependent_row_iff_isUnit]
    exact hr
  exact ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero

/-- The Jacobian criterion with a rank, for derivations of a field. Let `R → A` be injective,
where `A` is a field of characteristic zero, let `u` be a finite family in `A`, and let `D` be a
finite family of `R`-linear derivations of `A`. If the matrix `(D j (u i))_{i,j}` has rank at
least `ρ` over `A`, then some `ρ` members of `u` are algebraically independent over `R`. -/
theorem exists_algebraicIndependent_of_le_rank_derivation {R A κ σ : Type*} [CommRing R] [Field A]
    [CharZero A] [Algebra R A] [Fintype κ] [Fintype σ] (hR : Function.Injective (algebraMap R A))
    (u : κ → A) (D : σ → Derivation R A A) {ρ : ℕ}
    (h : ρ ≤ (Matrix.of fun i j => D j (u i)).rank) :
    ∃ r : Fin ρ → κ, AlgebraicIndependent R (u ∘ r) := by
  obtain ⟨r, e, hre⟩ := exists_submatrix_det_ne_zero_of_le_rank _ h
  exact ⟨r, algebraicIndependent_of_det_derivation_ne_zero hR (fun l => D (e l)) hre⟩

/-- A lower bound on transcendence degree from the rank of a matrix of derivatives. Let `K ⊆ L` be
fields with `L` of characteristic zero, let `u` be a finite family in `L`, and let `D` be a finite
family of `K`-linear derivations of `L`. If the matrix `(D j (u i))_{i,j}` has rank at least `ρ`
over `L`, then the subfield generated over `K` by `u` has transcendence degree at least `ρ`. -/
theorem le_trdeg_adjoin_of_le_rank_derivation {K : Type u} {L : Type v} {κ σ : Type*} [Field K]
    [Field L] [CharZero L] [Algebra K L] [Fintype κ] [Fintype σ] (u : κ → L)
    (D : σ → Derivation K L L) {ρ : ℕ} (h : ρ ≤ (Matrix.of fun i j => D j (u i)).rank) :
    (ρ : Cardinal.{v}) ≤ Algebra.trdeg K (IntermediateField.adjoin K (Set.range u)) := by
  obtain ⟨r, hr⟩ :=
    exists_algebraicIndependent_of_le_rank_derivation (algebraMap K L).injective u D h
  have := card_le_trdeg_of_mem hr (IntermediateField.adjoin K (Set.range u)) fun i =>
    IntermediateField.subset_adjoin K _ (Set.mem_range_self (r i))
  simpa using this

/-- The Jacobian criterion with a rank tested after reduction. Let `f` be a finite family of
integer polynomials in finitely many variables, let `S` be a field, for example `𝔽₂`, and let `a`
be a point with coordinates in `S`. Suppose the Jacobian matrix of the reductions of `f` to `S`,
evaluated at `a`, has rank at least `ρ`. Let `K` be a domain of characteristic zero and `x` a
point of a `K`-algebra with coordinates algebraically independent over `K`. Then some `ρ` of the
values `f_k(x)`, with the coefficients of `f` read in `K`, are algebraically independent over
`K`. -/
theorem exists_algebraicIndependent_of_le_rank_jacobian {σ κ K F : Type*} [Fintype σ]
    [Fintype κ] [CommRing K] [IsDomain K] [CharZero K] [CommRing F] [Algebra K F]
    (f : κ → MvPolynomial σ ℤ) (a : σ → S) {ρ : ℕ}
    (h : ρ ≤ ((jacobianMatrix fun i => map (Int.castRingHom S) (f i)).map (eval a)).rank)
    {x : σ → F} (hx : AlgebraicIndependent K x) :
    ∃ r : Fin ρ → κ,
      AlgebraicIndependent K fun i => aeval x (map (Int.castRingHom K) (f (r i))) := by
  obtain ⟨r, e, hre⟩ := exists_submatrix_det_ne_zero_of_le_rank _ h
  exact ⟨r, algebraicIndependent_aeval_of_jacobian_minor f r e a hre hx⟩

/-- A lower bound on transcendence degree from a Jacobian rank. Under the hypotheses of
`exists_algebraicIndependent_of_le_rank_jacobian`, with values in a field `L` containing `K`, the
field generated over `K` by all values `f_k(x)` has transcendence degree at least `ρ`. -/
theorem le_trdeg_adjoin_of_le_rank_jacobian {σ κ K : Type*} {L : Type v} [Fintype σ] [Fintype κ]
    [Field K] [CharZero K] [Field L] [Algebra K L] (f : κ → MvPolynomial σ ℤ) (a : σ → S)
    {ρ : ℕ} (h : ρ ≤ ((jacobianMatrix fun i => map (Int.castRingHom S) (f i)).map (eval a)).rank)
    {x : σ → L} (hx : AlgebraicIndependent K x) :
    (ρ : Cardinal.{v}) ≤ Algebra.trdeg K (IntermediateField.adjoin K
      (Set.range fun k => aeval x (map (Int.castRingHom K) (f k)))) := by
  obtain ⟨r, e, hre⟩ := exists_submatrix_det_ne_zero_of_le_rank _ h
  simpa using card_le_trdeg_adjoin_of_jacobian_minor f r e a hre hx

end Rank

end OpenTanuki
