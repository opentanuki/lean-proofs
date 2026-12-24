import OpenTanuki.AlgebraicGroups.Classical
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Projective
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Basis.Bilinear

/-! The projective linear group `PGL_n` as the automorphism group of the matrix algebra `M_n`. A
matrix `A` of degree `n²` acts on `n × n` matrices through their flattening `vec`, row by row:
`X ↦ unvec (A vec X)`. This identifies the matrices of degree `n²` with the linear endomorphisms
of `M_n(S)`. The group `PGL_n` is the closed subgroup of `GL_{n²} = GL(M_n)` of the invertible `A`
whose action preserves the identity and products. Its equations are linear and quadratic in the
entries of `A`: the action fixes `1`, and it carries each product `E_ab E_cd` of matrix units to
the product of the images. Its points over every commutative ring `S` are the automorphisms of the
`S`-algebra `M_n(S)`.

Conjugation `X ↦ g X g⁻¹` maps `GL_n` to `PGL_n`, with kernel the center of `GL_n(S)`, the
invertible scalar matrices. By the Skolem–Noether theorem, which Mathlib proves for the
endomorphisms of a projective module, every automorphism of the `K`-algebra `M_n(K)` over a field
`K` is conjugation by an invertible matrix. So the points of `PGL_n` over a field are
`GL_n(K)/K^×`, Mathlib's `Matrix.ProjGenLinGroup`. Over a commutative ring an automorphism of
`M_n(S)` need not be inner, and the points can be larger than `GL_n(S)/S^×`. -/

namespace OpenTanuki.AlgebraicGroups

open Matrix MvPolynomial GroupTheory.Coordinates

universe u v

namespace MatrixAlgGroup

section MatrixAction

variable (n : ℕ) (S : Type*) [CommRing S]

/-- The flattening `X ↦ vec X` of `n × n` matrices, row by row, as a linear equivalence. -/
def vecEquiv : Matrix (Fin n) (Fin n) S ≃ₗ[S] (Fin (n * n) → S) where
  toFun := vecOfMatrix
  invFun v := Matrix.of fun i j => v (finProdFinEquiv (i, j))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv X := by
    ext i j
    simp [vecOfMatrix]
  right_inv v := by
    funext k
    simp only [vecOfMatrix, Matrix.of_apply, Prod.mk.eta, Equiv.apply_symm_apply]

/-- The action `X ↦ unvec (A vec X)` of a matrix `A` of degree `n²` on `n × n` matrices, an
isomorphism of algebras from the matrices of degree `n²` onto the linear endomorphisms of
`M_n(S)`. -/
noncomputable def matrixAction :
    Matrix (Fin (n * n)) (Fin (n * n)) S ≃ₐ[S] Module.End S (Matrix (Fin n) (Fin n) S) :=
  Matrix.toLinAlgEquiv'.trans ((vecEquiv n S).symm.conjAlgEquiv S)

variable {n S}

theorem matrixAction_apply (A : Matrix (Fin (n * n)) (Fin (n * n)) S)
    (X : Matrix (Fin n) (Fin n) S) (i j : Fin n) :
    matrixAction n S A X i j = ∑ k, A (finProdFinEquiv (i, j)) k * vecOfMatrix X k :=
  rfl

theorem vecOfMatrix_single (a b : Fin n) :
    vecOfMatrix (Matrix.single a b (1 : S)) = Pi.single (finProdFinEquiv (a, b)) 1 := by
  funext k
  obtain ⟨⟨c, d⟩, rfl⟩ := finProdFinEquiv.surjective k
  simp only [vecOfMatrix, Equiv.symm_apply_apply, Matrix.single_apply, Pi.single_apply,
    EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  exact if_congr ⟨fun h => ⟨h.1.symm, h.2.symm⟩, fun h => ⟨h.1.symm, h.2.symm⟩⟩ rfl rfl

/-- The action of `A` sends the matrix unit `E_ab` to the column of `A` at `(a, b)`. -/
theorem matrixAction_single (A : Matrix (Fin (n * n)) (Fin (n * n)) S) (a b i j : Fin n) :
    matrixAction n S A (Matrix.single a b 1) i j =
      A (finProdFinEquiv (i, j)) (finProdFinEquiv (a, b)) := by
  rw [matrixAction_apply, vecOfMatrix_single]
  simp [Pi.single_apply]

theorem matrixAction_one_apply (A : Matrix (Fin (n * n)) (Fin (n * n)) S) (i j : Fin n) :
    matrixAction n S A 1 i j = ∑ l, A (finProdFinEquiv (i, j)) (finProdFinEquiv (l, l)) := by
  rw [matrixAction_apply, ← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
  simp [vecOfMatrix, Matrix.one_apply]

private theorem matrixAction_single_mul_single (A : Matrix (Fin (n * n)) (Fin (n * n)) S)
    (a b c d i j : Fin n) :
    matrixAction n S A (Matrix.single a b 1 * Matrix.single c d 1) i j =
      if b = c then A (finProdFinEquiv (i, j)) (finProdFinEquiv (a, d)) else 0 := by
  by_cases h : b = c
  · subst h
    rw [single_mul_single_same, one_mul, matrixAction_single, ite_eq_left rfl]
  · rw [single_mul_single_of_ne (1 : S) a b c h (1 : S), map_zero, ite_eq_right h, Matrix.zero_apply]

private theorem matrixAction_single_mul_matrixAction_single
    (A : Matrix (Fin (n * n)) (Fin (n * n)) S) (a b c d i j : Fin n) :
    (matrixAction n S A (Matrix.single a b 1) * matrixAction n S A (Matrix.single c d 1)) i j =
      ∑ k, A (finProdFinEquiv (i, k)) (finProdFinEquiv (a, b)) *
        A (finProdFinEquiv (k, j)) (finProdFinEquiv (c, d)) := by
  simp only [Matrix.mul_apply, matrixAction_single]

/-- The action of `A` is a homomorphism of algebras: it fixes `1` and preserves products. -/
def PreservesProducts (A : Matrix (Fin (n * n)) (Fin (n * n)) S) : Prop :=
  matrixAction n S A 1 = 1 ∧
    ∀ X Y, matrixAction n S A (X * Y) = matrixAction n S A X * matrixAction n S A Y

/-- The action of `A` is a homomorphism of algebras exactly when it fixes `1` and carries each
product `E_ab E_cd` of matrix units to the product of the images, conditions linear and quadratic
in the entries of `A`. -/
theorem preservesProducts_iff (A : Matrix (Fin (n * n)) (Fin (n * n)) S) :
    PreservesProducts A ↔
      (∀ i j : Fin n,
        ∑ l, A (finProdFinEquiv (i, j)) (finProdFinEquiv (l, l)) = if i = j then 1 else 0) ∧
      ∀ a b c d i j : Fin n,
        (if b = c then A (finProdFinEquiv (i, j)) (finProdFinEquiv (a, d)) else 0) =
          ∑ k, A (finProdFinEquiv (i, k)) (finProdFinEquiv (a, b)) *
            A (finProdFinEquiv (k, j)) (finProdFinEquiv (c, d)) := by
  constructor
  · rintro ⟨h1, hm⟩
    refine ⟨fun i j => ?_, fun a b c d i j => ?_⟩
    · rw [← matrixAction_one_apply, h1, Matrix.one_apply]
    · rw [← matrixAction_single_mul_single, ← matrixAction_single_mul_matrixAction_single, hm]
  · rintro ⟨h1, hm⟩
    refine ⟨Matrix.ext fun i j => ?_, fun X Y => ?_⟩
    · rw [matrixAction_one_apply, h1, Matrix.one_apply]
    · let φ := matrixAction n S A
      have hB : (LinearMap.mul S (Matrix (Fin n) (Fin n) S)).compr₂ φ =
          (LinearMap.mul S (Matrix (Fin n) (Fin n) S)).compl₁₂ φ φ := by
        refine LinearMap.ext_basis (Matrix.stdBasis S (Fin n) (Fin n))
          (Matrix.stdBasis S (Fin n) (Fin n)) fun p q => ?_
        obtain ⟨a, b⟩ := p
        obtain ⟨c, d⟩ := q
        simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply',
          Matrix.stdBasis_eq_single]
        refine Matrix.ext fun i j => ?_
        rw [matrixAction_single_mul_single, matrixAction_single_mul_matrixAction_single]
        exact hm a b c d i j
      have := congrArg (fun B => B X Y) hB
      simpa only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, LinearMap.mul_apply'] using
        this

variable (n S)

/-- The matrix of degree `n²` of an automorphism of the algebra `M_n(S)`, in the basis of matrix
units ordered as by `vec`. -/
noncomputable def algEquivToGL :
    (Matrix (Fin n) (Fin n) S ≃ₐ[S] Matrix (Fin n) (Fin n) S) →* GL (Fin (n * n)) S where
  toFun f :=
    { val := (matrixAction n S).symm f.toLinearMap
      inv := (matrixAction n S).symm f.symm.toLinearMap
      val_inv := by
        rw [← map_mul, ← map_one (matrixAction n S).symm]
        congr 1
        exact LinearMap.ext fun X => f.apply_symm_apply X
      inv_val := by
        rw [← map_mul, ← map_one (matrixAction n S).symm]
        congr 1
        exact LinearMap.ext fun X => f.symm_apply_apply X }
  map_one' := Units.ext (by
    change (matrixAction n S).symm (1 : Matrix (Fin n) (Fin n) S ≃ₐ[S] _).toLinearMap = 1
    rw [← map_one (matrixAction n S).symm]
    congr 1)
  map_mul' f g := Units.ext (by
    change (matrixAction n S).symm (f * g).toLinearMap =
      (matrixAction n S).symm f.toLinearMap * (matrixAction n S).symm g.toLinearMap
    rw [← map_mul]
    congr 1)

variable {n S}

theorem matrixAction_algEquivToGL (f : Matrix (Fin n) (Fin n) S ≃ₐ[S] Matrix (Fin n) (Fin n) S) :
    matrixAction n S (algEquivToGL n S f).val = f.toLinearMap :=
  AlgEquiv.apply_symm_apply _ _

theorem algEquivToGL_injective : Function.Injective (algEquivToGL n S) := fun f g h => by
  have := matrixAction_algEquivToGL f
  rw [h, matrixAction_algEquivToGL] at this
  exact AlgEquiv.ext fun X => (LinearMap.congr_fun this X).symm

/-- An invertible matrix of degree `n²` is the matrix of an automorphism of `M_n(S)` exactly when
its action preserves the identity and products. -/
theorem mem_range_algEquivToGL_iff (g : GL (Fin (n * n)) S) :
    g ∈ (algEquivToGL n S).range ↔ PreservesProducts g.val := by
  constructor
  · rintro ⟨f, rfl⟩
    rw [PreservesProducts, matrixAction_algEquivToGL]
    exact ⟨map_one f, map_mul f⟩
  · rintro ⟨h1, hm⟩
    let e : Matrix (Fin n) (Fin n) S ≃ₗ[S] Matrix (Fin n) (Fin n) S :=
      LinearEquiv.ofLinearMap (matrixAction n S g.val) (matrixAction n S (g⁻¹).val)
        (by rw [← Module.End.mul_eq_comp, ← map_mul, Units.mul_inv, map_one, Module.End.one_eq_id])
        (by rw [← Module.End.mul_eq_comp, ← map_mul, Units.inv_mul, map_one, Module.End.one_eq_id])
    refine ⟨AlgEquiv.ofLinearEquiv e h1 hm, Units.ext ?_⟩
    change (matrixAction n S).symm (AlgEquiv.ofLinearEquiv e h1 hm).toLinearMap = g.val
    rw [show (AlgEquiv.ofLinearEquiv e h1 hm).toLinearMap = matrixAction n S g.val from
      LinearMap.ext fun _ => rfl, AlgEquiv.symm_apply_apply]

end MatrixAction

section Equations

variable (R : Type u) [CommRing R] (n : ℕ)

/-- The variable of the entry `(p, q)` of a matrix of degree `n²`. -/
private noncomputable def pglVariable (p q : Fin (n * n)) :
    MvPolynomial (Fin (n * n * (n * n) + 1)) R :=
  matrixVariables R (n := n * n) Fin.castSucc p q

/-- The equation `∑_l A_{(i,j),(l,l)} = δ_ij`: the action fixes the identity. -/
private noncomputable def unitEquation (x : Fin n × Fin n) :
    MvPolynomial (Fin (n * n * (n * n) + 1)) R :=
  ∑ l, pglVariable R n (finProdFinEquiv x) (finProdFinEquiv (l, l)) - if x.1 = x.2 then 1 else 0

/-- The equation of the entry `(i, j)` of `A(E_ab E_cd) - A(E_ab) A(E_cd)`. -/
private noncomputable def productEquation
    (x : (Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n)) :
    MvPolynomial (Fin (n * n * (n * n) + 1)) R :=
  (if x.1.2 = x.2.1.1 then
      pglVariable R n (finProdFinEquiv x.2.2) (finProdFinEquiv (x.1.1, x.2.1.2)) else 0) -
    ∑ k, pglVariable R n (finProdFinEquiv (x.2.2.1, k)) (finProdFinEquiv x.1) *
      pglVariable R n (finProdFinEquiv (k, x.2.2.2)) (finProdFinEquiv x.2.1)

/-- The equations of `PGL_n` in the entries of a matrix of degree `n²`. -/
private noncomputable def pglEquations :
    Fin (Fintype.card (Fin n × Fin n) +
      Fintype.card ((Fin n × Fin n) × (Fin n × Fin n) × (Fin n × Fin n))) →
      MvPolynomial (Fin (n * n * (n * n) + 1)) R :=
  Fin.append (fun k => unitEquation R n ((Fintype.equivFin _).symm k))
    (fun k => productEquation R n ((Fintype.equivFin _).symm k))

private theorem aeval_pglVariable {S : Type*} [CommRing S] [Algebra R S]
    (g : GL (Fin (n * n)) S) (p q : Fin (n * n)) :
    aeval (coordinates g) (pglVariable R n p q) = g.val p q := by
  have := congrFun (congrFun (aeval_matrixVariables_coordinates (R := R) g) p) q
  simpa only [pglVariable, AlgHom.mapMatrix_apply, Matrix.map_apply] using this

private theorem pgl_iff {S : Type v} [CommRing S] [Algebra R S] (g : GL (Fin (n * n)) S) :
    Satisfies (pglEquations R n) g ↔ g ∈ (algEquivToGL n S).range := by
  rw [mem_range_algEquivToGL_iff, preservesProducts_iff, pglEquations, satisfies_append]
  unfold Satisfies
  refine and_congr ?_ ?_
  · refine ((Fintype.equivFin (Fin n × Fin n)).symm.surjective.forall
      (p := fun x => aeval (coordinates g) (unitEquation R n x) = 0)).symm.trans ?_
    refine ⟨fun h i j => ?_, fun h x => ?_⟩
    · have := h (i, j)
      simp only [unitEquation, map_sub, map_sum, aeval_pglVariable, apply_ite (aeval _),
        map_one, map_zero, sub_eq_zero] at this
      exact this
    · simp only [unitEquation, map_sub, map_sum, aeval_pglVariable, apply_ite (aeval _),
        map_one, map_zero, sub_eq_zero]
      exact h x.1 x.2
  · refine ((Fintype.equivFin _).symm.surjective.forall
      (p := fun x => aeval (coordinates g) (productEquation R n x) = 0)).symm.trans ?_
    refine ⟨fun h a b c d i j => ?_, fun h x => ?_⟩
    · have := h ((a, b), (c, d), (i, j))
      simp only [productEquation, map_sub, map_sum, map_mul, aeval_pglVariable,
        apply_ite (aeval _), map_zero, sub_eq_zero] at this
      exact this
    · simp only [productEquation, map_sub, map_sum, map_mul, aeval_pglVariable,
        apply_ite (aeval _), map_zero, sub_eq_zero]
      exact h x.1.1 x.1.2 x.2.1.1 x.2.1.2 x.2.2.1 x.2.2.2

/-- The projective linear group `PGL_n`, the automorphism group of the matrix algebra `M_n`, as the
closed subgroup of `GL(M_n) = GL_{n²}` of the matrices whose action on `M_n` through `vec`
preserves the identity and products. -/
noncomputable def projectiveLinear : MatrixAlgGroup.{u, v} R (n * n) :=
  ofSubgroups (pglEquations R n) (fun S _ _ => (algEquivToGL n S).range)
    (fun _ _ _ g => pgl_iff R n g)

variable (S : Type v) [CommRing S] [Algebra R S]

theorem points_projectiveLinear :
    (projectiveLinear.{u, v} R n).points S = (algEquivToGL n S).range := by
  rw [projectiveLinear, points_ofSubgroups]

/-- The points of `PGL_n` are the invertible matrices of degree `n²` whose action on `M_n(S)`
preserves the identity and products. -/
theorem mem_points_projectiveLinear (g : GL (Fin (n * n)) S) :
    g ∈ (projectiveLinear.{u, v} R n).points S ↔ PreservesProducts g.val := by
  rw [points_projectiveLinear, mem_range_algEquivToGL_iff]

/-- The points of `PGL_n` over `S` are the automorphisms of the `S`-algebra `M_n(S)`. -/
noncomputable def pointsEquivAlgEquiv :
    (projectiveLinear.{u, v} R n).points S ≃*
      (Matrix (Fin n) (Fin n) S ≃ₐ[S] Matrix (Fin n) (Fin n) S) :=
  (MulEquiv.subgroupCongr (points_projectiveLinear R n S)).trans
    (MonoidHom.ofInjective (algEquivToGL_injective (n := n) (S := S))).symm

/-- The point of `PGL_n` attached to an automorphism `f` of `M_n(S)` is the matrix of `f`. -/
theorem pointsEquivAlgEquiv_symm_apply_val
    (f : Matrix (Fin n) (Fin n) S ≃ₐ[S] Matrix (Fin n) (Fin n) S) :
    ((pointsEquivAlgEquiv R n S).symm f).val = algEquivToGL n S f := by
  rfl

end Equations

section Conjugation

variable (n : ℕ) (S : Type*) [CommRing S]

/-- Conjugation `X ↦ g X g⁻¹` by an invertible matrix, an automorphism of the algebra `M_n(S)`,
as a homomorphism from `GL_n(S)`. -/
noncomputable def conjAlgEquiv :
    GL (Fin n) S →* (Matrix (Fin n) (Fin n) S ≃ₐ[S] Matrix (Fin n) (Fin n) S) where
  toFun g :=
    { toFun := fun X => g.val * X * (g⁻¹).val
      invFun := fun X => (g⁻¹).val * X * g.val
      left_inv := fun X => by
        change (g⁻¹).val * (g.val * X * (g⁻¹).val) * g.val = X
        rw [mul_assoc g.val, Units.inv_mul_cancel_left, Units.inv_mul_cancel_right]
      right_inv := fun X => by
        change g.val * ((g⁻¹).val * X * g.val) * (g⁻¹).val = X
        rw [mul_assoc (g⁻¹).val, Units.mul_inv_cancel_left, Units.mul_inv_cancel_right]
      map_mul' := fun X Y => by
        simp only [mul_assoc, Units.inv_mul_cancel_left]
      map_add' := fun X Y => by
        simp only [mul_add, add_mul]
      commutes' := fun r => by
        rw [← Algebra.commutes, Units.mul_inv_cancel_right] }
  map_one' := AlgEquiv.ext fun X => by
    change (1 : GL (Fin n) S).val * X * (1⁻¹ : GL (Fin n) S).val = X
    simp
  map_mul' g h := AlgEquiv.ext fun X => by
    change (g * h).val * X * ((g * h)⁻¹).val = g.val * (h.val * X * (h⁻¹).val) * (g⁻¹).val
    simp only [_root_.mul_inv_rev, Units.val_mul, mul_assoc]

variable {n S}

@[simp] theorem conjAlgEquiv_apply (g : GL (Fin n) S) (X : Matrix (Fin n) (Fin n) S) :
    conjAlgEquiv n S g X = g.val * X * (g⁻¹).val :=
  rfl

/-- Conjugation by `g` is the identity exactly when `g` lies in the center of `GL_n(S)`, the
invertible scalar matrices. -/
theorem ker_conjAlgEquiv : (conjAlgEquiv n S).ker = Subgroup.center (GL (Fin n) S) := by
  ext g
  rw [MonoidHom.mem_ker, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  constructor
  · intro h
    refine mem_range_scalar_of_commute_single fun i j _ => ?_
    have hE := congrArg (fun f => f (Matrix.single i j (1 : S))) h
    simp only [conjAlgEquiv_apply, AlgEquiv.one_apply] at hE
    change Matrix.single i j 1 * g.val = g.val * Matrix.single i j 1
    calc Matrix.single i j 1 * g.val = g.val * Matrix.single i j 1 * (g⁻¹).val * g.val := by
          rw [hE]
      _ = g.val * Matrix.single i j 1 := Units.inv_mul_cancel_right _ _
  · rintro ⟨r, hr⟩
    refine AlgEquiv.ext fun X => ?_
    rw [conjAlgEquiv_apply, AlgEquiv.one_apply]
    have hc : g.val * X = X * g.val := by
      rw [← hr]
      exact Matrix.scalar_commute r (fun r' => Commute.all r r') X
    rw [hc, Units.mul_inv_cancel_right]

/-- Skolem–Noether for matrices over a field: every automorphism of the `K`-algebra `M_n(K)` is
conjugation by an invertible matrix. -/
theorem exists_conjAlgEquiv_eq {K : Type*} [Field K]
    (f : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin n) (Fin n) K) :
    ∃ g : GL (Fin n) K, conjAlgEquiv n K g = f := by
  let e : Matrix (Fin n) (Fin n) K ≃ₐ[K] Module.End K (Fin n → K) := Matrix.toLinAlgEquiv'
  obtain ⟨T, hT⟩ := ((e.symm.trans f).trans e).eq_linearEquivConjAlgEquiv
  let g : GL (Fin n) K :=
    { val := e.symm T.toLinearMap
      inv := e.symm T.symm.toLinearMap
      val_inv := by
        rw [← map_mul, ← map_one e.symm]
        congr 1
        exact LinearMap.ext fun x => T.apply_symm_apply x
      inv_val := by
        rw [← map_mul, ← map_one e.symm]
        congr 1
        exact LinearMap.ext fun x => T.symm_apply_apply x }
  refine ⟨g, AlgEquiv.ext fun X => e.injective ?_⟩
  change e (e.symm T.toLinearMap * X * e.symm T.symm.toLinearMap) = e (f X)
  rw [map_mul, map_mul, AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  have := congrArg (fun φ => φ (e X)) hT
  simp only [AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply,
    LinearEquiv.conjAlgEquiv_apply] at this
  rw [this]
  rfl

/-- Over a field, conjugation maps `GL_n(K)` onto the automorphisms of `M_n(K)`. -/
theorem conjAlgEquiv_surjective (K : Type*) [Field K] : Function.Surjective (conjAlgEquiv n K) :=
  fun f => exists_conjAlgEquiv_eq f

end Conjugation

section Projection

variable (R : Type u) [CommRing R] (n : ℕ) (S : Type v) [CommRing S] [Algebra R S]

/-- The homomorphism `GL_n → PGL_n`, conjugation `X ↦ g X g⁻¹` written as a matrix of degree
`n²`. -/
noncomputable def toProjectiveLinear : GL (Fin n) S →* (projectiveLinear.{u, v} R n).points S :=
  (pointsEquivAlgEquiv R n S).symm.toMonoidHom.comp (conjAlgEquiv n S)

/-- The image of `g` in `PGL_n` has the entry `g_ia (g⁻¹)_bj` at the position
`((i, j), (a, b))`: it is the matrix `g ⊗ (g⁻¹)ᵀ` of `X ↦ g X g⁻¹` on row-wise flattened matrices,
polynomial in the entries of `g` and `g⁻¹`. -/
theorem toProjectiveLinear_apply (g : GL (Fin n) S) (a b i j : Fin n) :
    (toProjectiveLinear R n S g).val.val (finProdFinEquiv (i, j)) (finProdFinEquiv (a, b)) =
      g.val i a * (g⁻¹).val b j := by
  have h := matrixAction_single (algEquivToGL n S (conjAlgEquiv n S g)).val a b i j
  rw [matrixAction_algEquivToGL, AlgEquiv.toLinearMap_apply, conjAlgEquiv_apply] at h
  change (algEquivToGL n S (conjAlgEquiv n S g)).val (finProdFinEquiv (i, j))
    (finProdFinEquiv (a, b)) = _
  rw [← h]
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq, ite_mul]

/-- The kernel of `GL_n(S) → PGL_n(S)` is the center of `GL_n(S)`, the invertible scalar
matrices. -/
theorem ker_toProjectiveLinear :
    (toProjectiveLinear R n S).ker = Subgroup.center (GL (Fin n) S) := by
  rw [← ker_conjAlgEquiv]
  ext g
  simp only [MonoidHom.mem_ker, toProjectiveLinear, MonoidHom.comp_apply,
    MulEquiv.coe_toMonoidHom, MulEquiv.map_eq_one_iff]

/-- The kernel of `GL_n(S) → PGL_n(S)` is the image of the units of `S` as scalar matrices. -/
theorem ker_toProjectiveLinear_eq_range_scalar :
    (toProjectiveLinear R n S).ker = (GeneralLinearGroup.scalar (Fin n)).range := by
  rw [ker_toProjectiveLinear, GeneralLinearGroup.center_eq_range_scalar]

variable (K : Type v) [Field K] [Algebra R K]

/-- Over a field, every point of `PGL_n` is the image of an invertible matrix (Skolem–Noether). -/
theorem toProjectiveLinear_surjective : Function.Surjective (toProjectiveLinear R n K) := by
  intro x
  obtain ⟨g, hg⟩ := conjAlgEquiv_surjective (n := n) K (pointsEquivAlgEquiv R n K x)
  refine ⟨g, ?_⟩
  rw [toProjectiveLinear, MonoidHom.comp_apply, hg, MulEquiv.coe_toMonoidHom,
    MulEquiv.symm_apply_apply]

/-- Over a field `K`, the points of `PGL_n` are `GL_n(K)/K^×`, Mathlib's projective general linear
group, the quotient of `GL_n(K)` by its center. -/
noncomputable def projGenLinGroupEquivPoints :
    Matrix.ProjGenLinGroup (Fin n) K ≃* (projectiveLinear.{u, v} R n).points K :=
  (QuotientGroup.quotientMulEquivOfEq (ker_toProjectiveLinear R n K).symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective _ (toProjectiveLinear_surjective R n K))

/-- The isomorphism `projGenLinGroupEquivPoints` sends the class of `g` to its image in `PGL_n`. -/
theorem projGenLinGroupEquivPoints_mk (g : GL (Fin n) K) :
    projGenLinGroupEquivPoints R n K (Matrix.ProjGenLinGroup.mk g) = toProjectiveLinear R n K g :=
  rfl

end Projection

end MatrixAlgGroup

end OpenTanuki.AlgebraicGroups
