import OpenTanuki.AlgebraicGroups.LieAlgebra
import OpenTanuki.Tensor.SparsePivotNonzero
import Catalogue.Octonions
import Catalogue.SplitOctonions
import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Algebra.Lie.Subalgebra

/-! The automorphism group of a finite free algebra with structure constants `T` over `R`, as the
matrix group of the invertible `g` with `g (e_i e_j) = (g e_i)(g e_j)` for all basis vectors: the
`d³` equations `∑_l T_{ijl} g_{kl} = ∑_{a,b} T_{abk} g_{ai} g_{bj}` in the entries of `g`. Its
points over an `R`-algebra `S` are the invertible matrices preserving the product over `S`.

The group `G₂` is the automorphism group of the octonions in the basis `e_0, …, e_7` (the compact
form, `G2`), and of the split octonions in the basis `e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2`
(the split form, `splitG2`). The derivations of the product, the matrices `D` with
`D (xy) = (D x) y + x (D y)`, form a Lie subalgebra of the matrices, and they are the Lie algebra
of the automorphism group. Over every field the derivations of the split octonions have dimension
`14`, and so do those of the octonions over every field of characteristic other than `2`, so both
forms of `G₂` have a Lie algebra of dimension `14`; the proofs use a sparse pivot certificate for
`50` independent equations and an explicit basis of `14` derivations. -/

namespace OpenTanuki.AlgebraicGroups

open Matrix MvPolynomial Catalogue TrivSqZeroExt

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

section Products

variable {S : Type*} [CommRing S] {d : ℕ}

/-- A matrix `g` preserves the product with structure constants `T`:
`g (T.eval x y) = T.eval (g x) (g y)` for all coordinate vectors `x` and `y`. -/
def IsTensorHom (T : Tensor d d d S) (g : Matrix (Fin d) (Fin d) S) : Prop :=
  ∀ x y : Fin d → S, g *ᵥ T.eval x y = T.eval (g *ᵥ x) (g *ᵥ y)

/-- A matrix `D` is a derivation of the product with structure constants `T`:
`D (T.eval x y) = T.eval (D x) y + T.eval x (D y)` for all coordinate vectors `x` and `y`. -/
def IsTensorDerivation (T : Tensor d d d S) (D : Matrix (Fin d) (Fin d) S) : Prop :=
  ∀ x y : Fin d → S, D *ᵥ T.eval x y = T.eval (D *ᵥ x) y + T.eval x (D *ᵥ y)

private theorem eval_single_single (T : Tensor d d d S) (i j : Fin d) :
    T.eval (Pi.single i 1) (Pi.single j 1) = fun k => T i j k :=
  funext fun k => Tensor.eval_single T i j k

private theorem mulVec_single (g : Matrix (Fin d) (Fin d) S) (i : Fin d) :
    g *ᵥ Pi.single i 1 = fun a => g a i := by
  rw [Matrix.mulVec_single_one]
  rfl

/-- A matrix preserves the product exactly when it does on pairs of basis vectors:
`∑_l T_{ijl} g_{kl} = ∑_{a,b} T_{abk} g_{ai} g_{bj}`. -/
theorem isTensorHom_iff (T : Tensor d d d S) (g : Matrix (Fin d) (Fin d) S) :
    IsTensorHom T g ↔
      ∀ i j k, ∑ l, T i j l * g k l = ∑ a, ∑ b, T a b k * g a i * g b j := by
  constructor
  · intro h i j k
    have e := congrFun (h (Pi.single i 1) (Pi.single j 1)) k
    rw [eval_single_single, mulVec_single, mulVec_single] at e
    simp only [mulVec, dotProduct, Tensor.eval] at e
    rw [← e]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  · intro h
    have key : (tensorBilin T).compr₂ g.mulVecLin =
        (tensorBilin T).compl₁₂ g.mulVecLin g.mulVecLin := by
      refine LinearMap.ext_basis (Pi.basisFun S (Fin d)) (Pi.basisFun S (Fin d)) fun i j => ?_
      simp only [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, Pi.basisFun_apply,
        Matrix.mulVecLin_apply, tensorBilin_apply, eval_single_single, mulVec_single]
      funext k
      simp only [mulVec, dotProduct, Tensor.eval]
      rw [← h i j k]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    intro x y
    exact LinearMap.congr_fun₂ key x y

/-- A matrix is a derivation exactly when it is one on pairs of basis vectors:
`∑_l T_{ijl} D_{kl} = ∑_a T_{ajk} D_{ai} + ∑_b T_{ibk} D_{bj}`. -/
theorem isTensorDerivation_iff (T : Tensor d d d S) (D : Matrix (Fin d) (Fin d) S) :
    IsTensorDerivation T D ↔
      ∀ i j k, ∑ l, T i j l * D k l = ∑ a, T a j k * D a i + ∑ b, T i b k * D b j := by
  have hsing : ∀ i j k, (D *ᵥ T.eval (Pi.single i 1) (Pi.single j 1)) k = ∑ l, T i j l * D k l ∧
      (T.eval (D *ᵥ Pi.single i 1) (Pi.single j 1) + T.eval (Pi.single i 1)
        (D *ᵥ Pi.single j 1)) k = ∑ a, T a j k * D a i + ∑ b, T i b k * D b j := by
    intro i j k
    refine ⟨?_, ?_⟩
    · rw [eval_single_single]
      simp only [mulVec, dotProduct]
      exact Finset.sum_congr rfl fun l _ => mul_comm _ _
    · rw [mulVec_single, mulVec_single]
      simp only [Pi.add_apply, Tensor.eval]
      congr 1
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single j (fun b _ hb => by rw [Pi.single_eq_of_ne hb, mul_zero])
          (by simp), Pi.single_eq_same, mul_one]
      · rw [Finset.sum_eq_single i (fun a _ ha => Finset.sum_eq_zero fun b _ => by
          rw [Pi.single_eq_of_ne ha, mul_zero, zero_mul]) (by simp)]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Pi.single_eq_same, mul_one]
  constructor
  · intro h i j k
    rw [← (hsing i j k).1, ← (hsing i j k).2, h]
  · intro h
    have key : (tensorBilin T).compr₂ D.mulVecLin =
        (tensorBilin T).compl₁₂ D.mulVecLin LinearMap.id +
          (tensorBilin T).compl₁₂ LinearMap.id D.mulVecLin := by
      refine LinearMap.ext_basis (Pi.basisFun S (Fin d)) (Pi.basisFun S (Fin d)) fun i j => ?_
      simp only [LinearMap.compr₂_apply, LinearMap.add_apply, LinearMap.compl₁₂_apply,
        Pi.basisFun_apply, Matrix.mulVecLin_apply, tensorBilin_apply, LinearMap.id_apply]
      funext k
      rw [(hsing i j k).1, h i j k, ← (hsing i j k).2]
    intro x y
    exact LinearMap.congr_fun₂ key x y

theorem isTensorHom_one (T : Tensor d d d S) : IsTensorHom T 1 := fun x y => by
  simp only [Matrix.one_mulVec]

theorem IsTensorHom.mul {T : Tensor d d d S} {g h : Matrix (Fin d) (Fin d) S}
    (hg : IsTensorHom T g) (hh : IsTensorHom T h) : IsTensorHom T (g * h) := fun x y => by
  rw [← Matrix.mulVec_mulVec, hh, hg, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]

theorem IsTensorHom.inv {T : Tensor d d d S} (g : GL (Fin d) S) (hg : IsTensorHom T g.val) :
    IsTensorHom T g⁻¹.val := fun x y => by
  have hx : g.val *ᵥ (g⁻¹.val *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  have hy : g.val *ᵥ (g⁻¹.val *ᵥ y) = y := by
    rw [Matrix.mulVec_mulVec, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
  conv_lhs => rw [← hx, ← hy, ← hg, Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel,
    Units.val_one, Matrix.one_mulVec]

/-- The derivations of the product with structure constants `T`, a Lie subalgebra of the
matrices with the commutator bracket. -/
def tensorDerivations (T : Tensor d d d S) : LieSubalgebra S (Matrix (Fin d) (Fin d) S) where
  carrier := {D | IsTensorDerivation T D}
  add_mem' {D E} hD hE x y := by
    change (D + E) *ᵥ T.eval x y = T.eval ((D + E) *ᵥ x) y + T.eval x ((D + E) *ᵥ y)
    simp only [Matrix.add_mulVec, hD x y, hE x y]
    change _ = tensorBilin T (D *ᵥ x + E *ᵥ x) y + tensorBilin T x (D *ᵥ y + E *ᵥ y)
    simp only [map_add, LinearMap.add_apply, tensorBilin_apply]
    abel
  zero_mem' x y := by
    change (0 : Matrix (Fin d) (Fin d) S) *ᵥ T.eval x y = T.eval (0 *ᵥ x) y + T.eval x (0 *ᵥ y)
    simp only [Matrix.zero_mulVec]
    change (0 : Fin d → S) = tensorBilin T 0 y + tensorBilin T x 0
    simp only [map_zero, LinearMap.zero_apply, add_zero]
  smul_mem' c D hD x y := by
    change (c • D) *ᵥ T.eval x y = T.eval ((c • D) *ᵥ x) y + T.eval x ((c • D) *ᵥ y)
    simp only [Matrix.smul_mulVec, hD x y, smul_add]
    change _ = tensorBilin T (c • D *ᵥ x) y + tensorBilin T x (c • D *ᵥ y)
    simp only [map_smul, LinearMap.smul_apply, tensorBilin_apply]
  lie_mem' {D E} hD hE x y := by
    have hD' : ∀ x y, D *ᵥ tensorBilin T x y =
        tensorBilin T (D *ᵥ x) y + tensorBilin T x (D *ᵥ y) := hD
    have hE' : ∀ x y, E *ᵥ tensorBilin T x y =
        tensorBilin T (E *ᵥ x) y + tensorBilin T x (E *ᵥ y) := hE
    change (D * E - E * D) *ᵥ tensorBilin T x y =
      tensorBilin T ((D * E - E * D) *ᵥ x) y + tensorBilin T x ((D * E - E * D) *ᵥ y)
    simp only [Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, hD', hE', Matrix.mulVec_add, map_sub,
      LinearMap.sub_apply]
    abel

theorem mem_tensorDerivations {T : Tensor d d d S} {D : Matrix (Fin d) (Fin d) S} :
    D ∈ tensorDerivations T ↔ IsTensorDerivation T D := Iff.rfl

/-- A ring homomorphism carries derivations to derivations of the image structure constants. -/
theorem IsTensorDerivation.map {S' : Type*} [CommRing S'] (f : S →+* S') {T : Tensor d d d S}
    {D : Matrix (Fin d) (Fin d) S} (hD : IsTensorDerivation T D) :
    IsTensorDerivation (fun i j k => f (T i j k)) (D.map f) := by
  rw [isTensorDerivation_iff] at hD ⊢
  intro i j k
  have e := congrArg f (hD i j k)
  simpa only [map_add, map_sum, map_mul, Matrix.map_apply] using e

end Products

namespace MatrixAlgGroup

variable {R : Type u} [CommRing R] {d : ℕ}

/-- The position of the entry `(r, c)` among the row-major entries and the inverse
determinant. -/
def entryIndex (r c : Fin d) : Fin (d * d + 1) :=
  (finProdFinEquiv (r, c)).castSucc

@[simp] theorem coordinates_entryIndex {S : Type*} [CommRing S] (g : GL (Fin d) S) (r c : Fin d) :
    coordinates g (entryIndex r c) = g.val r c := by
  simp only [entryIndex, coordinates_castSucc, vecOfMatrix, Equiv.symm_apply_apply]

/-- The equation `∑_l T_{ijl} g_{kl} - ∑_{a,b} T_{abk} g_{ai} g_{bj}` of the automorphism group,
in the entries `g_{rc}`. -/
noncomputable def autEquation (T : Tensor d d d R) (i j k : Fin d) :
    MvPolynomial (Fin (d * d + 1)) R :=
  ∑ l, C (T i j l) * X (entryIndex k l) -
    ∑ a, ∑ b, C (T a b k) * X (entryIndex a i) * X (entryIndex b j)

theorem aeval_autEquation {S : Type*} [CommRing S] [Algebra R S] (T : Tensor d d d R)
    (g : GL (Fin d) S) (i j k : Fin d) :
    aeval (coordinates g) (autEquation T i j k) =
      ∑ l, algebraMap R S (T i j l) * g.val k l -
        ∑ a, ∑ b, algebraMap R S (T a b k) * g.val a i * g.val b j := by
  simp only [autEquation, map_sub, map_sum, map_mul, aeval_C, aeval_X, coordinates_entryIndex]

/-- The equations of the automorphism group, indexed by the triples `(i, j, k)` in the order of
`finProdFinEquiv`. -/
noncomputable def autEquations (T : Tensor d d d R) :
    Fin (d * d * d) → MvPolynomial (Fin (d * d + 1)) R := fun e =>
  autEquation T (finProdFinEquiv.symm (finProdFinEquiv.symm e).1).1
    (finProdFinEquiv.symm (finProdFinEquiv.symm e).1).2 (finProdFinEquiv.symm e).2

/-- An invertible matrix satisfies the equations exactly when it preserves the product with the
structure constants mapped to `S`. -/
theorem satisfies_autEquations_iff {S : Type*} [CommRing S] [Algebra R S] (T : Tensor d d d R)
    (g : GL (Fin d) S) :
    Satisfies (autEquations T) g ↔ IsTensorHom (fun i j k => algebraMap R S (T i j k)) g.val := by
  rw [isTensorHom_iff]
  constructor
  · intro h i j k
    have e := h (finProdFinEquiv (finProdFinEquiv (i, j), k))
    simp only [autEquations, Equiv.symm_apply_apply, aeval_autEquation] at e
    exact sub_eq_zero.mp e
  · intro h e
    simp only [autEquations, aeval_autEquation]
    exact sub_eq_zero.mpr (h _ _ _)

/-- The automorphism group of the algebra with structure constants `T`: the invertible matrices
`g` with `g (e_i e_j) = (g e_i)(g e_j)` for all basis vectors `e_i` and `e_j`. -/
noncomputable def tensorAut (T : Tensor d d d R) : MatrixAlgGroup.{u, v} R d where
  equationCount := d * d * d
  equations := autEquations T
  one_mem := (satisfies_autEquations_iff T 1).mpr (isTensorHom_one _)
  mul_mem hg hh := (satisfies_autEquations_iff T _).mpr
    (((satisfies_autEquations_iff T _).mp hg).mul ((satisfies_autEquations_iff T _).mp hh))
  inv_mem {_ _ _ g} hg := (satisfies_autEquations_iff T _).mpr
    (IsTensorHom.inv g ((satisfies_autEquations_iff T _).mp hg))

/-- The points of the automorphism group are the invertible matrices preserving the product
with the structure constants mapped to `S`. -/
theorem mem_tensorAut_points {T : Tensor d d d R} {S : Type v} [CommRing S] [Algebra R S]
    {g : GL (Fin d) S} :
    g ∈ (tensorAut.{u, v} T).points S ↔
      IsTensorHom (fun i j k => algebraMap R S (T i j k)) g.val :=
  satisfies_autEquations_iff T g


/-- The Lie algebra of the automorphism group of the algebra with structure constants `T` over `S`
consists of the derivations of the product with the structure constants mapped to `S`. -/
theorem mem_lieAlgebra_tensorAut {T : Tensor d d d R} {S : Type v} [CommRing S] [Algebra R S]
    {X : Matrix (Fin d) (Fin d) S} :
    X ∈ (tensorAut.{u, v} T).lieAlgebra S ↔
      IsTensorDerivation (fun i j k => algebraMap R S (T i j k)) X := by
  rw [mem_lieAlgebra, mem_tensorAut_points, isTensorHom_iff, isTensorDerivation_iff]
  refine forall_congr' fun i => forall_congr' fun j => forall_congr' fun k => ?_
  have hT : ∀ a b c, algebraMap R (DualNumber S) (T a b c) = inl (algebraMap R S (T a b c)) :=
    fun a b c => rfl
  simp only [tangentUnit_val, tangentMatrix_apply, hT, TrivSqZeroExt.ext_iff, fst_sum, snd_sum,
    fst_mul, snd_mul, fst_add, snd_add, fst_inl, snd_inl, fst_inr, snd_inr, smul_eq_mul,
    MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, mul_zero, zero_mul, add_zero, zero_add,
    Matrix.one_apply, mul_ite, mul_one, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]
  simp only [ite_self, add_zero, true_and, Finset.sum_add_distrib, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [add_comm]

end MatrixAlgGroup

open MatrixAlgGroup

section G2

variable (R : Type u) [CommRing R]

/-- The compact form of `G₂`: the automorphism group of the octonions `A_3` over `R`, in the
basis `e_0, …, e_7` with `e_i e_j = s_3(i, j) e_{i ⊕ j}`. -/
noncomputable def G2 : MatrixAlgGroup.{u, v} R 8 :=
  tensorAut (Tensor.cayleyDickson R 3)

/-- The split form of `G₂`: the automorphism group of the split octonions over `R`, in the basis
`e_1, u_1, u_2, u_3, v_1, v_2, v_3, e_2` of Zorn's vector matrices. -/
noncomputable def splitG2 : MatrixAlgGroup.{u, v} R 8 :=
  tensorAut (SplitOctonions.tensor R)

variable {R}

/-- The octonion structure constants over `S` are the images of those over `R`. -/
theorem algebraMap_cayleyDickson {S : Type*} [CommRing S] (f : R →+* S) (n : ℕ)
    (i j k : Fin (2 ^ n)) : f (Tensor.cayleyDickson R n i j k) = Tensor.cayleyDickson S n i j k := by
  simp only [Tensor.cayleyDickson, apply_ite f, map_intCast, map_zero]

/-- Zorn's product commutes with ring homomorphisms applied to the coordinates. -/
theorem map_zornProduct {S : Type*} [CommRing S] (f : R →+* S) (p q : Fin 8 → R) (k : Fin 8) :
    f (SplitOctonions.zornProduct R p q k) = SplitOctonions.zornProduct S (f ∘ p) (f ∘ q) k := by
  fin_cases k <;>
    simp [SplitOctonions.zornProduct, crossProduct, dotProduct, Fin.sum_univ_three]

/-- The split octonion structure constants over `S` are the images of those over `R`. -/
theorem algebraMap_splitOctonions {S : Type*} [CommRing S] (f : R →+* S) (i j k : Fin 8) :
    f (SplitOctonions.tensor R i j k) = SplitOctonions.tensor S i j k := by
  have hs : ∀ i : Fin 8, (f ∘ Pi.single i (1 : R)) = Pi.single i 1 := fun i =>
    funext fun a => by by_cases h : a = i <;> simp [h]
  simp only [SplitOctonions.tensor, Hypercomplex.tensorOfBilin, map_zornProduct, hs]

/-- The points of `G₂` over `S` are the invertible matrices that are automorphisms of the
octonions over `S`. -/
theorem mem_G2_points {S : Type v} [CommRing S] [Algebra R S] {g : GL (Fin 8) S} :
    g ∈ (G2.{u, v} R).points S ↔
      ∀ x y : Octonions S, g.val *ᵥ (x * y) =
        (StructAlg.equivFun.symm (g.val *ᵥ x) : Octonions S) *
          (StructAlg.equivFun.symm (g.val *ᵥ y) : Octonions S) := by
  rw [G2, mem_tensorAut_points]
  simp only [algebraMap_cayleyDickson]
  constructor <;> intro h x y <;> exact h x y

/-- The points of the split form of `G₂` over `S` are the invertible matrices that are
automorphisms of the split octonions over `S`. -/
theorem mem_splitG2_points {S : Type v} [CommRing S] [Algebra R S] {g : GL (Fin 8) S} :
    g ∈ (splitG2.{u, v} R).points S ↔
      ∀ x y : SplitOctonions S, g.val *ᵥ (x * y) =
        (StructAlg.equivFun.symm (g.val *ᵥ x) : SplitOctonions S) *
          (StructAlg.equivFun.symm (g.val *ᵥ y) : SplitOctonions S) := by
  rw [splitG2, mem_tensorAut_points]
  simp only [algebraMap_splitOctonions]
  constructor <;> intro h x y <;> exact h x y

/-- The Lie algebra of the compact form of `G₂` is the derivation algebra of the octonions. -/
noncomputable def lieAlgebraEquiv_G2 (S : Type v) [CommRing S] [Algebra R S] :
    (G2.{u, v} R).lieAlgebra S ≃ₗ⁅S⁆ tensorDerivations (Tensor.cayleyDickson S 3) :=
  LieEquiv.ofEq _ _ (Set.ext fun X => by
    change X ∈ (G2.{u, v} R).lieAlgebra S ↔ X ∈ tensorDerivations (Tensor.cayleyDickson S 3)
    rw [G2, mem_lieAlgebra_tensorAut, mem_tensorDerivations]
    simp only [algebraMap_cayleyDickson])

/-- The Lie algebra of the split form of `G₂` is the derivation algebra of the split octonions. -/
noncomputable def lieAlgebraEquiv_splitG2 (S : Type v) [CommRing S] [Algebra R S] :
    (splitG2.{u, v} R).lieAlgebra S ≃ₗ⁅S⁆ tensorDerivations (SplitOctonions.tensor S) :=
  LieEquiv.ofEq _ _ (Set.ext fun X => by
    change X ∈ (splitG2.{u, v} R).lieAlgebra S ↔ X ∈ tensorDerivations (SplitOctonions.tensor S)
    rw [splitG2, mem_lieAlgebra_tensorAut, mem_tensorDerivations]
    simp only [algebraMap_splitOctonions])

end G2

section Dimension

variable {S : Type*} [CommRing S] {d : ℕ}

/-- The coefficient matrix of the derivation equations: the row `(i, j, k)` holds the
coefficients of `(D (e_i e_j) - (D e_i) e_j - e_i (D e_j))_k` in the entries `D_{rc}`. -/
def derivationEquationMatrix (T : Tensor d d d S) :
    Matrix (Fin d × Fin d × Fin d) (Fin d × Fin d) S := fun p q =>
  (if q.1 = p.2.2 then T p.1 p.2.1 q.2 else 0) - (if q.2 = p.1 then T q.1 p.2.1 p.2.2 else 0) -
    (if q.2 = p.2.1 then T p.1 q.1 p.2.2 else 0)

theorem derivationEquationMatrix_mulVec (T : Tensor d d d S) (D : Matrix (Fin d) (Fin d) S)
    (i j k : Fin d) :
    (derivationEquationMatrix T *ᵥ fun q => D q.1 q.2) (i, j, k) =
      ∑ l, T i j l * D k l - (∑ a, T a j k * D a i + ∑ b, T i b k * D b j) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, derivationEquationMatrix, sub_mul,
    Finset.sum_sub_distrib]
  have h1 : ∑ r, ∑ c, (if r = k then T i j c else 0) * D r c = ∑ l, T i j l * D k l := by
    rw [Finset.sum_eq_single k (fun r _ hr => Finset.sum_eq_zero fun c _ => by
      simp only [hr, ↓reduceIte, zero_mul]) (by simp)]
    simp only [↓reduceIte]
  have h2 : ∑ r, ∑ c, (if c = i then T r j k else 0) * D r c = ∑ a, T a j k * D a i := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single i (fun c _ hc => by simp only [hc, ↓reduceIte, zero_mul]) (by simp)]
    simp only [↓reduceIte]
  have h3 : ∑ r, ∑ c, (if c = j then T i r k else 0) * D r c = ∑ b, T i b k * D b j := by
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single j (fun c _ hc => by simp only [hc, ↓reduceIte, zero_mul]) (by simp)]
    simp only [↓reduceIte]
  rw [h1, h2, h3]
  ring

/-- A matrix is a derivation exactly when its entries solve the derivation equations. -/
theorem isTensorDerivation_iff_mulVec (T : Tensor d d d S) (D : Matrix (Fin d) (Fin d) S) :
    IsTensorDerivation T D ↔ (derivationEquationMatrix T *ᵥ fun q => D q.1 q.2) = 0 := by
  rw [isTensorDerivation_iff]
  constructor
  · intro h
    funext ⟨i, j, k⟩
    rw [derivationEquationMatrix_mulVec, h i j k, sub_self, Pi.zero_apply]
  · intro h i j k
    have e := congrFun h (i, j, k)
    rw [derivationEquationMatrix_mulVec, Pi.zero_apply] at e
    exact sub_eq_zero.mp e

/-- The derivations form a subspace of dimension `f` when `q + f = d²`, `q` is at most the rank
of the derivation equations, and `f` derivations take the values of the identity matrix at `f`
entries. -/
theorem finrank_tensorDerivations {F : Type*} [Field F] (T : Tensor d d d F) {q f : ℕ}
    (hqf : q + f = d * d) (hrank : q ≤ (derivationEquationMatrix T).rank)
    (D : Fin f → Matrix (Fin d) (Fin d) F) (hD : ∀ m, IsTensorDerivation T (D m))
    (free : Fin f → Fin d × Fin d)
    (hfree : ∀ m m', D m (free m').1 (free m').2 = if m = m' then 1 else 0) :
    Module.finrank F (tensorDerivations T) = f := by
  let K := LinearMap.ker (derivationEquationMatrix T).mulVecLin
  let φ : tensorDerivations T ≃ₗ[F] K :=
    { toFun := fun D' => ⟨fun q => (D' : Matrix (Fin d) (Fin d) F) q.1 q.2,
        (isTensorDerivation_iff_mulVec T _).mp D'.2⟩
      invFun := fun v => ⟨fun r c => (v : Fin d × Fin d → F) (r, c),
        (isTensorDerivation_iff_mulVec T _).mpr v.2⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [φ.finrank_eq]
  have hnull := LinearMap.finrank_range_add_finrank_ker (derivationEquationMatrix T).mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin] at hnull
  unfold Matrix.rank at hrank
  have hle : Module.finrank F K ≤ f := by
    change Module.finrank F (LinearMap.ker (derivationEquationMatrix T).mulVecLin) ≤ f
    omega
  refine le_antisymm hle ?_
  let π : K →ₗ[F] (Fin f → F) :=
    { toFun := fun v m => (v : Fin d × Fin d → F) (free m)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hvec : ∀ m, (fun q : Fin d × Fin d => D m q.1 q.2) ∈ K := fun m =>
    (isTensorDerivation_iff_mulVec T (D m)).mp (hD m)
  have hsurj : Function.Surjective π := by
    intro w
    refine ⟨⟨∑ m, w m • fun q : Fin d × Fin d => D m q.1 q.2,
      K.sum_mem fun m _ => K.smul_mem _ (hvec m)⟩, ?_⟩
    funext m'
    change (∑ m, w m • fun q : Fin d × Fin d => D m q.1 q.2) (free m') = w m'
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hfree, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h := LinearMap.finrank_range_le π
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun] at h
  exact h

/-- The derivation condition through product and division tables: when `T_{ijk}` is `s_{ij}`
for `k = p_{ij}` and `0` otherwise, `T_{ajk}` is `λ_{jk}` for `a = l_{jk}` and `0` otherwise, and
`T_{ibk}` is `ρ_{ik}` for `b = r_{ik}` and `0` otherwise, a matrix `D` is a derivation exactly
when `s_{ij} D_{k p_{ij}} = λ_{jk} D_{l_{jk} i} + ρ_{ik} D_{r_{ik} j}` for all `i`, `j`, `k`. -/
theorem isTensorDerivation_iff_tables (T : Tensor d d d S)
    (pIdx lIdx rIdx : Matrix (Fin d) (Fin d) (Fin d)) (pSgn lSgn rSgn : Matrix (Fin d) (Fin d) S)
    (hp : ∀ i j k, T i j k = if pIdx i j = k then pSgn i j else 0)
    (hl : ∀ a j k, T a j k = if a = lIdx j k then lSgn j k else 0)
    (hr : ∀ i b k, T i b k = if b = rIdx i k then rSgn i k else 0)
    (D : Matrix (Fin d) (Fin d) S) :
    IsTensorDerivation T D ↔ ∀ i j k,
      pSgn i j * D k (pIdx i j) = lSgn j k * D (lIdx j k) i + rSgn i k * D (rIdx i k) j := by
  have h1 : ∀ i j k, ∑ l, T i j l * D k l = pSgn i j * D k (pIdx i j) := fun i j k => by
    simp only [hp, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h2 : ∀ i j k, ∑ a, T a j k * D a i = lSgn j k * D (lIdx j k) i := fun i j k => by
    simp only [hl, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h3 : ∀ i j k, ∑ b, T i b k * D b j = rSgn i k * D (rIdx i k) j := fun i j k => by
    simp only [hr, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [isTensorDerivation_iff]
  simp only [h1, h2, h3]

/-- The integer matrix with the given nonzero entries `(r, c, value)`. -/
private def sparseMatrix (l : List (Fin 8 × Fin 8 × ℤ)) : Matrix (Fin 8) (Fin 8) ℤ := fun r c =>
  l.foldr (fun e acc => if e.1 = r ∧ e.2.1 = c then e.2.2 + acc else acc) 0

/-- The derivations of an integer table have dimension `14` over a field, given product and
division tables, `50` sparse pivots of the derivation equations that are nonzero in the field, and
`14` integer derivations dual to `14` entries. -/
private theorem finrank_of_certificate {F : Type*} [Field F] (T : Tensor 8 8 8 ℤ)
    (pIdx lIdx rIdx : Matrix (Fin 8) (Fin 8) (Fin 8)) (pSgn lSgn rSgn : Matrix (Fin 8) (Fin 8) ℤ)
    (hp : ∀ i j k, T i j k = if pIdx i j = k then pSgn i j else 0)
    (hl : ∀ a j k, T a j k = if a = lIdx j k then lSgn j k else 0)
    (hr : ∀ i b k, T i b k = if b = rIdx i k then rSgn i k else 0)
    (rows : Fin 50 → Fin 8 × Fin 8 × Fin 8) (cols : Fin 50 → Fin 8 × Fin 8)
    (hunit : ∀ i, ((derivationEquationMatrix T (rows i) (cols i) : ℤ) : F) ≠ 0)
    (hz : ∀ i j, i < j → derivationEquationMatrix T (rows i) (cols j) = 0)
    (data : Fin 14 → List (Fin 8 × Fin 8 × ℤ)) (hder : ∀ m i j k,
      pSgn i j * sparseMatrix (data m) k (pIdx i j) = lSgn j k * sparseMatrix (data m) (lIdx j k) i +
        rSgn i k * sparseMatrix (data m) (rIdx i k) j)
    (free : Fin 14 → Fin 8 × Fin 8)
    (hfree : ∀ m m', sparseMatrix (data m) (free m').1 (free m').2 = if m = m' then 1 else 0) :
    Module.finrank F (tensorDerivations (fun i j k => (T i j k : F))) = 14 := by
  have hA : derivationEquationMatrix (fun i j k => (T i j k : F)) =
      (derivationEquationMatrix T).map (Int.castRingHom F) := by
    ext p q
    simp only [derivationEquationMatrix, Matrix.map_apply, map_sub, apply_ite (Int.castRingHom F),
      map_zero, eq_intCast]
  refine finrank_tensorDerivations _ (q := 50) (by norm_num) ?_
    (fun m => (sparseMatrix (data m)).map (Int.castRingHom F)) (fun m => ?_) free (fun m m' => ?_)
  · rw [hA]
    exact le_rank_of_int_sparse_pivots_ne_zero _ rows cols F hunit fun i => Or.inl (hz i)
  · exact IsTensorDerivation.map (Int.castRingHom F)
      ((isTensorDerivation_iff_tables T pIdx lIdx rIdx pSgn lSgn rSgn hp hl hr _).mpr (hder m))
  · simp only [Matrix.map_apply, hfree, apply_ite (Int.castRingHom F), map_one, map_zero]

/-- The index `k` with `e_i e_j = s e_k`, for the octonions (`0` when there is none). -/
private def octonionProductIndex : Matrix (Fin 8) (Fin 8) (Fin 8) :=
  !![0, 1, 2, 3, 4, 5, 6, 7; 1, 0, 3, 2, 5, 4, 7, 6; 2, 3, 0, 1, 6, 7, 4, 5; 3, 2, 1, 0, 7, 6, 5,
    4; 4, 5, 6, 7, 0, 1, 2, 3; 5, 4, 7, 6, 1, 0, 3, 2; 6, 7, 4, 5, 2, 3, 0, 1; 7, 6, 5, 4, 3, 2,
    1, 0]

/-- The sign `s` with `e_i e_j = s e_k`, for the octonions (`0` when there is none). -/
private def octonionProductSign : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 1, 1, 1, 1, 1, 1; 1, -1, 1, -1, 1, -1, -1, 1; 1, -1, -1, 1, 1, 1, -1, -1; 1, 1, -1, -1,
    1, -1, 1, -1; 1, -1, -1, -1, -1, 1, 1, 1; 1, 1, -1, 1, -1, -1, -1, 1; 1, 1, 1, -1, -1, 1, -1,
    -1; 1, -1, 1, 1, -1, -1, 1, -1]

/-- The index `a` with `e_a e_j` a multiple of `e_k`, at `(j, k)`,
    for the octonions (`0` when there is none). -/
private def octonionLeftIndex : Matrix (Fin 8) (Fin 8) (Fin 8) :=
  !![0, 1, 2, 3, 4, 5, 6, 7; 1, 0, 3, 2, 5, 4, 7, 6; 2, 3, 0, 1, 6, 7, 4, 5; 3, 2, 1, 0, 7, 6, 5,
    4; 4, 5, 6, 7, 0, 1, 2, 3; 5, 4, 7, 6, 1, 0, 3, 2; 6, 7, 4, 5, 2, 3, 0, 1; 7, 6, 5, 4, 3, 2,
    1, 0]

/-- The coefficient of `e_k` in `e_a e_j`, at `(j, k)`,
    for the octonions (`0` when there is none). -/
private def octonionLeftSign : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 1, 1, 1, 1, 1, 1; -1, 1, 1, -1, 1, -1, -1, 1; -1, -1, 1, 1, 1, 1, -1, -1; -1, 1, -1, 1,
    1, -1, 1, -1; -1, -1, -1, -1, 1, 1, 1, 1; -1, 1, -1, 1, -1, 1, -1, 1; -1, 1, 1, -1, -1, 1, 1,
    -1; -1, -1, 1, 1, -1, -1, 1, 1]

/-- The index `b` with `e_i e_b` a multiple of `e_k`, at `(i, k)`,
    for the octonions (`0` when there is none). -/
private def octonionRightIndex : Matrix (Fin 8) (Fin 8) (Fin 8) :=
  !![0, 1, 2, 3, 4, 5, 6, 7; 1, 0, 3, 2, 5, 4, 7, 6; 2, 3, 0, 1, 6, 7, 4, 5; 3, 2, 1, 0, 7, 6, 5,
    4; 4, 5, 6, 7, 0, 1, 2, 3; 5, 4, 7, 6, 1, 0, 3, 2; 6, 7, 4, 5, 2, 3, 0, 1; 7, 6, 5, 4, 3, 2,
    1, 0]

/-- The coefficient of `e_k` in `e_i e_b`, at `(i, k)`,
    for the octonions (`0` when there is none). -/
private def octonionRightSign : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 1, 1, 1, 1, 1, 1; -1, 1, -1, 1, -1, 1, 1, -1; -1, 1, 1, -1, -1, -1, 1, 1; -1, -1, 1, 1,
    -1, 1, -1, 1; -1, 1, 1, 1, 1, -1, -1, -1; -1, -1, 1, -1, 1, 1, 1, -1; -1, -1, -1, 1, 1, -1, 1,
    1; -1, 1, -1, -1, 1, 1, -1, 1]

/-- Rows `(i, j, k)` of the octonion pivots. -/
private def octonionPivotRows : Fin 50 → Fin 8 × Fin 8 × Fin 8 :=
  ![(0, 0, 0), (0, 0, 1), (0, 0, 2), (0, 0, 3), (0, 0, 4), (0, 0, 5), (0, 0, 6), (0, 0, 7), (1, 1,
    0), (1, 1, 1), (1, 2, 4), (1, 2, 5), (1, 2, 6), (1, 2, 7), (1, 4, 4), (1, 4, 6), (1, 4, 7),
    (1, 6, 6), (2, 2, 0), (2, 2, 2), (2, 3, 1), (2, 3, 3), (2, 4, 4), (2, 4, 7), (2, 5, 5), (3, 1,
    3), (3, 3, 3), (3, 4, 4), (3, 5, 5), (4, 2, 5), (4, 4, 0), (4, 4, 4), (4, 5, 1), (4, 5, 5),
    (4, 6, 2), (4, 6, 6), (4, 7, 3), (4, 7, 7), (5, 5, 5), (5, 6, 6), (5, 7, 7), (6, 2, 1), (6, 6,
    6), (6, 7, 7), (7, 2, 3), (7, 3, 2), (7, 7, 7), (1, 6, 0), (2, 4, 1), (2, 5, 0)]

/-- Columns `(r, c)` of the octonion pivots. -/
private def octonionPivotCols : Fin 50 → Fin 8 × Fin 8 :=
  ![(0, 0), (1, 0), (2, 0), (3, 0), (4, 0), (5, 0), (6, 0), (7, 0), (1, 1), (0, 1), (4, 3), (4,
    2), (4, 1), (5, 1), (4, 5), (2, 1), (3, 1), (6, 7), (2, 2), (0, 2), (3, 3), (1, 3), (4, 6),
    (3, 2), (5, 7), (2, 3), (0, 3), (4, 7), (5, 6), (1, 2), (4, 4), (0, 4), (5, 5), (1, 5), (6,
    6), (2, 6), (7, 7), (3, 7), (0, 5), (3, 6), (2, 7), (1, 4), (0, 6), (1, 7), (3, 5), (2, 4),
    (0, 7), (1, 6), (3, 4), (2, 5)]

/-- The free entries `(r, c)` of the octonion derivations. -/
private def octonionFreeEntries : Fin 14 → Fin 8 × Fin 8 :=
  ![(5, 2), (5, 3), (5, 4), (6, 1), (6, 2), (6, 3), (6, 4), (6, 5), (7, 1), (7, 2), (7, 3), (7,
    4), (7, 5), (7, 6)]

/-- The nonzero entries `(r, c, value)` of a basis of the integer octonion derivations, dual
to the free entries. -/
private def octonionDerivationData : Fin 14 → List (Fin 8 × Fin 8 × ℤ) :=
  ![[(2, 5, -1), (3, 4, 1), (4, 3, -1), (5, 2, 1)],
    [(2, 4, -1), (3, 5, -1), (4, 2, 1), (5, 3, 1)],
    [(2, 3, 1), (3, 2, -1), (4, 5, -1), (5, 4, 1)],
    [(1, 6, -1), (3, 4, -1), (4, 3, 1), (6, 1, 1)],
    [(1, 5, 1), (2, 6, -1), (5, 1, -1), (6, 2, 1)],
    [(1, 4, 1), (3, 6, -1), (4, 1, -1), (6, 3, 1)],
    [(1, 3, -1), (3, 1, 1), (4, 6, -1), (6, 4, 1)],
    [(1, 2, -1), (2, 1, 1), (5, 6, -1), (6, 5, 1)],
    [(1, 7, -1), (2, 4, 1), (4, 2, -1), (7, 1, 1)],
    [(1, 4, -1), (2, 7, -1), (4, 1, 1), (7, 2, 1)],
    [(1, 5, 1), (3, 7, -1), (5, 1, -1), (7, 3, 1)],
    [(1, 2, 1), (2, 1, -1), (4, 7, -1), (7, 4, 1)],
    [(1, 3, -1), (3, 1, 1), (5, 7, -1), (7, 5, 1)],
    [(2, 3, -1), (3, 2, 1), (6, 7, -1), (7, 6, 1)]]

/-- The index `k` with `e_i e_j = s e_k`, for the splitOctonions (`0` when there is none). -/
private def splitOctonionProductIndex : Matrix (Fin 8) (Fin 8) (Fin 8) :=
  !![0, 1, 2, 3, 0, 0, 0, 0; 0, 0, 6, 5, 0, 0, 0, 1; 0, 6, 0, 4, 0, 0, 0, 2; 0, 5, 4, 0, 0, 0, 0,
    3; 4, 7, 0, 0, 0, 3, 2, 0; 5, 0, 7, 0, 3, 0, 1, 0; 6, 0, 0, 7, 2, 1, 0, 0; 0, 0, 0, 0, 4, 5,
    6, 7]

/-- The sign `s` with `e_i e_j = s e_k`, for the splitOctonions (`0` when there is none). -/
private def splitOctonionProductSign : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 1, 1, 0, 0, 0, 0; 0, 0, 1, -1, 1, 0, 0, 1; 0, -1, 0, 1, 0, 1, 0, 1; 0, 1, -1, 0, 0, 0,
    1, 1; 1, 1, 0, 0, 0, -1, 1, 0; 1, 0, 1, 0, 1, 0, -1, 0; 1, 0, 0, 1, -1, 1, 0, 0; 0, 0, 0, 0,
    1, 1, 1, 1]

/-- The index `a` with `e_a e_j` a multiple of `e_k`, at `(j, k)`,
    for the splitOctonions (`0` when there is none). -/
private def splitOctonionLeftIndex : Matrix (Fin 8) (Fin 8) (Fin 8) :=
  !![0, 0, 0, 0, 4, 5, 6, 0; 0, 0, 0, 0, 0, 3, 2, 4; 0, 0, 0, 0, 3, 0, 1, 5; 0, 0, 0, 0, 2, 1, 0,
    6; 1, 0, 6, 5, 7, 0, 0, 0; 2, 6, 0, 4, 0, 7, 0, 0; 3, 5, 4, 0, 0, 0, 7, 0; 0, 1, 2, 3, 0, 0,
    0, 7]

/-- The coefficient of `e_k` in `e_a e_j`, at `(j, k)`,
    for the splitOctonions (`0` when there is none). -/
private def splitOctonionLeftSign : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 0, 0, 0, 1, 1, 1, 0; 0, 1, 0, 0, 0, 1, -1, 1; 0, 0, 1, 0, -1, 0, 1, 1; 0, 0, 0, 1, 1, -1,
    0, 1; 1, 0, -1, 1, 1, 0, 0, 0; 1, 1, 0, -1, 0, 1, 0, 0; 1, -1, 1, 0, 0, 0, 1, 0; 0, 1, 1, 1,
    0, 0, 0, 1]

/-- The index `b` with `e_i e_b` a multiple of `e_k`, at `(i, k)`,
    for the splitOctonions (`0` when there is none). -/
private def splitOctonionRightIndex : Matrix (Fin 8) (Fin 8) (Fin 8) :=
  !![0, 1, 2, 3, 0, 0, 0, 0; 4, 7, 0, 0, 0, 3, 2, 0; 5, 0, 7, 0, 3, 0, 1, 0; 6, 0, 0, 7, 2, 1, 0,
    0; 0, 0, 6, 5, 0, 0, 0, 1; 0, 6, 0, 4, 0, 0, 0, 2; 0, 5, 4, 0, 0, 0, 0, 3; 0, 0, 0, 0, 4, 5,
    6, 7]

/-- The coefficient of `e_k` in `e_i e_b`, at `(i, k)`,
    for the splitOctonions (`0` when there is none). -/
private def splitOctonionRightSign : Matrix (Fin 8) (Fin 8) ℤ :=
  !![1, 1, 1, 1, 0, 0, 0, 0; 1, 1, 0, 0, 0, -1, 1, 0; 1, 0, 1, 0, 1, 0, -1, 0; 1, 0, 0, 1, -1, 1,
    0, 0; 0, 0, 1, -1, 1, 0, 0, 1; 0, -1, 0, 1, 0, 1, 0, 1; 0, 1, -1, 0, 0, 0, 1, 1; 0, 0, 0, 0,
    1, 1, 1, 1]

/-- Rows `(i, j, k)` of the splitOctonion pivots. -/
private def splitOctonionPivotRows : Fin 50 → Fin 8 × Fin 8 × Fin 8 :=
  ![(0, 0, 0), (0, 0, 7), (0, 1, 4), (0, 1, 7), (0, 2, 5), (0, 2, 7), (0, 3, 6), (0, 3, 7), (0, 4,
    1), (0, 4, 2), (0, 4, 3), (0, 5, 1), (0, 5, 2), (0, 5, 3), (0, 6, 1), (0, 6, 2), (0, 6, 3),
    (0, 7, 0), (1, 0, 0), (1, 2, 4), (1, 2, 5), (1, 2, 7), (1, 3, 4), (1, 3, 6), (1, 3, 7), (1, 4,
    1), (1, 4, 2), (1, 4, 3), (1, 7, 0), (1, 7, 1), (1, 7, 5), (1, 7, 6), (2, 0, 0), (2, 0, 4),
    (2, 0, 6), (2, 1, 0), (2, 3, 5), (2, 3, 6), (2, 5, 0), (2, 7, 0), (2, 7, 6), (3, 0, 0), (3, 0,
    4), (3, 0, 5), (3, 1, 0), (3, 2, 0), (3, 6, 0), (3, 7, 0), (4, 5, 3), (5, 6, 1)]

/-- Columns `(r, c)` of the splitOctonion pivots. -/
private def splitOctonionPivotCols : Fin 50 → Fin 8 × Fin 8 :=
  ![(0, 0), (7, 0), (4, 1), (4, 0), (5, 2), (5, 0), (6, 3), (6, 0), (1, 4), (2, 4), (3, 4), (1,
    5), (2, 5), (3, 5), (1, 6), (2, 6), (3, 6), (0, 7), (0, 1), (3, 1), (3, 2), (5, 1), (2, 1),
    (2, 3), (6, 1), (1, 0), (2, 0), (3, 0), (4, 7), (7, 7), (3, 7), (2, 7), (0, 2), (4, 2), (6,
    2), (0, 6), (1, 2), (1, 3), (2, 2), (5, 7), (1, 7), (0, 3), (4, 3), (5, 3), (0, 5), (0, 4),
    (3, 3), (6, 7), (4, 4), (1, 1)]

/-- The free entries `(r, c)` of the splitOctonion derivations. -/
private def splitOctonionFreeEntries : Fin 14 → Fin 8 × Fin 8 :=
  ![(4, 5), (4, 6), (5, 4), (5, 5), (5, 6), (6, 4), (6, 5), (6, 6), (7, 1), (7, 2), (7, 3), (7,
    4), (7, 5), (7, 6)]

/-- The nonzero entries `(r, c, value)` of a basis of the integer splitOctonion derivations, dual
to the free entries. -/
private def splitOctonionDerivationData : Fin 14 → List (Fin 8 × Fin 8 × ℤ) :=
  ![[(2, 1, -1), (4, 5, 1)],
    [(3, 1, -1), (4, 6, 1)],
    [(1, 2, -1), (5, 4, 1)],
    [(1, 1, 1), (2, 2, -1), (4, 4, -1), (5, 5, 1)],
    [(3, 2, -1), (5, 6, 1)],
    [(1, 3, -1), (6, 4, 1)],
    [(2, 3, -1), (6, 5, 1)],
    [(1, 1, 1), (3, 3, -1), (4, 4, -1), (6, 6, 1)],
    [(0, 1, -1), (2, 6, -1), (3, 5, 1), (4, 0, 1), (4, 7, -1), (7, 1, 1)],
    [(0, 2, -1), (1, 6, 1), (3, 4, -1), (5, 0, 1), (5, 7, -1), (7, 2, 1)],
    [(0, 3, -1), (1, 5, -1), (2, 4, 1), (6, 0, 1), (6, 7, -1), (7, 3, 1)],
    [(0, 4, -1), (1, 0, 1), (1, 7, -1), (5, 3, -1), (6, 2, 1), (7, 4, 1)],
    [(0, 5, -1), (2, 0, 1), (2, 7, -1), (4, 3, 1), (6, 1, -1), (7, 5, 1)],
    [(0, 6, -1), (3, 0, 1), (3, 7, -1), (4, 2, -1), (5, 1, 1), (7, 6, 1)]]

private theorem octonion_tables :
    (∀ i j k, Tensor.cayleyDickson ℤ 3 i j k =
      if octonionProductIndex i j = k then octonionProductSign i j else 0) ∧
    (∀ a j k, Tensor.cayleyDickson ℤ 3 a j k =
      if a = octonionLeftIndex j k then octonionLeftSign j k else 0) ∧
    (∀ i b k, Tensor.cayleyDickson ℤ 3 i b k =
      if b = octonionRightIndex i k then octonionRightSign i k else 0) := by
  decide +kernel

private theorem octonion_pivot_values : ∀ i, derivationEquationMatrix
    (Tensor.cayleyDickson ℤ 3) (octonionPivotRows i) (octonionPivotCols i) ∈
      ({1, -1, 2, -2} : Finset ℤ) := by
  decide +kernel

private theorem octonion_pivot_zeros : ∀ i j, i < j → derivationEquationMatrix
    (Tensor.cayleyDickson ℤ 3) (octonionPivotRows i) (octonionPivotCols j) = 0 := by
  decide +kernel

private theorem octonion_derivations : ∀ m i j k,
    octonionProductSign i j * sparseMatrix (octonionDerivationData m) k (octonionProductIndex i j) =
      octonionLeftSign j k * sparseMatrix (octonionDerivationData m) (octonionLeftIndex j k) i +
        octonionRightSign i k * sparseMatrix (octonionDerivationData m) (octonionRightIndex i k) j := by
  decide +kernel

private theorem octonion_free : ∀ m m', sparseMatrix (octonionDerivationData m)
    (octonionFreeEntries m').1 (octonionFreeEntries m').2 = if m = m' then 1 else 0 := by
  decide +kernel

private theorem splitOctonion_tables :
    (∀ i j k, SplitOctonions.tensor ℤ i j k =
      if splitOctonionProductIndex i j = k then splitOctonionProductSign i j else 0) ∧
    (∀ a j k, SplitOctonions.tensor ℤ a j k =
      if a = splitOctonionLeftIndex j k then splitOctonionLeftSign j k else 0) ∧
    (∀ i b k, SplitOctonions.tensor ℤ i b k =
      if b = splitOctonionRightIndex i k then splitOctonionRightSign i k else 0) := by
  decide +kernel

private theorem splitOctonion_pivot_values : ∀ i, derivationEquationMatrix
    (SplitOctonions.tensor ℤ) (splitOctonionPivotRows i) (splitOctonionPivotCols i) ∈
      ({1, -1} : Finset ℤ) := by
  decide +kernel

private theorem splitOctonion_pivot_zeros : ∀ i j, i < j → derivationEquationMatrix
    (SplitOctonions.tensor ℤ) (splitOctonionPivotRows i) (splitOctonionPivotCols j) = 0 := by
  decide +kernel

private theorem splitOctonion_derivations : ∀ m i j k,
    splitOctonionProductSign i j *
        sparseMatrix (splitOctonionDerivationData m) k (splitOctonionProductIndex i j) =
      splitOctonionLeftSign j k *
          sparseMatrix (splitOctonionDerivationData m) (splitOctonionLeftIndex j k) i +
        splitOctonionRightSign i k *
          sparseMatrix (splitOctonionDerivationData m) (splitOctonionRightIndex i k) j := by
  decide +kernel

private theorem splitOctonion_free : ∀ m m', sparseMatrix (splitOctonionDerivationData m)
    (splitOctonionFreeEntries m').1 (splitOctonionFreeEntries m').2 = if m = m' then 1 else 0 := by
  decide +kernel

/-- Over a field of characteristic other than `2`, the derivations of the octonions form a Lie
algebra of dimension `14`. -/
theorem finrank_tensorDerivations_octonions (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    Module.finrank F (tensorDerivations (Tensor.cayleyDickson F 3)) = 14 := by
  have hT : Tensor.cayleyDickson F 3 = fun i j k => (Tensor.cayleyDickson ℤ 3 i j k : F) :=
    funext fun i => funext fun j => funext fun k =>
      (algebraMap_cayleyDickson (Int.castRingHom F) 3 i j k).symm
  rw [hT]
  refine finrank_of_certificate _ _ _ _ _ _ _ octonion_tables.1 octonion_tables.2.1
    octonion_tables.2.2 octonionPivotRows octonionPivotCols (fun i => ?_) octonion_pivot_zeros
    octonionDerivationData octonion_derivations octonionFreeEntries octonion_free
  have h := octonion_pivot_values i
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  have hn2 : (-2 : F) ≠ 0 := neg_ne_zero.mpr h2
  rcases h with h | h | h | h <;> rw [h] <;> push_cast <;> simp [h2, hn2]

/-- Over every field the derivations of the split octonions form a Lie algebra of
dimension `14`. -/
theorem finrank_tensorDerivations_splitOctonions (F : Type*) [Field F] :
    Module.finrank F (tensorDerivations (SplitOctonions.tensor F)) = 14 := by
  have hT : SplitOctonions.tensor F = fun i j k => (SplitOctonions.tensor ℤ i j k : F) :=
    funext fun i => funext fun j => funext fun k =>
      (algebraMap_splitOctonions (Int.castRingHom F) i j k).symm
  rw [hT]
  refine finrank_of_certificate _ _ _ _ _ _ _ splitOctonion_tables.1 splitOctonion_tables.2.1
    splitOctonion_tables.2.2 splitOctonionPivotRows splitOctonionPivotCols (fun i => ?_)
    splitOctonion_pivot_zeros splitOctonionDerivationData splitOctonion_derivations
    splitOctonionFreeEntries splitOctonion_free
  have h := splitOctonion_pivot_values i
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with h | h <;> rw [h] <;> simp

/-- Over a field of characteristic other than `2`, the Lie algebra of the compact form of `G₂`
has dimension `14`. -/
theorem finrank_lieAlgebra_G2 (F : Type u) [Field F] (h2 : (2 : F) ≠ 0) :
    Module.finrank F ((G2.{u, u} F).lieAlgebra F) = 14 := by
  have h : (G2.{u, u} F).lieAlgebra F = tensorDerivations (Tensor.cayleyDickson F 3) := by
    ext X
    rw [G2, mem_lieAlgebra_tensorAut, mem_tensorDerivations]
    rfl
  rw [h]
  exact finrank_tensorDerivations_octonions F h2

/-- Over every field, the Lie algebra of the split form of `G₂` has dimension `14`. -/
theorem finrank_lieAlgebra_splitG2 (F : Type u) [Field F] :
    Module.finrank F ((splitG2.{u, u} F).lieAlgebra F) = 14 := by
  have h : (splitG2.{u, u} F).lieAlgebra F = tensorDerivations (SplitOctonions.tensor F) := by
    ext X
    rw [splitG2, mem_lieAlgebra_tensorAut, mem_tensorDerivations]
    rfl
  rw [h]
  exact finrank_tensorDerivations_splitOctonions F

end Dimension

end OpenTanuki.AlgebraicGroups
