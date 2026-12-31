import Catalogue.RadicalSquareZeroAlgebrasMatrixFactors
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Catalogue.RankHelpers.BilinearQuantities
import OpenTanuki.Catalogue.StructureConstants
import OpenTanuki.Catalogue.KoszulCertificate
import OpenTanuki.Catalogue.Hessian
import OpenTanuki.Catalogue.IntTables
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import OpenTanuki.Algebra.AlderStrassen
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import OpenTanuki.Algebra.LocalRank
import Mathlib.Tactic.NoncommRing
import OpenTanuki.Standard.GroupAlgebra
import OpenTanuki.Standard.MonoidAlgebraBounds

namespace RadicalSquareZeroAlgebrasMatrixFactors.R022904
open OpenTanuki Catalogue HopfQuiverLocal

section Bridges

variable {F : Type*} [Field F] {m d : ℕ}

/-- The integer structure constants `Tz` read through the identification `Fin d = Fin m`. -/
def castTable (Tz : Tensor m m m ℤ) (h : d = m) : Fin d → Fin d → Fin d → ℤ :=
  fun i j k => Tz (Fin.cast h i) (Fin.cast h j) (Fin.cast h k)

theorem rank_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    bilinearRank (LinearMap.mul F (StructAlg F T)) =
      tensorRank (Tensor.structureConstants (R := F) (castTable Tz h)) := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.algebraRank_structAlg _

theorem border_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    bilinearBorderRank (LinearMap.mul F (StructAlg F T)) =
      borderRank (Tensor.structureConstants (R := F) (castTable Tz h)) := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.bilinearBorderRank_structAlg _

theorem quad_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    StraightLine.quadraticComplexity (bilinearPolynomials (LinearMap.mul F (StructAlg F T))) =
      StraightLine.quadraticComplexity
        (Tensor.structureConstants (R := F) (castTable Tz h)).bilinearPolynomial := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.quadraticComplexity_bilinearPolynomials_structAlg _

theorem mult_bridge (T : Tensor m m m F) (Tz : Tensor m m m ℤ)
    (hT : ∀ a b c, T a b c = (Tz a b c : F)) (h : d = m) :
    StraightLine.multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F (StructAlg F T))) =
      StraightLine.multiplicativeComplexity
        (Tensor.structureConstants (R := F) (castTable Tz h)).bilinearPolynomial := by
  subst h
  have e : T = Tensor.structureConstants (R := F) (castTable Tz rfl) := by
    funext a b c
    simp [Tensor.structureConstants, castTable, hT]
  rw [e]
  exact Phase1.multiplicativeComplexity_bilinearPolynomials_structAlg _

end Bridges
section BasisBridges

variable {F : Type*} [Field F] {A : Type*} [NonUnitalNonAssocRing A] [Module F A]
  [SMulCommClass F A A] [IsScalarTower F A A] [Module.Finite F A] {d : ℕ}

theorem rank_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    bilinearRank (LinearMap.mul F A) = tensorRank (Tensor.structureConstants (R := F) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact algebraRank_eq b

theorem border_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    bilinearBorderRank (LinearMap.mul F A) = borderRank (Tensor.structureConstants (R := F) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact bilinearBorderRank_mul_eq b

theorem quad_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    StraightLine.quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) =
      StraightLine.quadraticComplexity (Tensor.structureConstants (R := F) c).bilinearPolynomial := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact quadraticComplexity_bilinearPolynomials_mul b

theorem mult_bridge_basis (b : Module.Basis (Fin d) F A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : F)) :
    StraightLine.multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) =
      StraightLine.multiplicativeComplexity (Tensor.structureConstants (R := F) c).bilinearPolynomial := by
  have e : structureTensor b = Tensor.structureConstants (R := F) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact multiplicativeComplexity_bilinearPolynomials_mul b

end BasisBridges

section RingBridges

variable {R : Type*} [CommRing R] [StrongRankCondition R] {A : Type*} [NonUnitalNonAssocRing A]
  [Module R A] [SMulCommClass R A A] [IsScalarTower R A A] [Module.Free R A] [Module.Finite R A]
  {d : ℕ}

theorem rank_bridge_basis_ring (b : Module.Basis (Fin d) R A) (c : Fin d → Fin d → Fin d → ℤ)
    (h : ∀ i j k, structureTensor b i j k = (c i j k : R)) :
    bilinearRank (LinearMap.mul R A) = tensorRank (Tensor.structureConstants (R := R) c) := by
  have e : structureTensor b = Tensor.structureConstants (R := R) c := by
    funext i j k
    exact h i j k
  rw [← e]
  exact algebraRank_eq b

end RingBridges

universe u

/-- Let `A` be a finite-dimensional algebra over an algebraically closed field `K`, and let `W` be a
subspace on which the trace of every matrix representation of `A` vanishes. If `A` is spanned by
`W` and finitely many elements `s_i`, then `A` has at most as many maximal two-sided ideals as
there are elements `s_i`. -/
theorem card_maximalTwoSidedIdeal_le_of_trace (K : Type*) [Field K] [IsAlgClosed K]
    (A : Type u) [Ring A] [Algebra K A] [FiniteDimensional K A] {ι : Type*} [Fintype ι]
    (s : ι → A) (W : Submodule K A)
    (hW : ∀ (d : ℕ) (φ : A →ₐ[K] Matrix (Fin d) (Fin d) K), ∀ w ∈ W, Matrix.trace (φ w) = 0)
    (hs : Submodule.span K (Set.range s) ⊔ W = ⊤) :
    Nat.card (MaximalTwoSidedIdeal A) ≤ Fintype.card ι := by
  classical
  have : IsArtinianRing A := isArtinian_of_tower K (inferInstance : IsArtinian K A)
  let I := Ring.jacobson A
  have hI : IsNilpotent I := IsSemiprimaryRing.isNilpotent
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K (A ⧸ I)
  have hn : Nat.card (MaximalTwoSidedIdeal A) = n := by
    let E := e.toRingEquiv.mapTwoSidedIdeal
    let eq := E.toEquiv.subtypeEquiv (fun J => (E.isCoatom_iff J).symm)
    let equiv := (maximalTwoSidedIdealPiEquiv
      (fun i => Matrix (Fin (d i)) (Fin (d i)) K)).trans eq.symm
    rw [← Nat.card_congr (maximalTwoSidedIdealQuotientEquiv I hI), ← Nat.card_congr equiv,
      Nat.card_fin]
  let π : A →ₐ[K] (∀ i, Matrix (Fin (d i)) (Fin (d i)) K) :=
    e.toAlgHom.comp (Ideal.Quotient.mkₐ K I)
  have hπ : Function.Surjective π := e.surjective.comp (Ideal.Quotient.mkₐ_surjective K I)
  let L : A →ₗ[K] (Fin n → K) := LinearMap.pi fun i =>
    (Matrix.traceLinearMap (Fin (d i)) K K) ∘ₗ (LinearMap.proj i) ∘ₗ π.toLinearMap
  have hL : ∀ a i, L a i = Matrix.trace (π a i) := fun _ _ => rfl
  have hWL : W ≤ LinearMap.ker L := by
    intro w hw
    rw [LinearMap.mem_ker]
    funext i
    rw [hL]
    exact hW (d i) ((Pi.evalAlgHom K (fun i => Matrix (Fin (d i)) (Fin (d i)) K) i).comp π) w hw
  have hsurj : Function.Surjective L := by
    intro v
    obtain ⟨a, ha⟩ := hπ (fun i => Matrix.single (⟨0, Nat.pos_of_ne_zero (hd i).out⟩ : Fin (d i))
      (⟨0, Nat.pos_of_ne_zero (hd i).out⟩ : Fin (d i)) (v i))
    refine ⟨a, funext fun i => ?_⟩
    rw [hL, ha, Matrix.trace_single_eq_same]
  have htop : (⊤ : Submodule K (Fin n → K)) ≤ Submodule.span K (Set.range (L ∘ s)) := by
    intro v _
    obtain ⟨a, rfl⟩ := hsurj v
    have ha : a ∈ Submodule.span K (Set.range s) ⊔ W := by
      rw [hs]; exact Submodule.mem_top
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
    rw [map_add, LinearMap.mem_ker.mp (hWL hy), add_zero]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin := Submodule.finrank_mono htop
  rw [finrank_top, Module.finrank_fin_fun] at hfin
  rw [hn]
  exact hfin.trans (finrank_range_le_card (R := K) (L ∘ s))



/-! The Alder–Strassen bound for the number of products of quadratic algorithms and of
straight-line programs that compute the multiplication of a finite-dimensional associative
algebra `A` over a field: at least `2 dim A - t`, where `t` is the number of maximal two-sided
ideals of `A`.

For the coordinate polynomials of a bilinear map the two counts agree: the quadratic part of a
program's values is spanned by one product of linear forms per multiplication. A quadratic
algorithm for a bilinear map `f : M → N → P` writes `f x y` as a linear combination of products
`u t (x, y) * v t (x, y)` of linear forms on `M × N`; for forms of degree two an identity of
functions is an identity of polynomials, so no coordinates are needed.

The proof follows the rank argument with linear forms in both inputs together. A product dies on
a subspace `L` of `M × N` when one of its factors vanishes there. Cutting a subspace by the kernel
of a factor that does not vanish on a target subspace `J` kills one product and lowers the
dimension by one; repeating this until every surviving factor vanishes on `L ∩ J` keeps
`L + J` fixed. Substituting `L` for the inputs then drops the killed products. Every test of
the surviving products uses two points of `L`, where the killed products vanish in the polar
identity `f x y' + f x' y = ∑ t, (u t z * v t z' + u t z' * v t z) • c t`. A nilpotent two-sided
ideal `I` removes `2 dim I` products, and a simple factor `S` of a product `S × B` removes
`2 dim S - 1` of them. -/

section L3
open OpenTanuki

open Finset Module MvPolynomial StraightLine

/-! ### Programs and quadratic algorithms for bilinear maps -/

section Equality

variable {R : Type*} [CommRing R] {m n k : ℕ}

/-- A straight-line program for the coordinate polynomials of a tensor gives a quadratic
algorithm with as many products. -/
theorem Tensor.quadraticComplexity_le_multiplicativeComplexity (T : Tensor m n k R) :
    quadraticComplexity T.bilinearPolynomial ≤ multiplicativeComplexity T.bilinearPolynomial := by
  obtain ⟨l, P, outs, hP, hc⟩ :=
    (Nat.sInf_mem (T.exists_computableWithin_bilinearPolynomial Costs.multiplicative) :
      ComputableWithin Costs.multiplicative T.bilinearPolynomial
        (multiplicativeComplexity T.bilinearPolynomial))
  obtain ⟨a, b, ha, hb, hspan⟩ := P.exists_quadraticProducts
  refine (quadraticComplexity_le ⟨a, b, ha, hb, fun o => ?_⟩).trans hc
  have h := hspan (outs o)
  rwa [hP o, homogeneousComponent_eq_self (T.bilinearPolynomial_isHomogeneous o)] at h

/-- For the coordinate polynomials of a tensor, straight-line programs and quadratic algorithms
need the same number of products. -/
theorem Tensor.multiplicativeComplexity_eq_quadraticComplexity (T : Tensor m n k R) :
    multiplicativeComplexity T.bilinearPolynomial = quadraticComplexity T.bilinearPolynomial :=
  le_antisymm T.multiplicativeComplexity_le_quadraticComplexity
    (Tensor.quadraticComplexity_le_multiplicativeComplexity T)

variable [StrongRankCondition R] {M N P : Type*} [AddCommGroup M] [Module R M] [AddCommGroup N]
  [Module R N] [AddCommGroup P] [Module R P] [Module.Free R M] [Module.Finite R M]
  [Module.Free R N] [Module.Finite R N] [Module.Free R P] [Module.Finite R P]

/-- For a bilinear map, straight-line programs and quadratic algorithms need the same number of
products. -/
theorem multiplicativeComplexity_bilinearPolynomials_eq_quadraticComplexity
    (f : M →ₗ[R] N →ₗ[R] P) :
    multiplicativeComplexity (bilinearPolynomials f) = quadraticComplexity (bilinearPolynomials f) :=
  Tensor.multiplicativeComplexity_eq_quadraticComplexity _

end Equality

section Forms

variable {F : Type*} [Field F]
variable {M N P M' N' P' : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup P] [Module F P] [AddCommGroup M'] [Module F M'] [AddCommGroup N'] [Module F N']
  [AddCommGroup P'] [Module F P']

/-- Some quadratic algorithm with `r` products computes `f`: `f x y` is a linear combination of
products of two linear forms in `(x, y)`. -/
def QuadraticAlgorithmWithin (f : M →ₗ[F] N →ₗ[F] P) (r : ℕ) : Prop :=
  ∃ (u v : Fin r → (M × N) →ₗ[F] F) (c : Fin r → P),
    ∀ x y, f x y = ∑ t, (u t (x, y) * v t (x, y)) • c t

/-- A quadratic algorithm may index its products by any finite set. -/
theorem quadraticAlgorithmWithin_of_finset {f : M →ₗ[F] N →ₗ[F] P} {ι : Type*} (s : Finset ι)
    (u v : ι → (M × N) →ₗ[F] F) (c : ι → P)
    (h : ∀ x y, f x y = ∑ t ∈ s, (u t (x, y) * v t (x, y)) • c t) :
    QuadraticAlgorithmWithin f s.card := by
  refine ⟨fun i => u (s.equivFin.symm i), fun i => v (s.equivFin.symm i),
    fun i => c (s.equivFin.symm i), fun x y => ?_⟩
  rw [h x y, ← sum_coe_sort s]
  exact (Fintype.sum_equiv s.equivFin.symm _ _ fun _ => rfl).symm

/-- The polar identity of a quadratic algorithm. -/
theorem polar_of_quadraticAlgorithm {f : M →ₗ[F] N →ₗ[F] P} {r : ℕ}
    {u v : Fin r → (M × N) →ₗ[F] F} {c : Fin r → P}
    (h : ∀ x y, f x y = ∑ t, (u t (x, y) * v t (x, y)) • c t) (z z' : M × N) :
    f z.1 z'.2 + f z'.1 z.2 = ∑ t, (u t z * v t z' + u t z' * v t z) • c t := by
  calc f z.1 z'.2 + f z'.1 z.2 = f (z.1 + z'.1) (z.2 + z'.2) - f z.1 z.2 - f z'.1 z'.2 := by
        simp only [map_add, LinearMap.add_apply]
        abel
    _ = ∑ t, (u t (z + z') * v t (z + z')) • c t - ∑ t, (u t z * v t z) • c t -
          ∑ t, (u t z' * v t z') • c t := by
        rw [h (z.1 + z'.1) (z.2 + z'.2), h z.1 z.2, h z'.1 z'.2]
        rfl
    _ = ∑ t, (u t z * v t z' + u t z' * v t z) • c t := by
        rw [← sum_sub_distrib, ← sum_sub_distrib]
        refine sum_congr rfl fun t _ => ?_
        rw [← sub_smul, ← sub_smul, map_add, map_add]
        congr 1
        ring

/-- Substituting linear forms in new inputs for the inputs and applying a linear map to the
output keeps a quadratic algorithm, and the products whose factor vanishes after the
substitution or whose output is killed drop out. -/
theorem QuadraticAlgorithmWithin.of_kill {f : M →ₗ[F] N →ₗ[F] P} {r : ℕ}
    {u v : Fin r → (M × N) →ₗ[F] F} {c : Fin r → P}
    (h : ∀ x y, f x y = ∑ t, (u t (x, y) * v t (x, y)) • c t) {f' : M' →ₗ[F] N' →ₗ[F] P'}
    (σ : M' × N' →ₗ[F] M × N) (π : P →ₗ[F] P')
    (hf : ∀ x y, f' x y = π (f (σ (x, y)).1 (σ (x, y)).2)) (K : Finset (Fin r))
    (hK : ∀ t ∈ K, (∀ z, u t (σ z) = 0) ∨ (∀ z, v t (σ z) = 0) ∨ π (c t) = 0) :
    QuadraticAlgorithmWithin f' (r - K.card) := by
  classical
  have hcard : Kᶜ.card = r - K.card := by rw [card_compl, Fintype.card_fin]
  rw [← hcard]
  refine quadraticAlgorithmWithin_of_finset Kᶜ (fun t => (u t).comp σ) (fun t => (v t).comp σ)
    (fun t => π (c t)) fun x y => ?_
  rw [hf, h, map_sum]
  simp only [map_smul, LinearMap.comp_apply]
  symm
  refine sum_subset (subset_univ _) fun t _ ht => ?_
  rw [mem_compl, not_not] at ht
  rcases hK t ht with h0 | h0 | h0
  · rw [h0, zero_mul, zero_smul]
  · rw [h0, mul_zero, zero_smul]
  · rw [h0, smul_zero]

/-- The coordinates of a bilinear map in bases. -/
private theorem repr_apply_eq_sum {m n k : ℕ} (bM : Basis (Fin m) F M) (bN : Basis (Fin n) F N)
    (bP : Basis (Fin k) F P) (f : M →ₗ[F] N →ₗ[F] P) (x : M) (y : N) (o : Fin k) :
    bP.repr (f x y) o =
      ∑ i, ∑ j, bilinearTensor bM bN bP f i j o * bM.repr x i * bN.repr y j := by
  conv_lhs => rw [← bM.sum_repr x, ← bN.sum_repr y]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, bilinearTensor,
    Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

/-- A quadratic algorithm for the coordinate polynomials of a bilinear map in any bases is a
quadratic algorithm for the map. -/
theorem quadraticAlgorithmWithin_of_quadraticWithin {m n k r : ℕ} (bM : Basis (Fin m) F M)
    (bN : Basis (Fin n) F N) (bP : Basis (Fin k) F P) (f : M →ₗ[F] N →ₗ[F] P)
    (h : QuadraticWithin (bilinearTensor bM bN bP f).bilinearPolynomial r) :
    QuadraticAlgorithmWithin f r := by
  classical
  obtain ⟨a, b, ha, hb, hspan⟩ := h
  have hlin (p : MvPolynomial (Fin (m + n)) F) (hp : p.IsHomogeneous 1) :
      ∃ g : Fin (m + n) → F, ∑ i, g i • X i = p := by
    apply (Submodule.mem_span_range_iff_exists_fun F).mp
    rw [← homogeneousSubmodule_one_eq_span_X]
    exact hp
  choose α hα using fun t => hlin (a t) (ha t)
  choose β hβ using fun t => hlin (b t) (hb t)
  choose lam hlam using fun o => (Submodule.mem_span_range_iff_exists_fun F).mp (hspan o)
  let coord : Fin (m + n) → (M × N) →ₗ[F] F :=
    Fin.append (fun i => (bM.coord i).comp (LinearMap.fst F M N))
      (fun j => (bN.coord j).comp (LinearMap.snd F M N))
  let pt : M × N → Fin (m + n) → F := fun z => Fin.append (fun i => bM.repr z.1 i)
    (fun j => bN.repr z.2 j)
  have hcoord (z : M × N) (i : Fin (m + n)) : coord i z = pt z i := by
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i
    · simp [coord, pt]
    · simp [coord, pt]
  have hev (g : Fin (m + n) → F) (z : M × N) :
      eval (pt z) (∑ i, g i • X i) = (∑ i, g i • coord i) z := by
    simp only [map_sum, smul_eval, eval_X, LinearMap.sum_apply, LinearMap.smul_apply,
      smul_eq_mul, hcoord]
  let T := bilinearTensor bM bN bP f
  have hT (x : M) (y : N) (o : Fin k) : eval (pt (x, y)) (T.bilinearPolynomial o) =
      bP.repr (f x y) o := by
    rw [Tensor.bilinearPolynomial_eq_sum, repr_apply_eq_sum bM bN bP f x y o]
    simp only [map_sum, map_mul, smul_eval, eval_X, pt, Fin.append_left, Fin.append_right]
    rfl
  refine ⟨fun t => ∑ i, α t i • coord i, fun t => ∑ i, β t i • coord i,
    fun t => ∑ o, lam o t • bP o, fun x y => ?_⟩
  have heval (o : Fin k) : ∑ t, lam o t * ((∑ i, α t i • coord i) (x, y) *
      (∑ i, β t i • coord i) (x, y)) = bP.repr (f x y) o := by
    rw [← hT x y o, ← hlam o]
    simp only [map_sum, smul_eval, map_mul, ← hα, ← hβ, hev]
  calc f x y = ∑ o, bP.repr (f x y) o • bP o := (bP.sum_repr _).symm
    _ = ∑ o, (∑ t, lam o t * ((∑ i, α t i • coord i) (x, y) *
          (∑ i, β t i • coord i) (x, y))) • bP o := by
        refine sum_congr rfl fun o _ => ?_
        rw [heval o]
    _ = _ := by
        simp only [sum_smul, smul_sum, smul_smul]
        rw [sum_comm]
        refine sum_congr rfl fun t _ => sum_congr rfl fun o _ => ?_
        congr 1
        ring

/-- The quadratic form `∑ p q, G p q x_p x_q`. -/
private noncomputable def quadPoly {k : ℕ} (G : Fin k → Fin k → F) : MvPolynomial (Fin k) F :=
  ∑ p, ∑ q, G p q • (X p * X q)

private theorem quadPoly_add {k : ℕ} (G G' : Fin k → Fin k → F) :
    quadPoly (fun p q => G p q + G' p q) = quadPoly G + quadPoly G' := by
  simp only [quadPoly, add_smul, sum_add_distrib]

private theorem quadPoly_transpose {k : ℕ} (G : Fin k → Fin k → F) :
    quadPoly (fun p q => G q p) = quadPoly G := by
  unfold quadPoly
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [mul_comm]

/-- A quadratic form depends only on the diagonal and on the sums `G p q + G q p`. -/
private theorem quadPoly_eq_upper {k : ℕ} (G : Fin k → Fin k → F) :
    quadPoly G = quadPoly (fun p q => if p < q then G p q + G q p else if p = q then G p q else 0) := by
  have h1 : quadPoly G = quadPoly (fun p q => (if p < q then G p q else 0) +
      (if p = q then G p q else 0)) + quadPoly (fun p q => if q < p then G p q else 0) := by
    rw [← quadPoly_add]
    congr 1
    funext p q
    rcases lt_trichotomy p q with h | h | h
    · simp [h, h.ne, not_lt.mpr h.le]
    · simp [h]
    · simp [h, h.ne', not_lt.mpr h.le]
  rw [h1, ← quadPoly_transpose (fun p q => if q < p then G p q else 0), ← quadPoly_add]
  congr 1
  funext p q
  rcases lt_trichotomy p q with h | h | h
  · simp [h, h.ne]
  · simp [h]
  · simp [h.ne', not_lt.mpr h.le]

private theorem linear_mul_linear {k : ℕ} (α β : Fin k → F) :
    (∑ p, α p • X p) * (∑ q, β q • X q) = quadPoly fun p q => α p * β q := by
  rw [sum_mul_sum]
  simp only [quadPoly, smul_mul_smul]

/-- A quadratic algorithm for a bilinear map is one for its coordinate polynomials in any bases. -/
theorem quadraticWithin_of_quadraticAlgorithmWithin {m n k r : ℕ} (bM : Basis (Fin m) F M)
    (bN : Basis (Fin n) F N) (bP : Basis (Fin k) F P) (f : M →ₗ[F] N →ₗ[F] P)
    (h : QuadraticAlgorithmWithin f r) :
    QuadraticWithin (bilinearTensor bM bN bP f).bilinearPolynomial r := by
  classical
  obtain ⟨u, v, c, hc⟩ := h
  have hpol := polar_of_quadraticAlgorithm hc
  let E : Fin (m + n) → M × N := Fin.append (fun i => (bM i, 0)) (fun j => (0, bN j))
  have hlin (g : (M × N) →ₗ[F] F) : (∑ p, g (E p) • X p : MvPolynomial (Fin (m + n)) F).IsHomogeneous 1 :=
    IsHomogeneous.sum _ _ _ fun p _ => by
      rw [smul_eq_C_mul]
      exact isHomogeneous_C_mul_X _ _
  refine ⟨fun t => ∑ p, u t (E p) • X p, fun t => ∑ p, v t (E p) • X p, fun t => hlin _,
    fun t => hlin _, fun o => ?_⟩
  let GT : Fin (m + n) → Fin (m + n) → F := fun p q => bP.repr (f (E p).1 (E q).2) o
  let GR : Fin (m + n) → Fin (m + n) → F := fun p q =>
    ∑ t, bP.repr (c t) o * (u t (E p) * v t (E q))
  have hT : (bilinearTensor bM bN bP f).bilinearPolynomial o = quadPoly GT := by
    rw [Tensor.bilinearPolynomial_eq_sum]
    simp only [quadPoly, GT, Fin.sum_univ_add, E, Fin.append_left, Fin.append_right, map_zero,
      LinearMap.zero_apply, Finsupp.coe_zero, Pi.zero_apply, zero_smul, sum_const_zero, zero_add,
      add_zero, bilinearTensor, smul_mul_assoc]
  have hR : (∑ t, bP.repr (c t) o • ((∑ p, u t (E p) • X p) * (∑ p, v t (E p) • X p)) :
      MvPolynomial (Fin (m + n)) F) = quadPoly GR := by
    simp only [linear_mul_linear, quadPoly, smul_sum, smul_smul, GR, sum_smul]
    rw [sum_comm]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_comm]
  have hGT (p q : Fin (m + n)) : GT p q + GT q p = GR p q + GR q p := by
    simp only [GT, GR, ← map_add, ← Finsupp.add_apply, hpol (E p) (E q), map_sum, map_smul,
      Finsupp.coe_finsetSum, Finsupp.coe_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ← sum_add_distrib]
    exact sum_congr rfl fun t _ => by ring
  have hGd (p : Fin (m + n)) : GT p p = GR p p := by
    simp only [GT, GR, hc, map_sum, map_smul, Finsupp.coe_finsetSum, Finsupp.coe_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact sum_congr rfl fun t _ => by ring
  have key : (bilinearTensor bM bN bP f).bilinearPolynomial o =
      ∑ t, bP.repr (c t) o • ((∑ p, u t (E p) • X p) * (∑ p, v t (E p) • X p)) := by
    rw [hT, hR, quadPoly_eq_upper GT, quadPoly_eq_upper GR]
    congr 1
    funext p q
    split_ifs with h1 h2
    · exact hGT p q
    · subst h2; exact hGd p
    · rfl
  rw [key]
  exact Submodule.sum_mem _ fun t _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

variable [Module.Finite F M] [Module.Finite F N] [Module.Finite F P]

/-- A quadratic algorithm for a bilinear map bounds the number of products of quadratic algorithms
for its coordinate polynomials. -/
theorem quadraticComplexity_bilinearPolynomials_le_of_quadraticAlgorithmWithin
    (f : M →ₗ[F] N →ₗ[F] P) {r : ℕ} (h : QuadraticAlgorithmWithin f r) :
    quadraticComplexity (bilinearPolynomials f) ≤ r :=
  quadraticComplexity_le (quadraticWithin_of_quadraticAlgorithmWithin _ _ _ f h)

/-- A quadratic algorithm for a bilinear map bounds the number of products of straight-line
programs for its coordinate polynomials. -/
theorem multiplicativeComplexity_bilinearPolynomials_le_of_quadraticAlgorithmWithin
    (f : M →ₗ[F] N →ₗ[F] P) {r : ℕ} (h : QuadraticAlgorithmWithin f r) :
    multiplicativeComplexity (bilinearPolynomials f) ≤ r := by
  rw [multiplicativeComplexity_bilinearPolynomials_eq_quadraticComplexity]
  exact quadraticComplexity_bilinearPolynomials_le_of_quadraticAlgorithmWithin f h

/-- A quadratic algorithm for the coordinate polynomials of a bilinear map is one for the map. -/
theorem quadraticAlgorithmWithin_of_bilinearPolynomials (f : M →ₗ[F] N →ₗ[F] P) {r : ℕ}
    (h : QuadraticWithin (bilinearPolynomials f) r) : QuadraticAlgorithmWithin f r :=
  quadraticAlgorithmWithin_of_quadraticWithin _ _ _ f h

/-- A lower bound on every quadratic algorithm for `f` bounds the number of products of quadratic
algorithms for its coordinate polynomials. -/
theorem le_quadraticComplexity_of_forall (f : M →ₗ[F] N →ₗ[F] P) {b : ℕ}
    (h : ∀ r, QuadraticAlgorithmWithin f r → b ≤ r) :
    b ≤ quadraticComplexity (bilinearPolynomials f) :=
  h _ (quadraticAlgorithmWithin_of_bilinearPolynomials f
    (Nat.sInf_mem (exists_quadraticWithin_bilinearPolynomials f)))

/-- A lower bound on every quadratic algorithm for `f` bounds the number of products of
straight-line programs for its coordinate polynomials. -/
theorem le_multiplicativeComplexity_of_forall (f : M →ₗ[F] N →ₗ[F] P) {b : ℕ}
    (h : ∀ r, QuadraticAlgorithmWithin f r → b ≤ r) :
    b ≤ multiplicativeComplexity (bilinearPolynomials f) := by
  rw [multiplicativeComplexity_bilinearPolynomials_eq_quadraticComplexity]
  exact le_quadraticComplexity_of_forall f h

end Forms

/-! ### Killing products on subspaces -/

section Kill

variable {F : Type*} [Field F] {V : Type*} [AddCommGroup V] [Module F V]

/-- Cutting a subspace by the kernel of a linear form that does not vanish on it lowers its
dimension by one. -/
theorem finrank_inf_ker_add_one [FiniteDimensional F V] (W : Submodule F V) (w : V →ₗ[F] F)
    {z : V} (hz : z ∈ W) (hwz : w z ≠ 0) :
    finrank F ↥(W ⊓ LinearMap.ker w) + 1 = finrank F W := by
  have hz0 : z ≠ 0 := fun h => hwz (by rw [h, map_zero])
  have hsup : (W ⊓ LinearMap.ker w) ⊔ (F ∙ z) = W := by
    apply le_antisymm
    · exact sup_le inf_le_left ((Submodule.span_singleton_le_iff_mem _ _).mpr hz)
    · intro l hl
      rw [← sub_add_cancel l ((w l / w z) • z)]
      refine Submodule.add_mem_sup (Submodule.mem_inf.mpr ⟨W.sub_mem hl (W.smul_mem _ hz), ?_⟩)
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self z))
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hwz, sub_self]
  have hinf : (W ⊓ LinearMap.ker w) ⊓ (F ∙ z) = ⊥ := by
    rw [eq_bot_iff]
    intro l hl
    obtain ⟨hl₁, hlz⟩ := Submodule.mem_inf.mp hl
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hlz
    have hk := (Submodule.mem_inf.mp hl₁).2
    rw [LinearMap.mem_ker, map_smul, smul_eq_mul] at hk
    rw [(mul_eq_zero.mp hk).resolve_right hwz, zero_smul]
    exact Submodule.zero_mem _
  have h := Submodule.finrank_sup_add_finrank_inf_eq (W ⊓ LinearMap.ker w) (F ∙ z)
  rw [hsup, hinf, finrank_bot, finrank_span_singleton hz0] at h
  omega

/-- Killing products one at a time. Starting from `L₀`, there is a subspace `L ≤ L₀` and a set
`K` of products from `pool` such that every product in `K` has a factor that vanishes on `L`,
`L` has codimension `K.card` in `L₀`, `L` together with `L₀ ∩ J` spans `L₀`, and every other
product of `pool` has both factors vanishing on `L ∩ J`. -/
theorem exists_kill [FiniteDimensional F V] {ι : Type*} [DecidableEq ι]
    (u v : ι → V →ₗ[F] F) (pool : Finset ι) (J L₀ : Submodule F V) :
    ∃ (L : Submodule F V) (K : Finset ι), L ≤ L₀ ∧ K ⊆ pool ∧
      (∀ t ∈ K, (∀ z ∈ L, u t z = 0) ∨ (∀ z ∈ L, v t z = 0)) ∧
      L ⊔ (L₀ ⊓ J) = L₀ ∧ finrank F L + K.card = finrank F L₀ ∧
      ∀ t ∈ pool, t ∉ K → ∀ z ∈ L ⊓ J, u t z = 0 ∧ v t z = 0 := by
  suffices H : ∀ (m : ℕ) (L : Submodule F V) (K : Finset ι), pool.card - K.card = m → L ≤ L₀ →
      K ⊆ pool → (∀ t ∈ K, (∀ z ∈ L, u t z = 0) ∨ (∀ z ∈ L, v t z = 0)) →
      L ⊔ (L₀ ⊓ J) = L₀ → finrank F L + K.card = finrank F L₀ →
      ∃ (L' : Submodule F V) (K' : Finset ι), L' ≤ L₀ ∧ K' ⊆ pool ∧
        (∀ t ∈ K', (∀ z ∈ L', u t z = 0) ∨ (∀ z ∈ L', v t z = 0)) ∧
        L' ⊔ (L₀ ⊓ J) = L₀ ∧ finrank F L' + K'.card = finrank F L₀ ∧
        ∀ t ∈ pool, t ∉ K' → ∀ z ∈ L' ⊓ J, u t z = 0 ∧ v t z = 0 from
    H _ L₀ ∅ rfl le_rfl (empty_subset _) (by simp) (sup_eq_left.mpr inf_le_left) (by simp)
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro L K hm hL hK hkill hsup hdim
    by_cases hstuck : ∀ t ∈ pool, t ∉ K → ∀ z ∈ L ⊓ J, u t z = 0 ∧ v t z = 0
    · exact ⟨L, K, hL, hK, hkill, hsup, hdim, hstuck⟩
    push Not at hstuck
    obtain ⟨t, htp, htK, z, hz, hne⟩ := hstuck
    obtain ⟨w, hw, hwz⟩ : ∃ w : V →ₗ[F] F, (w = u t ∨ w = v t) ∧ w z ≠ 0 := by
      by_cases h0 : u t z = 0
      · exact ⟨v t, Or.inr rfl, hne h0⟩
      · exact ⟨u t, Or.inl rfl, h0⟩
    have hzL := (Submodule.mem_inf.mp hz).1
    have hzJ := (Submodule.mem_inf.mp hz).2
    have hsub : insert t K ⊆ pool := insert_subset htp hK
    have hlt : K.card < pool.card := by
      have := card_le_card hsub
      rw [card_insert_of_notMem htK] at this
      omega
    refine ih (pool.card - (insert t K).card) ?_ (L ⊓ LinearMap.ker w) (insert t K) rfl
      (inf_le_left.trans hL) hsub ?_ ?_ ?_
    · rw [card_insert_of_notMem htK]
      omega
    · intro t' ht'
      rcases mem_insert.mp ht' with rfl | ht'
      · rcases hw with rfl | rfl
        · exact Or.inl fun y hy => (Submodule.mem_inf.mp hy).2
        · exact Or.inr fun y hy => (Submodule.mem_inf.mp hy).2
      · rcases hkill t' ht' with h | h
        · exact Or.inl fun y hy => h y (Submodule.mem_inf.mp hy).1
        · exact Or.inr fun y hy => h y (Submodule.mem_inf.mp hy).1
    · apply le_antisymm
      · exact sup_le (inf_le_left.trans hL) inf_le_left
      · calc L₀ = L ⊔ (L₀ ⊓ J) := hsup.symm
          _ ≤ (L ⊓ LinearMap.ker w) ⊔ (L₀ ⊓ J) := by
            refine sup_le ?_ le_sup_right
            intro l hl
            rw [← sub_add_cancel l ((w l / w z) • z)]
            refine Submodule.add_mem_sup
              (Submodule.mem_inf.mpr ⟨L.sub_mem hl (L.smul_mem _ hzL), ?_⟩)
              ((L₀ ⊓ J).smul_mem _ (Submodule.mem_inf.mpr ⟨hL hzL, hzJ⟩))
            rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hwz,
              sub_self]
    · have h1 := finrank_inf_ker_add_one L w hzL hwz
      rw [card_insert_of_notMem htK]
      omega

/-- When `L + J` is everything, some linear map sends each point into `L` and differs from it by
an element of `J`. -/
theorem exists_retraction_of_sup_eq_top (L J : Submodule F V) (h : L ⊔ J = ⊤) :
    ∃ σ : V →ₗ[F] V, ∀ z, σ z ∈ L ∧ z - σ z ∈ J := by
  let g : L →ₗ[F] V ⧸ J := J.mkQ.comp L.subtype
  have hg : LinearMap.range g = ⊤ := by
    rw [eq_top_iff]
    rintro q -
    obtain ⟨z, rfl⟩ := J.mkQ_surjective q
    have hz : z ∈ L ⊔ J := by rw [h]; exact Submodule.mem_top
    obtain ⟨l, hl, j, hj, rfl⟩ := Submodule.mem_sup.mp hz
    refine ⟨⟨l, hl⟩, ?_⟩
    change J.mkQ l = J.mkQ (l + j)
    have hj0 : J.mkQ j = 0 := (Submodule.Quotient.mk_eq_zero J).mpr hj
    rw [map_add, hj0, add_zero]
  obtain ⟨s, hs⟩ := g.exists_rightInverse_of_surjective hg
  refine ⟨L.subtype.comp (s.comp J.mkQ), fun z => ⟨(s (J.mkQ z)).2, ?_⟩⟩
  have he := LinearMap.congr_fun hs (J.mkQ z)
  change Submodule.Quotient.mk (s (J.mkQ z) : V) = Submodule.Quotient.mk z at he
  exact (Submodule.Quotient.eq J).mp he.symm

end Kill

/-! ### Algebras -/

section Algebra

variable {F : Type*} [Field F]

/-- Isomorphic algebras have quadratic algorithms with the same number of products. -/
theorem QuadraticAlgorithmWithin.congr_mul {A A' : Type*} [Ring A] [Algebra F A] [Ring A']
    [Algebra F A'] (e : A ≃ₐ[F] A') {r : ℕ} (h : QuadraticAlgorithmWithin (LinearMap.mul F A) r) :
    QuadraticAlgorithmWithin (LinearMap.mul F A') r := by
  obtain ⟨u, v, c, hc⟩ := h
  have h' := QuadraticAlgorithmWithin.of_kill hc (f' := LinearMap.mul F A')
    (LinearMap.prodMap e.symm.toLinearMap e.symm.toLinearMap) e.toLinearMap
    (fun x y => by simp [map_mul]) ∅ (by simp)
  simpa using h'

variable {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A]

/-- Passing to the quotient by a nilpotent two-sided ideal `I` removes `2 dim I` products of a
quadratic algorithm for the multiplication. -/
theorem QuadraticAlgorithmWithin.quotient_of_isNilpotent (I : Ideal A) [I.IsTwoSided]
    (hI : IsNilpotent I) {r : ℕ} (h : QuadraticAlgorithmWithin (LinearMap.mul F A) r) :
    ∃ r', QuadraticAlgorithmWithin (LinearMap.mul F (A ⧸ I)) r' ∧
      r' + 2 * finrank F (I.restrictScalars F) ≤ r := by
  classical
  obtain ⟨u, v, c, hc⟩ := h
  have hpol := polar_of_quadraticAlgorithm hc
  let I' := I.restrictScalars F
  let J : Submodule F (A × A) := I'.prod I'
  obtain ⟨L, K, -, -, hkill, hsup, hdim, hstuck⟩ := exists_kill u v univ J ⊤
  rw [top_inf_eq] at hsup
  have hzero (z : A × A) (hz : z ∈ L ⊓ J) (z' : A × A) (hz' : z' ∈ L) :
      z.1 * z'.2 + z'.1 * z.2 = 0 := by
    have he := hpol z z'
    simp only [LinearMap.mul_apply'] at he
    rw [he]
    refine sum_eq_zero fun t _ => ?_
    by_cases htK : t ∈ K
    · rcases hkill t htK with h0 | h0
      · rw [h0 z (Submodule.mem_inf.mp hz).1, h0 z' hz', zero_mul, zero_mul, add_zero, zero_smul]
      · rw [h0 z (Submodule.mem_inf.mp hz).1, h0 z' hz', mul_zero, mul_zero, add_zero,
          zero_smul]
    · obtain ⟨h1, h2⟩ := hstuck t (mem_univ t) htK z hz
      rw [h1, h2, zero_mul, mul_zero, add_zero, zero_smul]
  have hbot : L ⊓ J = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    obtain ⟨hx, hy⟩ := Submodule.mem_prod.mp (Submodule.mem_inf.mp hz).2
    have hx' : z.1 ∈ I := hx
    have hy' : z.2 ∈ I := hy
    have hmem (p : A × A) : p ∈ L ⊔ J := by rw [hsup]; exact Submodule.mem_top
    obtain ⟨l₁, hl₁, j₁, hj₁, h₁⟩ := Submodule.mem_sup.mp (hmem ((0 : A), (1 : A)))
    obtain ⟨l₂, hl₂, j₂, hj₂, h₂⟩ := Submodule.mem_sup.mp (hmem ((1 : A), (0 : A)))
    obtain ⟨ha, hb⟩ := Submodule.mem_prod.mp hj₁
    obtain ⟨hc', hd⟩ := Submodule.mem_prod.mp hj₂
    have ha' : j₁.1 ∈ I := ha
    have hb' : j₁.2 ∈ I := hb
    have hc'' : j₂.1 ∈ I := hc'
    have hd' : j₂.2 ∈ I := hd
    have e₁ := hzero z hz l₁ hl₁
    have e₂ := hzero z hz l₂ hl₂
    rw [eq_sub_of_add_eq h₁] at e₁
    rw [eq_sub_of_add_eq h₂] at e₂
    simp only [Prod.fst_sub, Prod.snd_sub] at e₁ e₂
    have hx₁ : z.1 = z.1 * j₁.2 + j₁.1 * z.2 := eq_of_sub_eq_zero (by rw [← e₁]; noncomm_ring)
    have hy₁ : z.2 = j₂.1 * z.2 + z.1 * j₂.2 := eq_of_sub_eq_zero (by rw [← e₂]; noncomm_ring)
    have hpow (k : ℕ) : z.1 ∈ I ^ k ∧ z.2 ∈ I ^ k := by
      induction k with
      | zero =>
        simp only [Submodule.pow_zero, Ideal.one_eq_top, Submodule.mem_top, and_self]
      | succ k ih =>
        constructor
        · rw [hx₁]
          refine Ideal.add_mem _ ?_ ?_
          · rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul ih.1 hb'
          · rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul ha' ih.2
        · rw [hy₁]
          refine Ideal.add_mem _ ?_ ?_
          · rw [Ideal.IsTwoSided.pow_succ]; exact Ideal.mul_mem_mul hc'' ih.2
          · rw [Submodule.pow_succ]; exact Ideal.mul_mem_mul ih.1 hd'
    obtain ⟨e, he⟩ := hI
    obtain ⟨h1, h2⟩ := hpow e
    rw [he] at h1 h2
    exact Prod.ext (Ideal.mem_bot.mp h1) (Ideal.mem_bot.mp h2)
  have hJ : finrank F J = 2 * finrank F I' := by
    rw [(Submodule.prodEquiv I' I').finrank_eq, Module.finrank_prod]
    ring
  have hcard : K.card = 2 * finrank F I' := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq L J
    rw [hsup, hbot, finrank_bot, finrank_top] at h
    rw [finrank_top] at hdim
    omega
  obtain ⟨σ', hσ'⟩ := exists_retraction_of_sup_eq_top L J hsup
  let q := Ideal.Quotient.mkₐ F I
  obtain ⟨sec, hsec⟩ := q.toLinearMap.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective F I))
  have hsec' (x : A ⧸ I) : q (sec x) = x := LinearMap.congr_fun hsec x
  let σ := σ'.comp (sec.prodMap sec)
  have hq (a b : A) (hab : a - b ∈ I) : q b = q a := by
    rw [Ideal.Quotient.mkₐ_eq_mk]
    exact (Ideal.Quotient.eq.mpr hab).symm
  refine ⟨r - K.card, QuadraticAlgorithmWithin.of_kill hc σ q.toLinearMap (fun x y => ?_) K
    (fun t ht => ?_), ?_⟩
  · obtain ⟨-, hJm⟩ := hσ' (sec x, sec y)
    obtain ⟨h1, h2⟩ := Submodule.mem_prod.mp hJm
    have h1' : q (σ (x, y)).1 = x := by
      change q (σ' (sec x, sec y)).1 = x
      rw [hq (sec x) (σ' (sec x, sec y)).1 h1, hsec']
    have h2' : q (σ (x, y)).2 = y := by
      change q (σ' (sec x, sec y)).2 = y
      rw [hq (sec y) (σ' (sec x, sec y)).2 h2, hsec']
    simp only [LinearMap.mul_apply', AlgHom.toLinearMap_apply, map_mul, h1', h2']
  · rcases hkill t ht with h0 | h0
    · exact Or.inl fun z => h0 _ (hσ' _).1
    · exact Or.inr (Or.inl fun z => h0 _ (hσ' _).1)
  · have h1 := card_le_univ K
    rw [Fintype.card_fin] at h1
    change r - K.card + 2 * finrank F I' ≤ r
    omega

end Algebra

/-! ### A simple factor -/

section Matrix

variable {F : Type*} [Field F] {D : Type*} [DivisionRing D] [Algebra F D] {d : ℕ}


/-- The first row of a matrix. -/
private def topRow : (Matrix (Fin (d + 1)) (Fin (d + 1)) D) →ₗ[F] (Fin (d + 1) → D) where
  toFun x := x 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem topRow_surjective : Function.Surjective (topRow : (Matrix (Fin (d + 1)) (Fin (d + 1)) D) →ₗ[F] _) := by
  intro v
  refine ⟨fun i => if i = 0 then v else 0, ?_⟩
  change (if (0 : Fin (d + 1)) = 0 then v else 0) = v
  exact ite_eq_left rfl

private theorem topRow_mul_zero (x y : (Matrix (Fin (d + 1)) (Fin (d + 1)) D)) (hx : topRow (F := F) x = 0) :
    topRow (F := F) (x * y) = 0 := by
  funext j
  change ∑ k, x 0 k * y k j = 0
  exact sum_eq_zero fun k _ => by rw [show x 0 k = 0 from congrFun hx k, zero_mul]

private theorem eq_zero_of_mul_eq_zero_on_topRow_ker (h : d ≠ 0) (y : (Matrix (Fin (d + 1)) (Fin (d + 1)) D))
    (hy : ∀ x : (Matrix (Fin (d + 1)) (Fin (d + 1)) D), topRow (F := F) x = 0 → x * y = 0) : y = 0 := by
  let i : Fin (d + 1) := ⟨1, by omega⟩
  have hi : i ≠ 0 := by intro he; have := congrArg Fin.val he; simp [i] at this
  ext j k
  have hz := hy (Matrix.single i j 1) (by
    funext l
    change Matrix.single i j (1 : D) 0 l = 0
    simp [Matrix.single, hi])
  have he := congrFun (congrFun hz i) k
  simpa only [Matrix.single_mul_apply_same, one_mul, Matrix.zero_apply] using he

private theorem topRow_condition_eq_zero_of_size_one (W : Submodule F (Fin 1 → D))
    (hW : W ≠ ⊤) (y : Matrix (Fin 1) (Fin 1) D)
    (hy : ∀ x, topRow (F := F) (d := 0) (x * y) ∈ W) : y = 0 := by
  by_contra hy0
  have hy00 : y 0 0 ≠ 0 := by
    intro h
    apply hy0
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact h
  let z : Matrix (Fin 1) (Fin 1) D := Matrix.single 0 0 (y 0 0)⁻¹
  have hz : z * y = 1 := by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    simp [z, inv_mul_cancel₀ hy00]
  apply hW (eq_top_iff.mpr ?_)
  intro a _
  obtain ⟨x, rfl⟩ := topRow_surjective (F := F) (D := D) (d := 0) a
  simpa only [mul_assoc, hz, mul_one] using hy (x * z)

private theorem topRow_condition_eq_zero_of_dimension_one (hd : d = 0)
    (W : Submodule F (Fin (d + 1) → D)) (hW : W ≠ ⊤) (y : (Matrix (Fin (d + 1)) (Fin (d + 1)) D))
    (hy : ∀ x, topRow (F := F) (x * y) ∈ W) : y = 0 := by
  subst d
  exact topRow_condition_eq_zero_of_size_one W hW y hy

/-- If the first rows of all products `x * v * y` lie in a proper subspace, then `v = 0`. -/
private theorem eq_zero_of_topRow_mul_mul_mem (W : Submodule F (Fin (d + 1) → D)) (hW : W ≠ ⊤)
    (v : (Matrix (Fin (d + 1)) (Fin (d + 1)) D)) (h : ∀ x y : (Matrix (Fin (d + 1)) (Fin (d + 1)) D), topRow (F := F) (x * v * y) ∈ W) : v = 0 := by
  by_contra hv
  obtain ⟨i, j, hij⟩ : ∃ i j, v i j ≠ 0 := by
    by_contra! hh
    exact hv (by ext i j; exact hh i j)
  apply hW (eq_top_iff.mpr ?_)
  intro a _
  let x : (Matrix (Fin (d + 1)) (Fin (d + 1)) D) := Matrix.single 0 i 1
  let y : (Matrix (Fin (d + 1)) (Fin (d + 1)) D) := Matrix.of fun k l => if k = j then (v i j)⁻¹ * a l else 0
  have he : topRow (F := F) (x * v * y) = a := by
    funext l
    change (x * v * y) 0 l = a l
    rw [Matrix.mul_apply, sum_eq_single j]
    · rw [Matrix.single_mul_apply_same, one_mul]
      simp only [y, Matrix.of_apply, ↓reduceIte]
      rw [← mul_assoc, mul_inv_cancel₀ hij, one_mul]
    · intro k _ hk
      simp [y, hk]
    · simp
  rw [← he]
  exact h x y

variable [Module.Finite F D] (d) (B : Type*) [Ring B] [Algebra F B] [Module.Finite F B]

/-- A matrix factor `(Matrix (Fin (d + 1)) (Fin (d + 1)) D)` of `(Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B` removes `2 dim (Matrix (Fin (d + 1)) (Fin (d + 1)) D) - 1` products of a quadratic algorithm
for the multiplication. -/
private theorem matrix_factor_quadratic {r : ℕ}
    (h : QuadraticAlgorithmWithin (LinearMap.mul F ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) r) :
    ∃ r', QuadraticAlgorithmWithin (LinearMap.mul F B) r' ∧ r' + (2 * finrank F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) - 1) ≤ r := by
  classical
  obtain ⟨u, v, c, hc⟩ := h
  have hpol := polar_of_quadraticAlgorithm hc
  let U := Fin (d + 1) → D
  let ρ : (Matrix (Fin (d + 1)) (Fin (d + 1)) D) →ₗ[F] U := topRow
  have hS (z z' : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) :
      (z.1 * z'.2 + z'.1 * z.2).1 = ∑ t, (u t z * v t z' + u t z' * v t z) • (c t).1 := by
    have he := hpol z z'
    simp only [LinearMap.mul_apply'] at he
    rw [he, Prod.fst_sum]
    simp only [Prod.smul_fst]
  let vv : Fin r → U := fun t => ρ (c t).1
  have hv : Submodule.span F (vv '' (↑(univ : Finset (Fin r)) : Set (Fin r))) = ⊤ := by
    apply eq_top_iff.mpr
    intro z _
    obtain ⟨x, rfl⟩ := topRow_surjective (F := F) (D := D) (d := d) z
    have hx := hS ((x, 0), (0, 0)) ((0, 0), (1, 0))
    change x * 1 + 0 * 0 = _ at hx
    rw [mul_one, mul_zero, add_zero] at hx
    change ρ x ∈ _
    rw [hx, map_sum]
    simp only [map_smul]
    exact Submodule.sum_mem _ fun t ht =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, ht, rfl⟩)
  obtain ⟨s, _, es, hes⟩ := exists_basis_in univ vv hv
  have hsc : s.card = finrank F U := by
    simpa only [Fintype.card_coe] using (Module.finrank_eq_card_basis es).symm
  obtain ⟨w, hws, hwc⟩ := exists_subset_card_eq (s := s) (n := finrank F U - 1)
    (by rw [hsc]; omega)
  have hwlin : LinearIndependent F (fun i : w => vv i) := by
    let ι (i : w) : s := ⟨i, hws i.2⟩
    have hi : Function.Injective ι :=
      fun _ _ hh => Subtype.ext (congrArg (fun i : s => (i : Fin r)) hh)
    have he : ⇑es ∘ ι = fun i : w => vv i := funext fun i => hes (ι i)
    rw [← he]
    exact es.linearIndependent.comp ι hi
  let W := Submodule.span F (Set.range fun i : w => vv i)
  let bW := Basis.span hwlin
  have hW : W ≠ ⊤ := by
    have hcard : finrank F W = w.card := by
      simpa only [Fintype.card_coe] using Module.finrank_eq_card_basis bW
    have hpos : 0 < finrank F U := Module.finrank_pos
    intro htop
    rw [htop, finrank_top, hwc] at hcard
    omega
  let Cw := Submodule.span F ((fun t => (c t).1) '' (w : Set (Fin r)))
  have hmemw (z z' : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B))
      (h0 : ∀ t, t ∉ w → u t z * v t z' + u t z' * v t z = 0) :
      (z.1 * z'.2 + z'.1 * z.2).1 ∈ Cw := by
    rw [hS]
    exact sum_smul_mem_span_of_zero w (fun t => (c t).1) _ h0
  have hρW (e : (Matrix (Fin (d + 1)) (Fin (d + 1)) D)) (he : e ∈ Cw) : ρ e ∈ W := by
    have hm := Submodule.mem_map_of_mem (f := ρ) he
    rw [Submodule.map_span, ← Set.image_comp] at hm
    refine Submodule.span_mono ?_ hm
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨⟨t, ht⟩, rfl⟩
  have hzeroW (e : (Matrix (Fin (d + 1)) (Fin (d + 1)) D)) (he : e ∈ Cw) (hρ : ρ e = 0) : e = 0 := by
    have he' : e ∈ Submodule.span F (Set.range fun i : w => (c i).1) := by
      have hwr : (fun t => (c t).1) '' (w : Set (Fin r)) = Set.range fun i : w => (c i).1 := by
        ext
        aesop
      rw [← hwr]
      exact he
    obtain ⟨k, hk⟩ := (Submodule.mem_span_range_iff_exists_fun F).mp he'
    have hz : ∑ i, k i • vv i = 0 := by
      rw [← hρ, ← hk, map_sum]
      simp only [map_smul, vv]
    have hk0 := Fintype.linearIndependent_iff.mp hwlin k hz
    rw [← hk]
    exact sum_eq_zero fun i _ => by rw [hk0 i, zero_smul]
  let Λ : Submodule F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) :=
    { carrier := {y | ∀ x : (Matrix (Fin (d + 1)) (Fin (d + 1)) D), ρ (x * y) ∈ W}
      add_mem' := fun ha hb x => by rw [mul_add, map_add]; exact W.add_mem (ha x) (hb x)
      zero_mem' := fun x => by rw [mul_zero, map_zero]; exact W.zero_mem
      smul_mem' := fun a y hy x => by
        rw [mul_smul_comm, map_smul]
        exact W.smul_mem a (hy x) }
  have hΛmul (x y : (Matrix (Fin (d + 1)) (Fin (d + 1)) D)) (hy : y ∈ Λ) : x * y ∈ Λ := fun x' => by
    rw [← mul_assoc]
    exact hy (x' * x)
  have hΛ (a : (Matrix (Fin (d + 1)) (Fin (d + 1)) D)) (h : ∀ y, a * y ∈ Λ) : a = 0 :=
    eq_zero_of_topRow_mul_mul_mem W hW a fun x y => by rw [mul_assoc]; exact h y x
  have hΛV (g : (Matrix (Fin (d + 1)) (Fin (d + 1)) D)) (hg : g ∈ Λ) (h : ∀ a : (Matrix (Fin (d + 1)) (Fin (d + 1)) D), ρ a = 0 → a * g = 0) : g = 0 := by
    by_cases hd : d = 0
    · exact topRow_condition_eq_zero_of_dimension_one hd W hW g hg
    · exact eq_zero_of_mul_eq_zero_on_topRow_ker hd g h
  let Φ : (Matrix (Fin (d + 1)) (Fin (d + 1)) D) × (Matrix (Fin (d + 1)) (Fin (d + 1)) D) →ₗ[F] ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) :=
    LinearMap.prodMap (LinearMap.inl F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) B) (LinearMap.inl F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) B)
  have hΦinj : Function.Injective Φ := by
    intro p p' hp
    have h1 := congrArg (fun z : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) => z.1.1) hp
    have h2 := congrArg (fun z : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) => z.2.1) hp
    exact Prod.ext h1 h2
  let Vρ := LinearMap.ker ρ
  have memJ (p q : Submodule F (Matrix (Fin (d + 1)) (Fin (d + 1)) D)) (z : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) :
      z ∈ (p.prod q).map Φ ↔ ∃ a ∈ p, ∃ b ∈ q, z = ((a, 0), (b, 0)) := by
    constructor
    · rintro ⟨⟨a, b⟩, hab, rfl⟩
      exact ⟨a, (Submodule.mem_prod.mp hab).1, b, (Submodule.mem_prod.mp hab).2, rfl⟩
    · rintro ⟨a, ha, b, hb, rfl⟩
      exact ⟨(a, b), Submodule.mem_prod.mpr ⟨ha, hb⟩, rfl⟩
  let JT := ((⊥ : Submodule F (Matrix (Fin (d + 1)) (Fin (d + 1)) D)).prod Λ).map Φ
  let JA := (Vρ.prod Λ).map Φ
  let JE := (Vρ.prod ⊤).map Φ
  have hTA : JT ≤ JA := Submodule.map_mono (Submodule.prod_mono bot_le le_rfl)
  have hAE : JA ≤ JE := Submodule.map_mono (Submodule.prod_mono le_rfl le_top)
  have hkillterm (Ks : Finset (Fin r)) (Ls : Submodule F (((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)))
      (hk : ∀ t ∈ Ks, (∀ y ∈ Ls, u t y = 0) ∨ (∀ y ∈ Ls, v t y = 0))
      (z z' : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) (hz : z ∈ Ls) (hz' : z' ∈ Ls) (t : Fin r) (ht : t ∈ Ks) :
      u t z * v t z' + u t z' * v t z = 0 := by
    rcases hk t ht with h0 | h0
    · rw [h0 z hz, h0 z' hz', zero_mul, zero_mul, add_zero]
    · rw [h0 z hz, h0 z' hz', mul_zero, mul_zero, add_zero]
  have hstuckterm (t : Fin r) (z z' : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) (h : u t z = 0 ∧ v t z = 0) :
      u t z * v t z' + u t z' * v t z = 0 := by
    rw [h.1, h.2, zero_mul, mul_zero, add_zero]
  -- first stage: the left ideal `Λ` in the second input
  obtain ⟨LT, KT, -, hKT, killT, supT, dimT, stuckT⟩ := exists_kill u v wᶜ JT ⊤
  rw [top_inf_eq] at supT
  have botT : LT ⊓ JT = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    obtain ⟨hzL, hzJ⟩ := Submodule.mem_inf.mp hz
    obtain ⟨a, ha, g, hg, rfl⟩ := (memJ ⊥ Λ z).mp hzJ
    rw [Submodule.mem_bot] at ha
    subst ha
    suffices hg0 : g = 0 by rw [hg0]; rfl
    refine hΛV g hg fun a' ha' => ?_
    have hm : (((a', 0), (0, 0)) : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) ∈ LT ⊔ JT := by
      rw [supT]; exact Submodule.mem_top
    obtain ⟨l, hl, j, hj, hlj⟩ := Submodule.mem_sup.mp hm
    obtain ⟨a'', ha'', g'', -, rfl⟩ := (memJ ⊥ Λ j).mp hj
    rw [Submodule.mem_bot] at ha''
    subst ha''
    have hl' : l = ((a', 0), (-g'', 0)) := by
      rw [eq_sub_of_add_eq hlj]
      simp only [Prod.mk_sub_mk, sub_zero, zero_sub]
    have hmem := hmemw ((0, 0), (g, 0)) l fun t ht => by
      by_cases htK : t ∈ KT
      · exact hkillterm KT LT killT _ _ hzL hl t htK
      · exact hstuckterm t _ _ (stuckT t (mem_compl.mpr ht) htK _ hz)
    rw [hl'] at hmem
    change 0 * -g'' + a' * g ∈ Cw at hmem
    rw [zero_mul, zero_add] at hmem
    exact hzeroW _ hmem (topRow_mul_zero a' g ha')
  -- second stage: the first input in `Vρ`
  obtain ⟨LA, KA, hLA, hKA, killA, supA, dimA, stuckA⟩ := exists_kill u v (w ∪ KT)ᶜ JA LT
  have botA : LA ⊓ JA = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    obtain ⟨hzL, hzJ⟩ := Submodule.mem_inf.mp hz
    have hzLT := hLA hzL
    obtain ⟨a, ha, g, hg, rfl⟩ := (memJ Vρ Λ z).mp hzJ
    have ha0 : a = 0 := by
      refine hΛ a fun y => ?_
      have hm : (((0, 0), (y, 0)) : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) ∈ LT ⊔ JT := by
        rw [supT]; exact Submodule.mem_top
      obtain ⟨lT, hlT, jT, hjT, h1⟩ := Submodule.mem_sup.mp hm
      have hlT' : lT ∈ LA ⊔ (LT ⊓ JA) := by rw [supA]; exact hlT
      obtain ⟨lA, hlA, m, hm', h2⟩ := Submodule.mem_sup.mp hlT'
      have hsum : m + jT ∈ JA := JA.add_mem (Submodule.mem_inf.mp hm').2 (hTA hjT)
      obtain ⟨a'', ha'', g'', hg'', hag⟩ := (memJ Vρ Λ _).mp hsum
      have hlA' : lA = ((-a'', 0), (y - g'', 0)) := by
        have he : lA = ((0, 0), (y, 0)) - (m + jT) := by
          rw [← h1, ← h2]
          abel
        rw [he, hag]
        simp only [Prod.mk_sub_mk, zero_sub, sub_zero]
      have hmem := hmemw ((a, 0), (g, 0)) lA fun t ht => by
        by_cases htT : t ∈ KT
        · exact hkillterm KT LT killT _ _ hzLT (hLA hlA) t htT
        · by_cases htA : t ∈ KA
          · exact hkillterm KA LA killA _ _ hzL hlA t htA
          · exact hstuckterm t _ _ (stuckA t (mem_compl.mpr fun h =>
              (mem_union.mp h).elim ht htT) htA _ hz)
      rw [hlA'] at hmem
      change a * (y - g'') + -a'' * g ∈ Cw at hmem
      have hρa : ρ a = 0 := LinearMap.mem_ker.mp ha
      have hρa'' : ρ (-a'') = 0 := by rw [map_neg, LinearMap.mem_ker.mp ha'', neg_zero]
      have he0 := hzeroW _ hmem (by
        rw [map_add, topRow_mul_zero _ _ hρa, topRow_mul_zero _ _ hρa'', add_zero])
      have hy1 : a * (y - g'') = a'' * g := by
        rw [← sub_eq_zero, ← he0]
        noncomm_ring
      have hy2 : a * y = a * (y - g'') + a * g'' := by noncomm_ring
      rw [hy2, hy1]
      exact Λ.add_mem (hΛmul a'' g hg) (hΛmul a g'' hg'')
    subst ha0
    have hz' : (((0 : (Matrix (Fin (d + 1)) (Fin (d + 1)) D)), (0 : B)), ((g, 0) : (Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) ∈ LT ⊓ JT :=
      Submodule.mem_inf.mpr ⟨hzLT, (memJ ⊥ Λ _).mpr ⟨0, Submodule.zero_mem _, g, hg, rfl⟩⟩
    rw [botT, Submodule.mem_bot] at hz'
    exact hz'
  -- third stage: everything else of the two matrix inputs
  obtain ⟨LB, KB, hLB, hKB, killB, supB, dimB, stuckB⟩ :=
    exists_kill u v (w ∪ KT ∪ KA)ᶜ JE LA
  have supE : LB ⊔ JE = ⊤ := by
    apply eq_top_iff.mpr
    calc (⊤ : Submodule F (((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B))) = LT ⊔ JT := supT.symm
      _ ≤ LB ⊔ JE := by
        refine sup_le ?_ ((hTA.trans hAE).trans le_sup_right)
        rw [← supA]
        refine sup_le ?_ (inf_le_right.trans (hAE.trans le_sup_right))
        rw [← supB]
        exact sup_le le_sup_left (inf_le_right.trans le_sup_right)
  have botB : LB ⊓ JE = ⊥ := by
    rw [eq_bot_iff]
    intro z hz
    rw [Submodule.mem_bot]
    obtain ⟨hzL, hzJ⟩ := Submodule.mem_inf.mp hz
    have hzLA := hLB hzL
    have hzLT := hLA hzLA
    obtain ⟨a, ha, g, -, rfl⟩ := (memJ Vρ ⊤ z).mp hzJ
    have hg : g ∈ Λ := by
      intro x
      have hm : (((x, 0), (0, 0)) : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) ∈ LB ⊔ JE := by
        rw [supE]; exact Submodule.mem_top
      obtain ⟨l, hl, j, hj, hlj⟩ := Submodule.mem_sup.mp hm
      obtain ⟨aj, haj, sj, -, rfl⟩ := (memJ Vρ ⊤ j).mp hj
      have hl' : l = ((x - aj, 0), (-sj, 0)) := by
        rw [eq_sub_of_add_eq hlj]
        simp only [Prod.mk_sub_mk, sub_zero, zero_sub]
      have hmem := hmemw ((a, 0), (g, 0)) l fun t ht => by
        by_cases htT : t ∈ KT
        · exact hkillterm KT LT killT _ _ hzLT (hLA (hLB hl)) t htT
        · by_cases htA : t ∈ KA
          · exact hkillterm KA LA killA _ _ hzLA (hLB hl) t htA
          · by_cases htB : t ∈ KB
            · exact hkillterm KB LB killB _ _ hzL hl t htB
            · exact hstuckterm t _ _ (stuckB t (mem_compl.mpr fun h =>
                (mem_union.mp h).elim (fun h' => (mem_union.mp h').elim ht htT) htA) htB _ hz)
      rw [hl'] at hmem
      change a * -sj + (x - aj) * g ∈ Cw at hmem
      have h1 := hρW _ hmem
      have h2 : ρ (a * -sj + (x - aj) * g) = ρ (x * g) := by
        rw [map_add, topRow_mul_zero _ _ (LinearMap.mem_ker.mp ha), zero_add, sub_mul, map_sub,
          topRow_mul_zero _ _ (LinearMap.mem_ker.mp haj), sub_zero]
      rw [h2] at h1
      exact h1
    have hz' : (((a, 0), (g, 0)) : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) ∈ LA ⊓ JA :=
      Submodule.mem_inf.mpr ⟨hzLA, (memJ Vρ Λ _).mpr ⟨a, ha, g, hg, rfl⟩⟩
    rw [botA, Submodule.mem_bot] at hz'
    exact hz'
  -- counting
  have hVρ : finrank F Vρ + finrank F U = finrank F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) := by
    have hdim := ρ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr topRow_surjective, finrank_top] at hdim
    change finrank F U + finrank F Vρ = finrank F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) at hdim
    omega
  have hJE : finrank F JE = finrank F Vρ + finrank F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) := by
    rw [← (Submodule.equivMapOfInjective Φ hΦinj _).finrank_eq,
      (Submodule.prodEquiv Vρ ⊤).finrank_eq, Module.finrank_prod, finrank_top]
  have hU : 0 < finrank F U := Module.finrank_pos
  have hcount : KT.card + KA.card + KB.card = finrank F JE := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq LB JE
    rw [supE, botB, finrank_bot, finrank_top] at h
    rw [finrank_top] at dimT
    omega
  have hd1 : Disjoint w KT := disjoint_left.mpr fun _ hi hj => (mem_compl.mp (hKT hj)) hi
  have hd2 : Disjoint (w ∪ KT) KA :=
    disjoint_left.mpr fun _ hi hj => (mem_compl.mp (hKA hj)) hi
  have hd3 : Disjoint (w ∪ KT ∪ KA) KB :=
    disjoint_left.mpr fun _ hi hj => (mem_compl.mp (hKB hj)) hi
  have hKcard : (w ∪ KT ∪ KA ∪ KB).card = w.card + KT.card + KA.card + KB.card := by
    rw [card_union_of_disjoint hd3, card_union_of_disjoint hd2, card_union_of_disjoint hd1]
  -- the final substitution
  obtain ⟨σ', hσ'⟩ := exists_retraction_of_sup_eq_top LB JE supE
  let ιB : B × B →ₗ[F] ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) :=
    LinearMap.prodMap (LinearMap.inr F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) B) (LinearMap.inr F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) B)
  let σ := σ'.comp ιB
  obtain ⟨eW, heW⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  let q : U →ₗ[F] B := (bW.constr F fun i : w => (c i).2).comp eW
  let π : (Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B →ₗ[F] B := LinearMap.snd F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) B - q.comp (ρ.comp (LinearMap.fst F (Matrix (Fin (d + 1)) (Fin (d + 1)) D) B))
  have hwkill (i : w) : π (c i) = 0 := by
    have he : eW (vv i) = bW i := by
      rw [← show (bW i : U) = vv i from Basis.coe_span_apply hwlin i]
      exact LinearMap.congr_fun heW (bW i)
    change (c i).2 - (bW.constr F fun j : w => (c j).2) (eW (vv i)) = 0
    rw [he, Basis.constr_basis, sub_self]
  have hσL (z : B × B) : σ z ∈ LB := (hσ' (ιB z)).1
  refine ⟨r - (w ∪ KT ∪ KA ∪ KB).card,
    QuadraticAlgorithmWithin.of_kill hc σ π (fun x y => ?_) (w ∪ KT ∪ KA ∪ KB) (fun t ht => ?_), ?_⟩
  · obtain ⟨-, hJm⟩ := hσ' (ιB (x, y))
    obtain ⟨a, ha, g, -, hdec⟩ := (memJ Vρ ⊤ _).mp hJm
    have hσxy : σ (x, y) = ((-a, x), (-g, y)) := by
      have he : σ' (ιB (x, y)) = ιB (x, y) - ((a, 0), (g, 0)) := by
        rw [← hdec]
        abel
      change σ' (ιB (x, y)) = _
      rw [he]
      change (((0, x), (0, y)) : ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B) × ((Matrix (Fin (d + 1)) (Fin (d + 1)) D) × B)) - ((a, 0), (g, 0)) = _
      simp only [Prod.mk_sub_mk, zero_sub, sub_zero]
    rw [hσxy]
    simp only [LinearMap.mul_apply']
    change x * y = x * y - q (ρ (-a * -g))
    rw [topRow_mul_zero _ _ (by rw [map_neg, LinearMap.mem_ker.mp ha, neg_zero]), map_zero,
      sub_zero]
  · rcases mem_union.mp ht with ht | htB
    · rcases mem_union.mp ht with ht | htA
      · rcases mem_union.mp ht with htw | htT
        · exact Or.inr (Or.inr (hwkill ⟨t, htw⟩))
        · rcases killT t htT with h0 | h0
          · exact Or.inl fun z => h0 _ (hLA (hLB (hσL z)))
          · exact Or.inr (Or.inl fun z => h0 _ (hLA (hLB (hσL z))))
      · rcases killA t htA with h0 | h0
        · exact Or.inl fun z => h0 _ (hLB (hσL z))
        · exact Or.inr (Or.inl fun z => h0 _ (hLB (hσL z)))
    · rcases killB t htB with h0 | h0
      · exact Or.inl fun z => h0 _ (hσL z)
      · exact Or.inr (Or.inl fun z => h0 _ (hσL z))
  · have h1 := card_le_univ (w ∪ KT ∪ KA ∪ KB)
    rw [Fintype.card_fin] at h1
    omega

end Matrix

/-! ### The Alder–Strassen bound -/

section AlderStrassen


variable (F : Type*) [Field F]

private def piFinSuccAlgEquiv {n : ℕ} (A : Fin (n + 1) → Type u) [∀ i, Ring (A i)]
    [∀ i, Algebra F (A i)] : (∀ i, A i) ≃ₐ[F] A 0 × (∀ i : Fin n, A i.succ) where
  toFun x := (x 0, Fin.tail x)
  invFun x := Fin.cons x.1 x.2
  left_inv x := Fin.cons_self_tail x
  right_inv x := Prod.ext (Fin.cons_zero x.1 x.2) (Fin.tail_cons x.1 x.2)
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- A simple factor `A` of `A × B` removes `2 dim A - 1` products of a quadratic algorithm for
the multiplication. -/
theorem QuadraticAlgorithmWithin.prod_simple (B : Type*) [Ring B] [Algebra F B]
    [Module.Finite F B] {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [IsSimpleRing A]
    {r : ℕ} (h : QuadraticAlgorithmWithin (LinearMap.mul F (A × B)) r) :
    ∃ r', QuadraticAlgorithmWithin (LinearMap.mul F B) r' ∧ r' + (2 * finrank F A - 1) ≤ r := by
  have : IsArtinianRing A := isArtinian_of_tower F (inferInstance : IsArtinian F A)
  obtain ⟨n, hn, D, _, _, _, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite F A
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.out
  rw [e.toLinearEquiv.finrank_eq]
  exact matrix_factor_quadratic k B (h.congr_mul (e.prodCongr AlgEquiv.refl))

/-- The contributions of finitely many simple factors add up in every quadratic algorithm for
the multiplication of their product. -/
theorem QuadraticAlgorithmWithin.sum_simple_le {n : ℕ} (A : Fin n → Type u) [∀ i, Ring (A i)]
    [∀ i, Algebra F (A i)] [∀ i, Module.Finite F (A i)] [∀ i, IsSimpleRing (A i)] {r : ℕ}
    (h : QuadraticAlgorithmWithin (LinearMap.mul F (∀ i, A i)) r) :
    (∑ i, (2 * finrank F (A i) - 1)) ≤ r := by
  induction n generalizing r with
  | zero => simp
  | succ n ih =>
    obtain ⟨r', hr', hle⟩ := QuadraticAlgorithmWithin.prod_simple F (∀ i : Fin n, A i.succ)
      (h.congr_mul (piFinSuccAlgEquiv F A))
    have h' := ih (fun i => A i.succ) hr'
    rw [Fin.sum_univ_succ]
    omega

private theorem alderStrassen_of_semisimple (A : Type u) [Ring A] [Algebra F A]
    [Module.Finite F A] [IsSemisimpleRing A] {r : ℕ}
    (h : QuadraticAlgorithmWithin (LinearMap.mul F A) r) :
    2 * finrank F A - Nat.card (MaximalTwoSidedIdeal A) ≤ r := by
  classical
  obtain ⟨n, D, d, _, _, _, hd, ⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite F A
  let S (i : Fin n) := Matrix (Fin (d i)) (Fin (d i)) (D i)
  let dimNonzero (i : Fin n) : NeZero (d i) := hd i
  let E := e.toRingEquiv.mapTwoSidedIdeal
  let eq := E.toEquiv.subtypeEquiv (fun I => (E.isCoatom_iff I).symm)
  let equiv := (maximalTwoSidedIdealPiEquiv S).trans eq.symm
  have hn : Nat.card (MaximalTwoSidedIdeal A) = n := by
    rw [← Nat.card_congr equiv, Nat.card_fin]
  rw [hn, e.toLinearEquiv.finrank_eq, Module.finrank_pi_fintype]
  have hp (i : Fin n) : 1 ≤ 2 * finrank F (S i) := by
    have h := Module.finrank_pos (R := F) (M := S i)
    omega
  have hs := QuadraticAlgorithmWithin.sum_simple_le F S (h.congr_mul e)
  rw [Finset.sum_tsub_distrib univ (fun i _ => hp i), ← Finset.mul_sum] at hs
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] using hs

variable (A : Type u) [Ring A] [Algebra F A] [Module.Finite F A]

/-- The Alder–Strassen bound for quadratic algorithms: every quadratic algorithm for the
multiplication of `A` uses at least `2 dim A - t` products, where `t` is the number of maximal
two-sided ideals. -/
theorem QuadraticAlgorithmWithin.alderStrassen {r : ℕ}
    (h : QuadraticAlgorithmWithin (LinearMap.mul F A) r) :
    2 * finrank F A - Nat.card (MaximalTwoSidedIdeal A) ≤ r := by
  have : IsArtinianRing A := isArtinian_of_tower F (inferInstance : IsArtinian F A)
  let I := Ring.jacobson A
  have hI : IsNilpotent I := IsSemiprimaryRing.isNilpotent
  let e := maximalTwoSidedIdealQuotientEquiv I hI
  obtain ⟨r', hr', hle⟩ := h.quotient_of_isNilpotent I hI
  have hq := alderStrassen_of_semisimple F (A ⧸ I) hr'
  have he := Nat.card_congr e
  have hdim := (I.restrictScalars F).finrank_quotient_add_finrank
  change finrank F (A ⧸ I) + finrank F (I.restrictScalars F) = finrank F A at hdim
  omega

/-- The Alder–Strassen bound for the number of products of quadratic algorithms. -/
theorem quadraticComplexity_alderStrassen :
    2 * finrank F A - Nat.card (MaximalTwoSidedIdeal A) ≤
      quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) :=
  le_quadraticComplexity_of_forall _ fun _ h => QuadraticAlgorithmWithin.alderStrassen F A h

/-- The Alder–Strassen bound for the number of products of straight-line programs. -/
theorem multiplicativeComplexity_alderStrassen :
    2 * finrank F A - Nat.card (MaximalTwoSidedIdeal A) ≤
      multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) :=
  le_multiplicativeComplexity_of_forall _ fun _ h => QuadraticAlgorithmWithin.alderStrassen F A h

/-- A finite-dimensional simple algebra needs at least twice its dimension minus one products in
a quadratic algorithm. -/
theorem quadraticComplexity_alderStrassen_simple [IsSimpleRing A] :
    2 * finrank F A - 1 ≤ quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  simpa only [natCard_maximalTwoSidedIdeal_simple] using quadraticComplexity_alderStrassen F A

/-- A finite-dimensional simple algebra needs at least twice its dimension minus one products in
a straight-line program. -/
theorem multiplicativeComplexity_alderStrassen_simple [IsSimpleRing A] :
    2 * finrank F A - 1 ≤ multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  simpa only [natCard_maximalTwoSidedIdeal_simple] using multiplicativeComplexity_alderStrassen F A

/-- An algebra with exactly one maximal two-sided ideal needs at least twice its dimension minus
one products in a quadratic algorithm. -/
theorem quadraticComplexity_alderStrassen_of_natCard_eq_one
    (h : Nat.card (MaximalTwoSidedIdeal A) = 1) :
    2 * finrank F A - 1 ≤ quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  simpa only [h] using quadraticComplexity_alderStrassen F A

/-- An algebra with exactly one maximal two-sided ideal needs at least twice its dimension minus
one products in a straight-line program. -/
theorem multiplicativeComplexity_alderStrassen_of_natCard_eq_one
    (h : Nat.card (MaximalTwoSidedIdeal A) = 1) :
    2 * finrank F A - 1 ≤ multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  simpa only [h] using multiplicativeComplexity_alderStrassen F A

/-- A finite-dimensional local algebra, commutative or not, needs at least twice its dimension
minus one products in a quadratic algorithm. -/
theorem quadraticComplexity_alderStrassen_local [IsLocalRing A] :
    2 * finrank F A - 1 ≤ quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  have : IsArtinianRing A := isArtinian_of_tower F (inferInstance : IsArtinian F A)
  exact quadraticComplexity_alderStrassen_of_natCard_eq_one F A
    (natCard_maximalTwoSidedIdeal_of_isLocalRing A)

/-- A finite-dimensional local algebra, commutative or not, needs at least twice its dimension
minus one products in a straight-line program. -/
theorem multiplicativeComplexity_alderStrassen_local [IsLocalRing A] :
    2 * finrank F A - 1 ≤ multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  have : IsArtinianRing A := isArtinian_of_tower F (inferInstance : IsArtinian F A)
  exact multiplicativeComplexity_alderStrassen_of_natCard_eq_one F A
    (natCard_maximalTwoSidedIdeal_of_isLocalRing A)

/-- The contributions of finitely many simple factors add up for quadratic algorithms. -/
theorem sum_simple_le_quadraticComplexity {n : ℕ} (A : Fin n → Type u) [∀ i, Ring (A i)]
    [∀ i, Algebra F (A i)] [∀ i, Module.Finite F (A i)] [∀ i, IsSimpleRing (A i)] :
    (∑ i, (2 * finrank F (A i) - 1)) ≤
      quadraticComplexity (bilinearPolynomials (LinearMap.mul F (∀ i, A i))) :=
  le_quadraticComplexity_of_forall _ fun _ h => QuadraticAlgorithmWithin.sum_simple_le F A h

/-- The contributions of finitely many simple factors add up for straight-line programs. -/
theorem sum_simple_le_multiplicativeComplexity {n : ℕ} (A : Fin n → Type u) [∀ i, Ring (A i)]
    [∀ i, Algebra F (A i)] [∀ i, Module.Finite F (A i)] [∀ i, IsSimpleRing (A i)] :
    (∑ i, (2 * finrank F (A i) - 1)) ≤
      multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F (∀ i, A i))) :=
  le_multiplicativeComplexity_of_forall _ fun _ h => QuadraticAlgorithmWithin.sum_simple_le F A h

/-- The quadratic algorithm with the fewest products for the coordinate polynomials, as a quadratic
algorithm for the map. -/
private theorem quadraticAlgorithmWithin_quadraticComplexity {M N P : Type*} [AddCommGroup M]
    [Module F M] [AddCommGroup N] [Module F N] [AddCommGroup P] [Module F P] [Module.Finite F M]
    [Module.Finite F N] [Module.Finite F P] (f : M →ₗ[F] N →ₗ[F] P) :
    QuadraticAlgorithmWithin f (quadraticComplexity (bilinearPolynomials f)) :=
  quadraticAlgorithmWithin_of_bilinearPolynomials f
    (Nat.sInf_mem (exists_quadraticWithin_bilinearPolynomials f))

/-- A simple factor contributes at least twice its dimension minus one products to a quadratic
algorithm for a product. -/
theorem quadraticComplexity_prod_simple_add_le (B : Type*) [Ring B] [Algebra F B]
    [Module.Finite F B] {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [IsSimpleRing A] :
    quadraticComplexity (bilinearPolynomials (LinearMap.mul F B)) + (2 * finrank F A - 1) ≤
      quadraticComplexity (bilinearPolynomials (LinearMap.mul F (A × B))) := by
  obtain ⟨r', hr', hle⟩ :=
    (quadraticAlgorithmWithin_quadraticComplexity F (LinearMap.mul F (A × B))).prod_simple F B
  have h := quadraticComplexity_bilinearPolynomials_le_of_quadraticAlgorithmWithin _ hr'
  omega

/-- A simple factor contributes at least twice its dimension minus one products to a straight-line
program for a product. -/
theorem multiplicativeComplexity_prod_simple_add_le (B : Type*) [Ring B] [Algebra F B]
    [Module.Finite F B] {A : Type*} [Ring A] [Algebra F A] [Module.Finite F A] [IsSimpleRing A] :
    multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F B)) + (2 * finrank F A - 1) ≤
      multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F (A × B))) := by
  rw [multiplicativeComplexity_bilinearPolynomials_eq_quadraticComplexity,
    multiplicativeComplexity_bilinearPolynomials_eq_quadraticComplexity]
  exact quadraticComplexity_prod_simple_add_le F B

/-- Passing to the quotient by a nilpotent two-sided ideal `I` removes at least `2 dim I` products of
a quadratic algorithm. -/
theorem quadraticComplexity_quotient_add_two_finrank_le (I : Ideal A) [I.IsTwoSided]
    (hI : IsNilpotent I) :
    quadraticComplexity (bilinearPolynomials (LinearMap.mul F (A ⧸ I))) +
        2 * finrank F (I.restrictScalars F) ≤
      quadraticComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  obtain ⟨r', hr', hle⟩ :=
    (quadraticAlgorithmWithin_quadraticComplexity F (LinearMap.mul F A)).quotient_of_isNilpotent I hI
  have h := quadraticComplexity_bilinearPolynomials_le_of_quadraticAlgorithmWithin _ hr'
  omega

/-- Passing to the quotient by a nilpotent two-sided ideal `I` removes at least `2 dim I` products of
a straight-line program. -/
theorem multiplicativeComplexity_quotient_add_two_finrank_le (I : Ideal A) [I.IsTwoSided]
    (hI : IsNilpotent I) :
    multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F (A ⧸ I))) +
        2 * finrank F (I.restrictScalars F) ≤
      multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F A)) := by
  rw [multiplicativeComplexity_bilinearPolynomials_eq_quadraticComplexity,
    multiplicativeComplexity_bilinearPolynomials_eq_quadraticComplexity]
  exact quadraticComplexity_quotient_add_two_finrank_le F A I hI

end AlderStrassen

end L3


/-! Applying a ring homomorphism to the coefficients of a tensor does not raise the number of
products of quadratic algorithms or of straight-line programs for its coordinate polynomials, so
a field extension does not raise them.

Over an algebraically closed field the traces of the matrix blocks of `A / J(A)` are independent
linear forms that vanish on commutators, so an algebra spanned by `s` elements together with the
commutators `x y - y x` has at most `s` maximal two-sided ideals. In the group algebra of a finite
group `G` the difference `e_g - e_{h g h⁻¹}` is a commutator, so it has at most `k(G)` maximal
two-sided ideals, where `k(G)` is the number of conjugacy classes. With the Alder–Strassen bound
over an algebraic closure, over every field the multiplication of the group algebra of `G` needs
at least `2 |G| - k(G)` products. -/

section L3
open OpenTanuki

open Finset Module MvPolynomial StraightLine


/-! ### Changing the coefficients -/

section Map

variable {R S : Type*} [CommRing R] [CommRing S] {m n k r : ℕ}

/-- The coordinate polynomials of a tensor with mapped coefficients are the mapped coordinate
polynomials. -/
theorem Tensor.bilinearPolynomial_map (φ : R →+* S) (T : Tensor m n k R) (o : Fin k) :
    Tensor.bilinearPolynomial (fun i j o => φ (T i j o) : Tensor m n k S) o =
      MvPolynomial.map φ (T.bilinearPolynomial o) := by
  simp only [Tensor.bilinearPolynomial_eq_sum, map_sum, map_mul, smul_eq_C_mul, map_C, map_X]

/-- A quadratic algorithm stays a quadratic algorithm after mapping its coefficients. -/
theorem Tensor.quadraticWithin_map (φ : R →+* S) {T : Tensor m n k R}
    (h : QuadraticWithin T.bilinearPolynomial r) :
    QuadraticWithin (Tensor.bilinearPolynomial (fun i j o => φ (T i j o) : Tensor m n k S)) r := by
  obtain ⟨a, b, ha, hb, hspan⟩ := h
  refine ⟨fun t => MvPolynomial.map φ (a t), fun t => MvPolynomial.map φ (b t),
    fun t => (ha t).map φ, fun t => (hb t).map φ, fun o => ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun R).mp (hspan o)
  rw [Tensor.bilinearPolynomial_map, ← hc, map_sum]
  refine Submodule.sum_mem _ fun t _ => ?_
  rw [smul_eq_C_mul, map_mul, map_mul, map_C, ← smul_eq_C_mul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

/-- Mapping the coefficients does not raise the number of products of a quadratic algorithm. -/
theorem Tensor.quadraticComplexity_map_le (φ : R →+* S) (T : Tensor m n k R) :
    quadraticComplexity (Tensor.bilinearPolynomial (fun i j o => φ (T i j o) : Tensor m n k S)) ≤
      quadraticComplexity T.bilinearPolynomial :=
  quadraticComplexity_le
    (Tensor.quadraticWithin_map φ (Nat.sInf_mem T.exists_quadraticWithin_bilinearPolynomial))

/-- Mapping the coefficients does not raise the number of products of a straight-line program. -/
theorem Tensor.multiplicativeComplexity_map_le (φ : R →+* S) (T : Tensor m n k R) :
    multiplicativeComplexity
        (Tensor.bilinearPolynomial (fun i j o => φ (T i j o) : Tensor m n k S)) ≤
      multiplicativeComplexity T.bilinearPolynomial := by
  rw [Tensor.multiplicativeComplexity_eq_quadraticComplexity,
    Tensor.multiplicativeComplexity_eq_quadraticComplexity]
  exact Tensor.quadraticComplexity_map_le φ T

end Map

/-! ### Maximal two-sided ideals and commutators -/

section Ideals

/-- Over an algebraically closed field `K`, a finite-dimensional algebra spanned by finitely many
elements `s i` together with the commutators has at most as many maximal two-sided ideals as
there are elements `s i`. -/
theorem card_maximalTwoSidedIdeal_le_of_span (K : Type*) [Field K] [IsAlgClosed K] (A : Type u)
    [Ring A] [Algebra K A] [FiniteDimensional K A] {ι : Type*} [Fintype ι] (s : ι → A)
    (hs : Submodule.span K (Set.range s) ⊔
      Submodule.span K {z : A | ∃ x y : A, z = x * y - y * x} = ⊤) :
    Nat.card (MaximalTwoSidedIdeal A) ≤ Fintype.card ι := by
  classical
  have : IsArtinianRing A := isArtinian_of_tower K (inferInstance : IsArtinian K A)
  let I := Ring.jacobson A
  have hI : IsNilpotent I := IsSemiprimaryRing.isNilpotent
  obtain ⟨n, d, hd, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K (A ⧸ I)
  have hn : Nat.card (MaximalTwoSidedIdeal A) = n := by
    let E := e.toRingEquiv.mapTwoSidedIdeal
    let eq := E.toEquiv.subtypeEquiv (fun J => (E.isCoatom_iff J).symm)
    let equiv := (maximalTwoSidedIdealPiEquiv
      (fun i => Matrix (Fin (d i)) (Fin (d i)) K)).trans eq.symm
    rw [← Nat.card_congr (maximalTwoSidedIdealQuotientEquiv I hI), ← Nat.card_congr equiv,
      Nat.card_fin]
  let π : A →ₐ[K] (∀ i, Matrix (Fin (d i)) (Fin (d i)) K) :=
    e.toAlgHom.comp (Ideal.Quotient.mkₐ K I)
  have hπ : Function.Surjective π := e.surjective.comp (Ideal.Quotient.mkₐ_surjective K I)
  let L : A →ₗ[K] (Fin n → K) := LinearMap.pi fun i =>
    (Matrix.traceLinearMap (Fin (d i)) K K) ∘ₗ (LinearMap.proj i) ∘ₗ π.toLinearMap
  have hL : ∀ a i, L a i = Matrix.trace (π a i) := fun _ _ => rfl
  have hcomm : Submodule.span K {z : A | ∃ x y : A, z = x * y - y * x} ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro z ⟨x, y, rfl⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker]
    funext i
    rw [hL, map_sub, map_mul, map_mul, Pi.sub_apply, Pi.mul_apply, Pi.mul_apply, Matrix.trace_sub,
      Matrix.trace_mul_comm, sub_self, Pi.zero_apply]
  have hsurj : Function.Surjective L := by
    intro v
    obtain ⟨a, ha⟩ := hπ (fun i => Matrix.single (⟨0, Nat.pos_of_ne_zero (hd i).out⟩ : Fin (d i))
      (⟨0, Nat.pos_of_ne_zero (hd i).out⟩ : Fin (d i)) (v i))
    refine ⟨a, funext fun i => ?_⟩
    rw [hL, ha, Matrix.trace_single_eq_same]
  have htop : (⊤ : Submodule K (Fin n → K)) ≤ Submodule.span K (Set.range (L ∘ s)) := by
    intro v _
    obtain ⟨a, rfl⟩ := hsurj v
    have ha : a ∈ Submodule.span K (Set.range s) ⊔
        Submodule.span K {z : A | ∃ x y : A, z = x * y - y * x} := by
      rw [hs]; exact Submodule.mem_top
    obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp ha
    rw [map_add, LinearMap.mem_ker.mp (hcomm hy), add_zero]
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hx
    rw [map_sum]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hfin := Submodule.finrank_mono htop
  rw [finrank_top, Module.finrank_fin_fun] at hfin
  rw [hn]
  exact hfin.trans (finrank_range_le_card (R := K) (L ∘ s))

/-- Over an algebraically closed field, the group algebra of a finite group `G` has at most
`k(G)` maximal two-sided ideals. -/
theorem l3_card_maximalTwoSidedIdeal_monoidAlgebra_le (K : Type*) [Field K] [IsAlgClosed K]
    (G : Type*) [Group G] [Fintype G] :
    Nat.card (MaximalTwoSidedIdeal (MonoidAlgebra K G)) ≤ Nat.card (ConjClasses G) := by
  classical
  let r : ConjClasses G → G := fun c => (ConjClasses.mk_surjective c).choose
  have hr : ∀ c, ConjClasses.mk (r c) = c := fun c => (ConjClasses.mk_surjective c).choose_spec
  let s : ConjClasses G → MonoidAlgebra K G := fun c => MonoidAlgebra.single (r c) 1
  refine (card_maximalTwoSidedIdeal_le_of_span K (MonoidAlgebra K G) s ?_).trans_eq
    Nat.card_eq_fintype_card.symm
  refine top_unique ?_
  rw [← (MonoidAlgebra.basis G K).span_eq, Submodule.span_le]
  rintro _ ⟨g, rfl⟩
  rw [MonoidAlgebra.basis_apply]
  have hc : IsConj (r (ConjClasses.mk g)) g :=
    ConjClasses.mk_eq_mk_iff_isConj.mp (hr (ConjClasses.mk g))
  obtain ⟨h, hh⟩ := isConj_iff.mp hc
  have hdec : MonoidAlgebra.single g (1 : K) = s (ConjClasses.mk g) +
      (MonoidAlgebra.single (h * r (ConjClasses.mk g)) 1 * MonoidAlgebra.single h⁻¹ 1 -
        MonoidAlgebra.single h⁻¹ 1 * MonoidAlgebra.single (h * r (ConjClasses.mk g)) 1) := by
    simp only [s, MonoidAlgebra.single_mul_single, mul_one, inv_mul_cancel_left, hh]
    abel
  rw [SetLike.mem_coe, hdec]
  exact Submodule.add_mem_sup (Submodule.subset_span ⟨_, rfl⟩) (Submodule.subset_span ⟨_, _, rfl⟩)

end Ideals

/-! ### Group algebras over every field -/

section GroupAlgebra

variable (F K : Type*) [Field F] [Field K] [Algebra F K] (G : Type*) [Group G] [Fintype G]

/-- A field extension does not raise the number of products of a quadratic algorithm for the
multiplication of a group algebra. -/
theorem quadraticComplexity_monoidAlgebra_map_le :
    quadraticComplexity (bilinearPolynomials (LinearMap.mul K (MonoidAlgebra K G))) ≤
      quadraticComplexity (bilinearPolynomials (LinearMap.mul F (MonoidAlgebra F G))) := by
  classical
  let e := Fintype.equivFin G
  rw [quadraticComplexity_bilinearPolynomials_mul ((MonoidAlgebra.basis G K).reindex e),
    quadraticComplexity_bilinearPolynomials_mul ((MonoidAlgebra.basis G F).reindex e),
    structureTensor_monoidAlgebra, structureTensor_monoidAlgebra]
  have h := Tensor.quadraticComplexity_map_le (algebraMap F K)
    (Tensor.groupAlgebra e : Tensor _ _ _ F)
  convert h using 3
  funext i j o
  simp only [Tensor.groupAlgebra, Tensor.twistedGroup]
  split_ifs <;> simp

/-- Over every field, a quadratic algorithm for the multiplication of the group algebra of a
finite group `G` needs at least `2 |G| - k(G)` products. -/
theorem two_mul_card_sub_le_quadraticComplexity_monoidAlgebra :
    2 * Nat.card G - Nat.card (ConjClasses G) ≤
      quadraticComplexity (bilinearPolynomials (LinearMap.mul F (MonoidAlgebra F G))) := by
  have h1 := quadraticComplexity_alderStrassen (AlgebraicClosure F)
    (MonoidAlgebra (AlgebraicClosure F) G)
  have h2 := l3_card_maximalTwoSidedIdeal_monoidAlgebra_le (AlgebraicClosure F) G
  have h3 := quadraticComplexity_monoidAlgebra_map_le F (AlgebraicClosure F) G
  have h4 := finrank_monoidAlgebra (AlgebraicClosure F) G
  omega

/-- Over every field, a straight-line program for the multiplication of the group algebra of a
finite group `G` needs at least `2 |G| - k(G)` products. -/
theorem two_mul_card_sub_le_multiplicativeComplexity_monoidAlgebra :
    2 * Nat.card G - Nat.card (ConjClasses G) ≤
      multiplicativeComplexity (bilinearPolynomials (LinearMap.mul F (MonoidAlgebra F G))) := by
  rw [multiplicativeComplexity_bilinearPolynomials_eq_quadraticComplexity]
  exact two_mul_card_sub_le_quadraticComplexity_monoidAlgebra F G

end GroupAlgebra

end L3


open OpenTanuki StraightLine

section RingTable

variable {d : ℕ}

theorem isAssoc_cast (K : Type*) [Field K] {c : Fin d → Fin d → Fin d → ℤ} (hz : IsAssoc c) :
    IsAssoc (Tensor.structureConstants (R := K) c) := by
  intro i j k l
  have h := congrArg (Int.cast : ℤ → K) (hz i j k l)
  push_cast at h
  simpa [Tensor.structureConstants] using h

theorem isLeftUnit_cast (K : Type*) [Field K] {c : Fin d → Fin d → Fin d → ℤ} {u : Fin d → ℤ}
    (hz : IsLeftUnit c u) : IsLeftUnit (Tensor.structureConstants (R := K) c) fun i => (u i : K) := by
  intro j k
  have h := congrArg (Int.cast : ℤ → K) (hz j k)
  push_cast at h
  simpa [Tensor.structureConstants, apply_ite (Int.cast : ℤ → K)] using h

theorem isRightUnit_cast (K : Type*) [Field K] {c : Fin d → Fin d → Fin d → ℤ} {u : Fin d → ℤ}
    (hz : IsRightUnit c u) : IsRightUnit (Tensor.structureConstants (R := K) c) fun i => (u i : K) := by
  intro j k
  have h := congrArg (Int.cast : ℤ → K) (hz j k)
  push_cast at h
  simpa [Tensor.structureConstants, apply_ite (Int.cast : ℤ → K)] using h

/-- Square-zero elements and commutators have trace zero in every matrix representation, so an
algebra spanned by `v` elements together with square-zero elements and commutators has at most
`v` maximal two-sided ideals. -/
theorem card_max_le_of_sqzero_comm (K : Type*) [Field K] [IsAlgClosed K] (A : Type u) [Ring A]
    [Algebra K A] [FiniteDimensional K A] {v a : ℕ} (sv : Fin v → A) (arr : Fin a → A)
    (hnil : ∀ j, arr j * arr j = 0)
    (hspan : Submodule.span K (Set.range sv) ⊔ (Submodule.span K (Set.range arr) ⊔
      Submodule.span K {z | ∃ x y : A, z = x * y - y * x}) = ⊤) :
    Nat.card (MaximalTwoSidedIdeal A) ≤ v := by
  have h := card_maximalTwoSidedIdeal_le_of_trace K A sv
    (Submodule.span K (Set.range arr) ⊔ Submodule.span K {z | ∃ x y : A, z = x * y - y * x}) ?_ hspan
  · simpa using h
  · intro d φ w hw
    have hlin : Submodule.span K (Set.range arr) ⊔ Submodule.span K {z | ∃ x y : A, z = x * y - y * x} ≤
        LinearMap.ker ((Matrix.traceLinearMap (Fin d) K K) ∘ₗ φ.toLinearMap) := by
      refine sup_le ?_ ?_
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
          AlgHom.toLinearMap_apply, Matrix.traceLinearMap_apply]
        rcases Nat.eq_zero_or_pos d with hd | hd
        · subst hd; simp [Matrix.trace]
        · obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
          have hn : IsNilpotent (φ (arr j)) := ⟨2, by rw [pow_two, ← map_mul, hnil, map_zero]⟩
          exact (Matrix.isNilpotent_trace_of_isNilpotent hn).eq_zero
      · rw [Submodule.span_le]
        rintro _ ⟨x, y, rfl⟩
        simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
          AlgHom.toLinearMap_apply, Matrix.traceLinearMap_apply, map_sub, map_mul]
        rw [Matrix.trace_mul_comm, sub_self]
    exact LinearMap.mem_ker.mp (hlin hw)

/-- Coordinates of a product of basis elements of `StructAlg`, read from an integer table. -/
theorem basis_mul_basis_cast (K : Type*) [Field K] (c : Fin d → Fin d → Fin d → ℤ) (i j k : Fin d) :
    ((StructAlg.basis i * StructAlg.basis j : StructAlg K (Tensor.structureConstants (R := K) c)) k) =
      (c i j k : K) :=
  StructAlg.basis_mul_basis_apply i j k

end RingTable

theorem hcast (F : Type*) [Field F] (i j k) :
    RadicalSquareZeroAlgebrasMatrixFactors.tensor 1 (![2]) (![![1]]) F i j k = ((numbered (RadicalSquareZeroAlgebrasMatrixFactors.indexEquiv 1 (![2]) (![![1]])) (relTensor (RadicalSquareZeroAlgebrasMatrixFactors.IsProduct (t := 1) (b := ![2]) (M := ![![1]])) fun _ _ => (1 : ℤ)) i j k : ℤ) : F) := by
  unfold RadicalSquareZeroAlgebrasMatrixFactors.tensor numbered relTensor
  split_ifs <;> simp

theorem hdim : (8 : ℕ) = ∑ i, (![2] : Fin 1 → ℕ) i ^ 2 + ∑ i, ∑ j, (![![1]] : Fin 1 → Fin 1 → ℕ) i j * (![2] : Fin 1 → ℕ) i * (![2] : Fin 1 → ℕ) j := by decide

/-- The integer structure constants. -/
abbrev cT : Fin 8 → Fin 8 → Fin 8 → ℤ := castTable (numbered (RadicalSquareZeroAlgebrasMatrixFactors.indexEquiv 1 (![2]) (![![1]])) (relTensor (RadicalSquareZeroAlgebrasMatrixFactors.IsProduct (t := 1) (b := ![2]) (M := ![![1]])) fun _ _ => (1 : ℤ))) hdim

theorem hassoc : IsAssoc cT := by
  show ∀ i j k l, ∑ m, cT i j m * cT m k l = ∑ m, cT j k m * cT i m l
  decide

theorem hleft : IsLeftUnit cT ![1, 0, 0, 1, 0, 0, 0, 0] := by
  show ∀ j k, ∑ i, (![1, 0, 0, 1, 0, 0, 0, 0] : Fin 8 → ℤ) i * cT i j k = if j = k then 1 else 0
  decide

theorem hright : IsRightUnit cT ![1, 0, 0, 1, 0, 0, 0, 0] := by
  show ∀ i k, ∑ j, (![1, 0, 0, 1, 0, 0, 0, 0] : Fin 8 → ℤ) j * cT i j k = if i = k then 1 else 0
  decide

/-- The ring structure of the table over a field. -/
abbrev tabRing (K : Type) [Field K] : Ring (StructAlg K (Tensor.structureConstants (R := K) cT)) :=
  StructAlg.ring (show StructAlg K (Tensor.structureConstants (R := K) cT) from fun i => ((![1, 0, 0, 1, 0, 0, 0, 0] : Fin 8 → ℤ) i : K))
    (StructAlg.mul_of_isLeftUnit (isLeftUnit_cast K hleft))
    (StructAlg.mul_of_isRightUnit (isRightUnit_cast K hright))
    (StructAlg.mul_assoc_of_isAssoc (isAssoc_cast K hassoc))

theorem tcountR (K : Type) [Field K] [IsAlgClosed K] :
    letI := tabRing K
    letI : Algebra K (StructAlg K (Tensor.structureConstants (R := K) cT)) := Algebra.ofModule smul_mul_assoc mul_smul_comm
    Nat.card (MaximalTwoSidedIdeal (StructAlg K (Tensor.structureConstants (R := K) cT))) ≤ 1 := by
  let _ := tabRing K
  let _ : Algebra K (StructAlg K (Tensor.structureConstants (R := K) cT)) := Algebra.ofModule smul_mul_assoc mul_smul_comm
  have hz : ∀ j : Fin 6, ∀ k : Fin 8, cT (![1, 2, 4, 5, 6, 7] j) (![1, 2, 4, 5, 6, 7] j) k = 0 := by decide
  refine card_max_le_of_sqzero_comm K (StructAlg K (Tensor.structureConstants (R := K) cT)) (fun i => StructAlg.basis (![0] i))
    (fun j => StructAlg.basis (![1, 2, 4, 5, 6, 7] j)) (fun j => ?_) ?_
  · refine StructAlg.ext fun k => ?_
    show (StructAlg.basis (![1, 2, 4, 5, 6, 7] j) * StructAlg.basis (![1, 2, 4, 5, 6, 7] j) : StructAlg K (Tensor.structureConstants (R := K) cT)) k = 0
    rw [basis_mul_basis_cast, hz j k, Int.cast_zero]
  · rw [eq_top_iff, ← (StructAlg.basis : Module.Basis (Fin 8) K (StructAlg K (Tensor.structureConstants (R := K) cT))).span_eq, Submodule.span_le]
    rintro _ ⟨x, rfl⟩
    have hcls : ∀ x : Fin 8, (∃ i, (![0] : Fin 1 → Fin 8) i = x) ∨ (∃ j, (![1, 2, 4, 5, 6, 7] : Fin 6 → Fin 8) j = x) ∨ x = 3 := by
      decide
    have hsv : ∀ i, (StructAlg.basis (![0] i) : StructAlg K (Tensor.structureConstants (R := K) cT)) ∈ Submodule.span K (Set.range fun i => (StructAlg.basis (![0] i) : StructAlg K (Tensor.structureConstants (R := K) cT))) ⊔
        (Submodule.span K (Set.range fun j => (StructAlg.basis (![1, 2, 4, 5, 6, 7] j) : StructAlg K (Tensor.structureConstants (R := K) cT))) ⊔
          Submodule.span K {z | ∃ x y : StructAlg K (Tensor.structureConstants (R := K) cT), z = x * y - y * x}) :=
      fun i => Submodule.mem_sup_left (Submodule.subset_span ⟨i, rfl⟩)
    have harr : ∀ j, (StructAlg.basis (![1, 2, 4, 5, 6, 7] j) : StructAlg K (Tensor.structureConstants (R := K) cT)) ∈ Submodule.span K (Set.range fun i => (StructAlg.basis (![0] i) : StructAlg K (Tensor.structureConstants (R := K) cT))) ⊔
        (Submodule.span K (Set.range fun j => (StructAlg.basis (![1, 2, 4, 5, 6, 7] j) : StructAlg K (Tensor.structureConstants (R := K) cT))) ⊔
          Submodule.span K {z | ∃ x y : StructAlg K (Tensor.structureConstants (R := K) cT), z = x * y - y * x}) :=
      fun j => Submodule.mem_sup_right (Submodule.mem_sup_left (Submodule.subset_span ⟨j, rfl⟩))
    rcases hcls x with ⟨i, rfl⟩ | ⟨j, rfl⟩ | rfl
    · exact hsv i
    · exact harr j
    · -- the basis element 3
      have hz : ∀ k : Fin 8, (if (3 : Fin 8) = k then (1 : ℤ) else 0) =
          (if (0 : Fin 8) = k then 1 else 0) + (cT 2 1 k - cT 1 2 k) := by decide
      have he : (StructAlg.basis (3 : Fin 8) : StructAlg K (Tensor.structureConstants (R := K) cT)) =
          StructAlg.basis (0 : Fin 8) + (StructAlg.basis 2 * StructAlg.basis 1 - StructAlg.basis 1 * StructAlg.basis 2) := by
        refine StructAlg.ext fun k => ?_
        have h1 := congrArg (Int.cast : ℤ → K) (hz k)
        push_cast at h1
        rw [StructAlg.add_apply, StructAlg.sub_apply, basis_mul_basis_cast, basis_mul_basis_cast,
          StructAlg.basis_apply, StructAlg.basis_apply]
        simpa [apply_ite (Int.cast : ℤ → K)] using h1
      rw [he]
      exact Submodule.add_mem _ (hsv 0) (Submodule.mem_sup_right (Submodule.mem_sup_right
        (Submodule.subset_span ⟨_, _, rfl⟩)))

theorem hmap (F : Type) [Field F] :
    (fun i j o => algebraMap F (AlgebraicClosure F) (Tensor.structureConstants (R := F) cT i j o)) =
      Tensor.structureConstants (R := AlgebraicClosure F) cT := by
  funext i j o
  simp [Tensor.structureConstants]

theorem hfin (K : Type) [Field K] : Module.finrank K (StructAlg K (Tensor.structureConstants (R := K) cT)) = 8 := by
  rw [Module.finrank_eq_card_basis (StructAlg.basis : Module.Basis _ K (StructAlg K (Tensor.structureConstants (R := K) cT))), Fintype.card_fin]
theorem lower_rank (F : Type) [Field F] : 15 ≤ tensorRank (Tensor.structureConstants (R := F) cT) := by
  let _ := tabRing (AlgebraicClosure F)
  let _ : Algebra (AlgebraicClosure F) (StructAlg (AlgebraicClosure F) (Tensor.structureConstants (R := AlgebraicClosure F) cT)) :=
    Algebra.ofModule smul_mul_assoc mul_smul_comm
  have h1 := algebraRank_alderStrassen (AlgebraicClosure F) (StructAlg (AlgebraicClosure F) (Tensor.structureConstants (R := AlgebraicClosure F) cT))
  have h2 := tcountR (AlgebraicClosure F)
  have h3 := hfin (AlgebraicClosure F)
  have h4 : algebraRank (AlgebraicClosure F) (StructAlg (AlgebraicClosure F) (Tensor.structureConstants (R := AlgebraicClosure F) cT)) =
      tensorRank (Tensor.structureConstants (R := AlgebraicClosure F) cT) := Phase1.algebraRank_structAlg _
  have h5 := tensorRank_map_le (algebraMap F (AlgebraicClosure F)) (Tensor.structureConstants (R := F) cT)
  rw [hmap] at h5
  omega

theorem lower_mult (F : Type) [Field F] :
    15 ≤ multiplicativeComplexity (Tensor.structureConstants (R := F) cT).bilinearPolynomial := by
  let _ := tabRing (AlgebraicClosure F)
  let _ : Algebra (AlgebraicClosure F) (StructAlg (AlgebraicClosure F) (Tensor.structureConstants (R := AlgebraicClosure F) cT)) :=
    Algebra.ofModule smul_mul_assoc mul_smul_comm
  have h1 := multiplicativeComplexity_alderStrassen (AlgebraicClosure F) (StructAlg (AlgebraicClosure F) (Tensor.structureConstants (R := AlgebraicClosure F) cT))
  have h2 := tcountR (AlgebraicClosure F)
  have h3 := hfin (AlgebraicClosure F)
  have h4 : multiplicativeComplexity (bilinearPolynomials (LinearMap.mul (AlgebraicClosure F)
      (StructAlg (AlgebraicClosure F) (Tensor.structureConstants (R := AlgebraicClosure F) cT)))) =
      multiplicativeComplexity (Tensor.structureConstants (R := AlgebraicClosure F) cT).bilinearPolynomial :=
    Phase1.multiplicativeComplexity_bilinearPolynomials_structAlg _
  have h5 := Tensor.multiplicativeComplexity_map_le (algebraMap F (AlgebraicClosure F)) (Tensor.structureConstants (R := F) cT)
  rw [hmap] at h5
  omega


theorem main (F : Type) [Field F] :
    15 ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.radicalSquareZeroMatrixFactorMultiplication 1 (![2]) (![![1]]) F)) := by
  unfold Catalogue.radicalSquareZeroMatrixFactorMultiplication
  rw [mult_bridge _ _ (hcast F) hdim]
  exact lower_mult F


end RadicalSquareZeroAlgebrasMatrixFactors.R022904