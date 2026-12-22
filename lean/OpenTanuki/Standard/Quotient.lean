import OpenTanuki.Algebra.Product
import OpenTanuki.Algebra.AlderStrassen
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.MonicSpan

/-! Multiplication in `R[x] / (f)` for a monic polynomial `f` of degree `d`, in the monomial
basis `1, x, …, x^(d - 1)`. The coordinate `o` of the product of `x^i` and `x^j` is the
coefficient of `x^o` in the remainder of `x^(i + j)` on division by `f`. Polynomial
multiplication modulo `x^d - 1` is cyclic convolution, and modulo `x^d` it is truncated
multiplication. The Chinese remainder equivalence splits a quotient by a product of
pairwise coprime polynomials. For monic factors, the resulting ranks bound the rank of
the product quotient from above and below. -/

namespace OpenTanuki

open Polynomial

variable {R : Type*} [CommRing R]

/-- The structure tensor of `R[x] / (f)` in the monomial basis. -/
noncomputable def quotientTensor (f : R[X]) (hf : f.Monic) :
    Tensor f.natDegree f.natDegree f.natDegree R :=
  structureTensor (AdjoinRoot.powerBasis' hf).basis

theorem quotientTensor_apply (f : R[X]) (hf : f.Monic) (i j o : Fin f.natDegree) :
    quotientTensor f hf i j o =
      (AdjoinRoot.powerBasis' hf).basis.repr
        ((AdjoinRoot.powerBasis' hf).basis i * (AdjoinRoot.powerBasis' hf).basis j) o := rfl

/-- The Chinese remainder equivalence for a finite product of pairwise coprime polynomials. -/
noncomputable def adjoinRootProdAlgEquiv {ι : Type*} [Fintype ι] (f : ι → R[X])
    (h : Pairwise fun i j => IsCoprime (f i) (f j)) :
    AdjoinRoot (∏ i, f i) ≃ₐ[R] (∀ i, AdjoinRoot (f i)) := by
  let I : ι → Ideal R[X] := fun i => Ideal.span {f i}
  have hI : Pairwise (Function.onFun IsCoprime I) :=
    fun i j hij => (Ideal.isCoprime_span_singleton_iff (f i) (f j)).mpr (h hij)
  have hspan : (Ideal.span {∏ i, f i} : Ideal R[X]) = ⨅ i, I i := by
    rw [← Ideal.prod_span_singleton Finset.univ f]
    simpa using Ideal.prod_eq_iInf_of_pairwise_isCoprime (s := Finset.univ) (J := I) (hI.set_pairwise _)
  let e := (Ideal.quotEquivOfEq hspan).trans (Ideal.quotientInfRingEquivPiQuotient I hI)
  refine { e with commutes' := ?_ }
  intro r
  funext i
  change e (Ideal.Quotient.mk _ (C r)) i = Ideal.Quotient.mk _ (C r)
  simp [e, Ideal.quotEquivOfEq_mk]

/-- Each component of the Chinese remainder equivalence is reduction modulo that factor. -/
@[simp] theorem adjoinRootProdAlgEquiv_mk_apply {ι : Type*} [Fintype ι] (f : ι → R[X])
    (h : Pairwise fun i j => IsCoprime (f i) (f j)) (p : R[X]) (i : ι) :
    adjoinRootProdAlgEquiv f h (AdjoinRoot.mk _ p) i = AdjoinRoot.mk (f i) p := rfl

/-- The quotient by a product of monic pairwise coprime polynomials has rank at least
each factor's quotient rank and at most their sum. -/
theorem quotientTensor_prod_rank_bounds [StrongRankCondition R] {ι : Type*} [Fintype ι]
    (f : ι → R[X]) (hf : ∀ i, (f i).Monic)
    (h : Pairwise fun i j => IsCoprime (f i) (f j)) :
    let T := quotientTensor (∏ i, f i) (monic_prod_of_monic _ _ fun i _ => hf i)
    (∀ i, tensorRank (quotientTensor (f i) (hf i)) ≤ tensorRank T) ∧
      tensorRank T ≤ ∑ i, tensorRank (quotientTensor (f i) (hf i)) := by
  dsimp only
  let hp : (∏ i, f i).Monic := monic_prod_of_monic _ _ fun i _ => hf i
  have : Module.Free R (AdjoinRoot (∏ i, f i)) := .of_basis (AdjoinRoot.powerBasis' hp).basis
  have : Module.Finite R (AdjoinRoot (∏ i, f i)) := .of_basis (AdjoinRoot.powerBasis' hp).basis
  have : ∀ i, Module.Free R (AdjoinRoot (f i)) := fun i =>
    .of_basis (AdjoinRoot.powerBasis' (hf i)).basis
  have : ∀ i, Module.Finite R (AdjoinRoot (f i)) := fun i =>
    .of_basis (AdjoinRoot.powerBasis' (hf i)).basis
  have hfac (i : ι) : tensorRank (quotientTensor (f i) (hf i)) = algebraRank R (AdjoinRoot (f i)) :=
    (algebraRank_eq (AdjoinRoot.powerBasis' (hf i)).basis).symm
  let e := adjoinRootProdAlgEquiv f h
  rw [show tensorRank (quotientTensor _ hp) = algebraRank R (AdjoinRoot (∏ i, f i)) from
    (algebraRank_eq (AdjoinRoot.powerBasis' hp).basis).symm, ← algebraRank_congr e.toLinearEquiv (map_mul e)]
  simp_rw [hfac]
  exact ⟨algebraRank_le_pi _, algebraRank_pi_le _⟩

section Field

variable {F : Type*} [Field F]

/-- The distinct monic irreducible divisors of `f` index the maximal ideals of `F[X] / (f)`. -/
noncomputable def irreducibleFactorsEquivMaximalTwoSidedIdeal (f : F[X]) (hf : f ≠ 0) :
    {g : F[X] // g.Monic ∧ Irreducible g ∧ g ∣ f} ≃ MaximalTwoSidedIdeal (AdjoinRoot f) := by
  classical
  let q : F[X] →+* AdjoinRoot f := AdjoinRoot.mk f
  let p : Ideal F[X] := Ideal.comap q ⊥
  have hp : p = Ideal.span {f} := Ideal.mk_ker
  let e : TwoSidedIdeal (AdjoinRoot f) ≃o Set.Ici p :=
    TwoSidedIdeal.orderIsoIdeal.trans (Ideal.relIsoOfSurjective q AdjoinRoot.mk_surjective)
  let e' := e.toEquiv.subtypeEquiv (fun I => (e.isCoatom_iff I).symm)
  have hlo {g : F[X]} (hg : g ∣ f) : p ≤ Ideal.span {g} := by
    rw [hp, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact hg
  let φ (g : {g : F[X] // g.Monic ∧ Irreducible g ∧ g ∣ f}) : {I : Set.Ici p // IsCoatom I} :=
    ⟨⟨Ideal.span {g.1}, hlo g.2.2.2⟩, (PrincipalIdealRing.isMaximal_of_irreducible g.2.2.1).1.Ici
      (hlo g.2.2.2)⟩
  refine (Equiv.ofBijective φ ⟨?_, ?_⟩).trans e'.symm
  · intro g h he
    apply Subtype.ext
    have he' : (Ideal.span {g.1} : Ideal F[X]) = Ideal.span {h.1} :=
      congrArg (fun I : {I : Set.Ici p // IsCoatom I} => I.1.1) he
    exact eq_of_monic_of_associated g.2.1 h.2.1 (Ideal.span_singleton_eq_span_singleton.mp he')
  · intro J
    have hc : IsCoatom J.1.1 := IsCoatom.of_isCoatom_coe_Ici J.2
    have hnb : J.1.1 ≠ ⊥ := by
      intro h
      have hf' : f ∈ J.1.1 := J.1.2 (hp.symm ▸ Ideal.mem_span_singleton_self f)
      exact hf (Ideal.mem_bot.mp (h ▸ hf'))
    obtain ⟨g, hg, hJ⟩ := Polynomial.exists_monic_span J.1.1 hnb
    have hmax : (Ideal.span {g} : Ideal F[X]).IsMaximal := ⟨hJ ▸ hc⟩
    have hirr : Irreducible g :=
      (Ideal.irreducible_iff_isMaximal_span_singleton_of_not_isField (Polynomial.not_isField F)).mpr hmax
    have hdiv : g ∣ f := Ideal.mem_span_singleton.mp (hJ ▸ J.1.2 (hp.symm ▸ Ideal.mem_span_singleton_self f))
    exact ⟨⟨g, hg, hirr, hdiv⟩, Subtype.ext (Subtype.ext hJ.symm)⟩

/-- The rank of multiplication modulo a monic polynomial is at least twice its degree
minus the number of its distinct monic irreducible factors. -/
theorem quotientTensor_alderStrassen (f : F[X]) (hf : f.Monic) :
    2 * f.natDegree - Nat.card {g : F[X] // g.Monic ∧ Irreducible g ∧ g ∣ f} ≤
      tensorRank (quotientTensor f hf) := by
  let b : Module.Basis (Fin f.natDegree) F (AdjoinRoot f) := (AdjoinRoot.powerBasis' hf).basis
  have : Module.Finite F (AdjoinRoot f) := .of_basis b
  have hdim : Module.finrank F (AdjoinRoot f) = f.natDegree := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
  change _ ≤ tensorRank (structureTensor b)
  rw [← algebraRank_eq b, ← hdim,
    ← Nat.card_congr (irreducibleFactorsEquivMaximalTwoSidedIdeal f hf.ne_zero).symm]
  exact algebraRank_alderStrassen F (AdjoinRoot f)

/-- Multiplication modulo a monic irreducible polynomial has rank at least twice its degree minus one. -/
theorem quotientTensor_alderStrassen_irreducible (f : F[X]) (hf : f.Monic) (hirr : Irreducible f) :
    2 * f.natDegree - 1 ≤ tensorRank (quotientTensor f hf) := by
  let b : Module.Basis (Fin f.natDegree) F (AdjoinRoot f) := (AdjoinRoot.powerBasis' hf).basis
  have : Module.Finite F (AdjoinRoot f) := .of_basis b
  have : Fact (Irreducible f) := ⟨hirr⟩
  have hdim : Module.finrank F (AdjoinRoot f) = f.natDegree := by
    simpa only [Fintype.card_fin] using Module.finrank_eq_card_basis b
  change _ ≤ tensorRank (structureTensor b)
  rw [← algebraRank_eq b, ← hdim]
  exact algebraRank_alderStrassen_simple F (AdjoinRoot f)

end Field

end OpenTanuki
