import OpenTanuki.Algebra.Product
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Ideal.Quotient.Operations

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

end OpenTanuki
