import OpenTanuki.Bilinear
import OpenTanuki.Tensor.Substitution
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! Basis-independent decompositions of bilinear maps and the selection of independent
linear forms for substitutions on subspaces. -/

namespace OpenTanuki

open Finset Module

variable {F : Type*} [Field F]
variable {M N P : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup P] [Module F P]

section Rank

variable [Module.Finite F M] [Module.Finite F N] [Module.Finite F P]

private noncomputable def basisForm {n : ℕ} (e : Basis (Fin n) F M) (w : Vec n F) : M →ₗ[F] F :=
  ∑ j, w j • e.coord j

/-- The rank of a bilinear map is attained by a sum of products of linear forms. -/
theorem exists_bilinearRank_sum (f : M →ₗ[F] N →ₗ[F] P) :
    ∃ (a : Fin (bilinearRank f) → M →ₗ[F] F) (b : Fin (bilinearRank f) → N →ₗ[F] F)
      (c : Fin (bilinearRank f) → P), ∀ x y, f x y = ∑ i, (a i x * b i y) • c i := by
  let eM := Module.finBasis F M
  let eN := Module.finBasis F N
  let eP := Module.finBasis F P
  let T := bilinearTensor eM eN eP f
  change ∃ (a : Fin (tensorRank T) → M →ₗ[F] F) (b : Fin (tensorRank T) → N →ₗ[F] F)
    (c : Fin (tensorRank T) → P), ∀ x y, f x y = ∑ i, (a i x * b i y) • c i
  obtain ⟨d⟩ := hasDecomposition_tensorRank T
  refine ⟨fun i => basisForm eM (d.a i), fun i => basisForm eN (d.b i),
    fun i => eP.equivFun.symm (d.c i), ?_⟩
  intro x y
  apply eP.equivFun.injective
  funext o
  have h : T.eval (eM.equivFun x) (eN.equivFun y) o = eP.equivFun (f x y) o := by
    conv_rhs => rw [← eM.sum_repr x, ← eN.sum_repr y]
    simp only [Tensor.eval, T, bilinearTensor, map_sum, map_smul, LinearMap.sum_apply,
      LinearMap.smul_apply, Basis.equivFun_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact sum_congr rfl fun j _ => by ring
  rw [← h, d.eval_eq]
  simp only [basisForm, LinearMap.sum_apply, LinearMap.smul_apply, dot, Basis.coord_apply,
    Basis.equivFun_apply, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    LinearEquiv.apply_symm_apply]

/-- A formula with one product of linear forms per element of a finite set is a rank bound. -/
theorem bilinearRank_le_of_sum {ι : Type*} (s : Finset ι) {f : M →ₗ[F] N →ₗ[F] P}
    (a : ι → M →ₗ[F] F) (b : ι → N →ₗ[F] F) (c : ι → P)
    (h : ∀ x y, f x y = ∑ i ∈ s, (a i x * b i y) • c i) : bilinearRank f ≤ s.card := by
  let eM := Module.finBasis F M
  let eN := Module.finBasis F N
  let eP := Module.finBasis F P
  rw [bilinearRank_eq eM eN eP]
  apply tensorRank_le_iff.mpr
  refine hasDecomposition_of_finsetSum s (fun t i => a t (eM i)) (fun t j => b t (eN j))
    (fun t o => eP.repr (c t) o) ?_
  funext i j o
  simp only [bilinearTensor, h, Tensor.pure, map_sum, map_smul, Finsupp.coe_finsetSum,
    Finset.sum_apply, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]

end Rank

/-- A finite spanning family contains a basis indexed by a subset of the family. -/
theorem exists_basis_in {ι : Type*} (u : Finset ι) (a : ι → M)
    (hu : Submodule.span F (a '' (u : Set ι)) = ⊤) :
    ∃ s : Finset ι, s ⊆ u ∧ ∃ b : Basis s F M, ∀ i : s, b i = a i := by
  classical
  obtain ⟨t, htu, -, htsp, hli⟩ := exists_linearIndepOn_extension (linearIndepOn_empty F a)
    (Set.empty_subset (u : Set ι))
  have htfin : t.Finite := u.finite_toSet.subset htu
  let s := htfin.toFinset
  have hs : (s : Set ι) = t := htfin.coe_toFinset
  have htop : Submodule.span F (Set.range fun i : s => a i) = ⊤ := by
    have hr : Set.range (fun i : s => a i) = a '' t := by
      rw [← hs]
      ext
      exact ⟨fun ⟨i, hi⟩ => ⟨i, i.2, hi⟩, fun ⟨i, hi, he⟩ => ⟨⟨i, hi⟩, he⟩⟩
    rw [hr, ← top_le_iff, ← hu]
    exact Submodule.span_le.mpr htsp
  let b : Basis s F M :=
    Basis.mk (by change LinearIndepOn F a (s : Set ι); rwa [hs]) htop.ge
  exact ⟨s, fun i hi => htu (hs ▸ hi), b, fun i => by simp only [b, Basis.coe_mk]⟩

/-- A finite set of linear forms with zero common kernel contains a basis of the dual space. -/
theorem exists_eval_basis_in [Module.Finite F M] {ι : Type*} (u : Finset ι)
    (a : ι → M →ₗ[F] F) (hker : ∀ x, (∀ i ∈ u, a i x = 0) → x = 0) :
    ∃ s : Finset ι, s ⊆ u ∧ s.card = finrank F M ∧
      ∃ e : M ≃ₗ[F] (s → F), ∀ x (i : s), e x i = a i x := by
  classical
  have hu : Submodule.span F (a '' (u : Set ι)) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    obtain ⟨i, hi, hix⟩ : ∃ i ∈ u, a i x ≠ 0 := by
      by_contra! h
      exact hx (hker x h)
    exact ⟨a i, ⟨i, hi, rfl⟩, hix⟩
  obtain ⟨s, hs, b, hb⟩ := exists_basis_in u a hu
  let e : M ≃ₗ[F] (s → F) := (Module.evalEquiv F M).trans b.dualBasis.equivFun
  refine ⟨s, hs, ?_, e, fun x i => ?_⟩
  · simpa only [Module.finrank_fintype_fun_eq_card, Fintype.card_coe] using e.finrank_eq.symm
  · simp only [e, LinearEquiv.trans_apply, Basis.dualBasis_equivFun, Module.evalEquiv_apply,
      Module.Dual.eval_apply, hb]

/-- A basis of forms on `V` gives a linear correction to any vector that kills those forms. -/
theorem exists_substitution_of_eval_basis {ι : Type*} {s : Finset ι}
    (V : Submodule F M) (a : ι → M →ₗ[F] F) (e : V ≃ₗ[F] (s → F))
    (he : ∀ x (i : s), e x i = a i x) :
    ∃ p : M →ₗ[F] V, ∀ x (i : s), a i (x - p x) = 0 := by
  refine ⟨e.symm.toLinearMap.comp (LinearMap.pi fun i : s => a i), fun x i => ?_⟩
  change a i (x - (e.symm (fun j : s => a j x) : V)) = 0
  rw [map_sub, ← he, LinearEquiv.apply_symm_apply, sub_self]

/-- A sum of weighted output vectors belongs to the span of the surviving output vectors. -/
theorem sum_smul_mem_span_of_zero {ι : Type*} [Fintype ι] (s : Finset ι) (c : ι → P)
    (v : ι → F) (hv : ∀ i, i ∉ s → v i = 0) :
    (∑ i, v i • c i) ∈ Submodule.span F (c '' (s : Set ι)) := by
  rw [← sum_subset (subset_univ s) (fun i _ hi => by rw [hv i hi, zero_smul])]
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)

end OpenTanuki
