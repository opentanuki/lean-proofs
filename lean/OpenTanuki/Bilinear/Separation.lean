import OpenTanuki.Bilinear.Substitution

/-! A bilinear decomposition separates two input subspaces modulo an output subspace
when disjoint sets of surviving linear forms detect the two inputs. The separation
bound counts these forms and the terms whose outputs lie in the output subspace. -/

namespace OpenTanuki

open Finset Module

variable {F : Type*} [Field F] {ι : Type*}
variable {M N P : Type*} [AddCommGroup M] [Module F M] [AddCommGroup N] [Module F N]
  [AddCommGroup P] [Module F P]

/-- Two input subspaces are separated if disjoint sets of terms detect their vectors and
the output vectors of those terms are outside the specified output subspace. -/
def Separates (a : ι → M →ₗ[F] F) (b : ι → N →ₗ[F] F) (c : ι → P)
    (U : Submodule F M) (V : Submodule F N) (W : Submodule F P) : Prop :=
  ∃ s t : Finset ι, Disjoint s t ∧
    (∀ i ∈ s, c i ∉ W) ∧ (∀ i ∈ t, c i ∉ W) ∧
    (∀ x : U, (∀ i ∈ s, a i x = 0) → x = 0) ∧
    (∀ y : V, (∀ i ∈ t, b i y = 0) → y = 0)

namespace Separates

variable {a : ι → M →ₗ[F] F} {b : ι → N →ₗ[F] F} {c : ι → P}
variable {U U' : Submodule F M} {V V' : Submodule F N} {W : Submodule F P}

/-- Zero subspaces are separated by the empty sets of terms. -/
theorem bot_bot : Separates a b c ⊥ ⊥ W := by
  refine ⟨∅, ∅, disjoint_empty_left _, ?_, ?_, ?_, ?_⟩
  · simp
  · simp
  · exact fun _ _ => Subsingleton.elim _ _
  · exact fun _ _ => Subsingleton.elim _ _

/-- Separation is symmetric under exchanging the input modes. -/
protected theorem flip (h : Separates a b c U V W) : Separates b a c V U W := by
  obtain ⟨s, t, hst, hs, ht, hu, hv⟩ := h
  exact ⟨t, s, hst.symm, ht, hs, hv, hu⟩

/-- The dimensions of the separated subspaces and the number of specified terms in the
output subspace bound the total number of terms from below. -/
theorem card_le [Fintype ι] [Module.Finite F U] [Module.Finite F V] (h : Separates a b c U V W)
    (w : Finset ι) (hw : ∀ i ∈ w, c i ∈ W) :
    finrank F U + finrank F V + w.card ≤ Fintype.card ι := by
  classical
  obtain ⟨s, t, hst, hs, ht, hu, hv⟩ := h
  obtain ⟨s', hss', hsc, -, -⟩ := exists_eval_basis_in s (fun i => (a i).comp U.subtype) hu
  obtain ⟨t', htt', htc, -, -⟩ := exists_eval_basis_in t (fun i => (b i).comp V.subtype) hv
  have hd := hst.mono hss' htt'
  have hd' : Disjoint (s' ∪ t') w := by
    rw [disjoint_union_left]
    exact ⟨disjoint_left.mpr fun i hi hw' => hs i (hss' hi) (hw i hw'),
      disjoint_left.mpr fun i hi hw' => ht i (htt' hi) (hw i hw')⟩
  rw [← hsc, ← htc, ← card_union_of_disjoint hd, ← card_union_of_disjoint hd']
  exact card_le_univ _

variable [Fintype ι] {f : M →ₗ[F] N →ₗ[F] P}

/-- Separation extends to a larger first input subspace whenever a newly admitted vector
has a product outside the old products plus the output subspace. -/
theorem extend_first [Module.Finite F V]
    (h : Separates a b c U V W) (hd : ∀ x y, f x y = ∑ i, (a i x * b i y) • c i)
    (hsep : ∀ x ∈ U', x ∉ U → ∃ y, f x y ∉ LinearMap.range ((f x).comp V.subtype) ⊔ W) :
    Separates a b c U' V W := by
  classical
  obtain ⟨s, t, hst, hs, ht, hu, hv⟩ := h
  obtain ⟨t', htt', -, e, he⟩ := exists_eval_basis_in t (fun i => (b i).comp V.subtype) hv
  obtain ⟨p, hp⟩ := exists_substitution_of_eval_basis V b e he
  let s' := (univ : Finset ι).filter fun i => i ∉ t' ∧ c i ∉ W
  have hss' : s ⊆ s' := fun i hi => mem_filter.mpr
    ⟨mem_univ _, fun ht' => disjoint_left.mp hst hi (htt' ht'), hs i hi⟩
  refine ⟨s', t', ?_, fun i hi => (mem_filter.mp hi).2.2, fun i hi => ht i (htt' hi), ?_, ?_⟩
  · exact disjoint_left.mpr fun _ hi => (mem_filter.mp hi).2.1
  · intro x hx
    by_contra hx0
    have hnot : (x : M) ∉ U := by
      intro hxU
      have hzero := hu ⟨x, hxU⟩ (fun i hi => hx i (hss' hi))
      exact hx0 (Subtype.ext (congrArg (fun z : U => (z : M)) hzero))
    obtain ⟨y, hy⟩ := hsep x x.2 hnot
    apply hy
    have hy' : f (x : M) (y - p y) ∈ W := by
      rw [hd]
      refine Submodule.sum_mem W fun i _ => ?_
      by_cases hi : c i ∈ W
      · exact W.smul_mem _ hi
      · by_cases hit : i ∈ t'
        · rw [hp y ⟨i, hit⟩, mul_zero, zero_smul]
          exact W.zero_mem
        · rw [hx i (mem_filter.mpr ⟨mem_univ _, hit, hi⟩), zero_mul, zero_smul]
          exact W.zero_mem
    refine Submodule.mem_sup.mpr ⟨f x (p y), ⟨p y, rfl⟩, f x (y - p y), hy', ?_⟩
    rw [← map_add, add_comm (p y : N), sub_add_cancel]
  · intro y hy
    apply e.injective
    ext i
    rw [he, map_zero, Pi.zero_apply]
    exact hy i i.2

/-- Separation extends to a larger second input subspace when every new vector has a
product outside the old products plus the output subspace. -/
theorem extend_second [Module.Finite F U]
    (h : Separates a b c U V W) (hd : ∀ x y, f x y = ∑ i, (a i x * b i y) • c i)
    (hsep : ∀ y ∈ V', y ∉ V → ∃ x, f x y ∉ LinearMap.range ((f.flip y).comp U.subtype) ⊔ W) :
    Separates a b c U V' W := by
  apply Separates.flip
  refine h.flip.extend_first (f := f.flip) (fun y x => ?_) hsep
  simpa only [LinearMap.flip_apply, mul_comm] using hd x y

end Separates

end OpenTanuki
