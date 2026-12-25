import OpenTanuki.Coding.GMMDS
import OpenTanuki.Coding.GenericZeroPatterns
import Mathlib.Algebra.BigOperators.Option
import Mathlib.Data.Fintype.Sigma

/-! The intersection formula for generic Reed-Solomon codes, in dual form and over an arbitrary
field. This is the dual form of the formula of Lemma 3.1 of J. Brakensiek, S. Gopi and V. Makam,
arXiv:2206.05256v4, specialized to generic Reed-Solomon codes.

The module proves only this specialization. It does not formalize the generic `k × n` matrix of
Theorem 1.16 of the paper, Lemma 3.1 for arbitrary codes with generic zero patterns, the primal
intersections of column spans (the duality below is explained in prose only), or the properties
MDS(ℓ) and GZP(ℓ) of Corollary 1.15. Of Corollary 1.15, only the list-decoding property is
formalized, in `genericRS_ldmds`.

Let `a_j` (`j ∈ σ`) be the generic points in `K = F(a_j : j ∈ σ)`, and let `k` be a natural
number. For `A ⊆ σ` write `V_k(A)` for the space of the polynomials of degree less than `k` that
vanish at the points `a_b` with `b ∈ A`. Let `A i` (`i ∈ S`) be sets of at most `k` elements, and
write `A_P = ⋂ i ∈ P, A i`. The formula states that the dimension of `∑ i ∈ S, V_k(A i)` is the
minimum, over the partitions `Ps` of `S`, of `∑ P ∈ Ps, (k - |A_P|)`.

For the generator matrix `G` of the generic Reed-Solomon code of dimension `k`, the polynomials
of `V_k(A)` are the linear forms on `K^k` that vanish on the columns of `G` indexed by `A`. So
`dim ∑ i, V_k(A i) = k - dim ⋂ i, G_{A i}`, where `G_A` is the span of those columns. The formula
is then the statement `dim ⋂ i, G_{A i} = max over partitions of ∑ P, |A_P| - (s - 1) k` of the
paper.

The upper bound holds at any points: each `V_k(A i)` lies in `V_k(A_P)` for the part `P`
containing `i`. The lower bound combines the implication from (c) to (b) in Lemma 2.8 of the
paper with the GM-MDS theorem (Theorem 1.7 of arXiv:1803.02523). That implication turns a lower
bound `D` for every partition into multiplicities `δ i` with `∑ i, δ i = D` and `|A_I| + ∑ i ∈ I, δ i ≤ k`. Each `A i` is then padded
with `k - δ i - |A i|` fresh variables, so that its indicator vector has weight `k - δ i`. The
padded vectors satisfy Lovett's property `V*(k)`, so their spaces form a direct sum of dimension
`D` over the larger field of rational functions. That sum lies in the sum of the spaces
`V_k(A i)` over the larger field. Its dimension equals the dimension over `K`, because the
spaces are spanned by polynomials with coefficients in `K`. -/

open Polynomial Module

namespace OpenTanuki.Coding

section UpperBound

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {K : Type*} [Field K]

/-- The upper bound in the intersection formula, valid at any points `a j`: for every partition
`Ps` of `S`, the space spanned by the polynomials of degree less than `k` that vanish at the
points of some `A i` (`i ∈ S`) has dimension at most `∑ P ∈ Ps, (k - |A_P|)`. -/
theorem finrank_iSup_setVec_le {ι : Type*} [DecidableEq ι] (a : σ → K) (k : ℕ)
    (A : ι → Finset σ) (S : Finset ι) {Ps : Finset (Finset ι)} (hPs : IsPartition S Ps) :
    finrank K ↥(⨆ i ∈ S, rootSpace a k (setVec (A i))) ≤
      ∑ P ∈ Ps, (k - (inter A P).card) := by
  have hle : (⨆ i ∈ S, rootSpace a k (setVec (A i))) ≤
      ⨆ P ∈ Ps, rootSpace a k (setVec (inter A P)) := by
    refine iSup₂_le fun i hi => ?_
    obtain ⟨P, hP, hiP⟩ := hPs.exists_mem hi
    exact le_iSup₂_of_le P hP (rootSpace_mono a k (setVec_mono (inter_subset hiP)))
  refine (Submodule.finrank_mono hle).trans ?_
  have := finrank_iSup_rootSpace_le a k (fun P => setVec (inter A P)) Ps
  simpa only [wt_setVec] using this

end UpperBound

section Padding

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]

omit [DecidableEq σ] in
theorem wt_sumElim {τ : Type*} [Fintype τ] (u : σ → ℕ) (w : τ → ℕ) :
    wt (Sum.elim u w) = wt u + wt w := by
  simp [wt, Fintype.sum_sum_type]

omit [DecidableEq σ] in
theorem rootPoly_sumElim_zero {R : Type*} [CommRing R] {τ : Type*} [Fintype τ] (b : σ ⊕ τ → R)
    (u : σ → ℕ) : rootPoly b (Sum.elim u 0) = rootPoly (b ∘ Sum.inl) u := by
  simp [rootPoly, Fintype.prod_sum_type]

/-- The vector of a fresh set of `t i` new coordinates attached to the index `i`. -/
def freshVec {S : Finset ι} {t : ι → ℕ} (i : ι) : Option (Σ i : S, Fin (t i)) → ℕ :=
  fun o => o.elim 0 fun x => if (x.1 : ι) = i then 1 else 0

theorem freshVec_le_one {S : Finset ι} {t : ι → ℕ} (i : ι) (o : Option (Σ i : S, Fin (t i))) :
    freshVec i o ≤ 1 := by
  cases o with
  | none => simp [freshVec]
  | some x => simp only [freshVec, Option.elim_some]; split_ifs <;> simp

theorem wt_freshVec {S : Finset ι} {t : ι → ℕ} {i : ι} (hi : i ∈ S) :
    wt (freshVec (S := S) (t := t) i) = t i := by
  rw [wt, Fintype.sum_option]
  simp only [freshVec, Option.elim_none, Option.elim_some, zero_add]
  rw [Fintype.sum_sigma]
  have h : ∀ x : S, (∑ y : Fin (t x), if ((⟨x, y⟩ : Σ i : S, Fin (t i)).1 : ι) = i then 1 else 0)
      = if (x : ι) = i then t x else 0 := fun x => by
    split_ifs with hx <;> simp [hx]
  rw [Finset.sum_congr rfl fun x _ => h x, Finset.sum_eq_single (⟨i, hi⟩ : S)]
  · simp
  · intro x _ hx
    have : (x : ι) ≠ i := fun h => hx (Subtype.ext h)
    simp [this]
  · simp

end Padding

section Formula

variable {F : Type*} [Field F] {σ ι : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]

/-- The lower bound in the intersection formula for generic points. Let `a_j` (`j ∈ σ`) be the
variables of `F(a_j : j ∈ σ)`, let `A i ⊆ σ` (`i ∈ S`) have at most `k` elements, and let `D` be
at most `∑ P ∈ Ps, (k - |A_P|)` for every partition `Ps` of `S`. Then the polynomials of degree
less than `k` that vanish at all points `a_j` with `j ∈ A i` for some `i ∈ S` span a space of
dimension at least `D`. The proof combines the implication from (c) to (b) in Lemma 2.8 of
arXiv:2206.05256v4 with Theorem 1.7 of arXiv:1803.02523, after padding each `A i` with fresh
variables. -/
theorem le_finrank_iSup_setVec (k : ℕ) (A : ι → Finset σ) (S : Finset ι)
    (hA : ∀ i ∈ S, (A i).card ≤ k) (D : ℕ)
    (hD : ∀ Ps, IsPartition S Ps → D ≤ ∑ P ∈ Ps, (k - (inter A P).card)) :
    D ≤ finrank (FractionRing (MvPolynomial σ F))
      ↥(⨆ i ∈ S, rootSpace (genericPoint F σ) k (setVec (A i))) := by
  rcases S.eq_empty_or_nonempty with hS | hS
  · subst hS
    have h0 : IsPartition (∅ : Finset ι) ∅ := ⟨by simp, by simp, by simp⟩
    have h := hD ∅ h0
    rw [Finset.sum_empty] at h
    omega
  have hDk : D ≤ k := by
    have := hD {S} (IsPartition.single hS)
    simp only [Finset.sum_singleton] at this
    omega
  have hPk : ∀ Ps, IsPartition S Ps → ∀ P ∈ Ps, (inter A P).card ≤ k := fun Ps hPs P hP => by
    obtain ⟨j, hj⟩ := hPs.nonempty P hP
    exact (card_inter_le hj).trans (hA j (hPs.subset hP hj))
  obtain ⟨δ, hδ1, hδ2⟩ := exists_deltaBound_of_partitionBound A (d := k - D) (Nat.sub_le _ _)
    hA (fun Ps hPs => by
      have h := hD Ps hPs
      have h2 := sum_const_sub (s := Ps) (f := fun P => (inter A P).card) (c := k) (hPk Ps hPs)
      omega)
  have hδi : ∀ i ∈ S, (A i).card + δ i ≤ k := fun i hi => by
    have := hδ2 {i} (Finset.singleton_subset_iff.mpr hi) (Finset.singleton_nonempty i)
    simpa [inter_singleton] using this
  -- the padded vectors
  set t : ι → ℕ := fun i => k - δ i - (A i).card with ht
  let v' : ι → σ ⊕ Option (Σ i : S, Fin (t i)) → ℕ := fun i => Sum.elim (setVec (A i)) (freshVec i)
  let base : ι → σ ⊕ Option (Σ i : S, Fin (t i)) → ℕ := fun i => Sum.elim (setVec (A i)) 0
  let S' := S.filter fun i => 1 ≤ δ i
  have hS'S : S' ⊆ S := Finset.filter_subset _ _
  have hwt' : ∀ i ∈ S, wt (v' i) = k - δ i := fun i hi => by
    show wt (Sum.elim (setVec (A i)) (freshVec i)) = k - δ i
    rw [wt_sumElim, wt_setVec, wt_freshVec hi]
    have := hδi i hi
    simp only [ht]
    omega
  have hV : VStar (Sum.inr none : σ ⊕ Option (Σ i : S, Fin (t i))) k v' S' := by
    refine ⟨fun i hi => ?_, fun I hI hne => ?_, fun i _ x _ => ?_⟩
    · have h1 := (Finset.mem_filter.mp hi).2
      have h2 := hδi i (hS'S hi)
      rw [hwt' i (hS'S hi)]
      omega
    · have hsum : ∑ i ∈ I, (k - wt (v' i)) = ∑ i ∈ I, δ i :=
        Finset.sum_congr rfl fun i hi => by
          rw [hwt' i (hS'S (hI hi))]
          have := hδi i (hS'S (hI hi))
          omega
      rw [hsum]
      by_cases hI1 : I.card = 1
      · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hI1
        rw [meet_singleton, Finset.sum_singleton,
          hwt' i (hS'S (hI (Finset.mem_singleton_self i)))]
        have := hδi i (hS'S (hI (Finset.mem_singleton_self i)))
        omega
      · have h2 : 1 < I.card := by have := Finset.card_pos.mpr hne; omega
        obtain ⟨i₁, hi₁, i₂, hi₂, hne12⟩ := Finset.one_lt_card.mp h2
        have hmeet : meet I v' ≤ Sum.elim (setVec (inter A I)) 0 := by
          intro x
          show meet I v' x ≤ Sum.elim (setVec (inter A I)) 0 x
          rcases x with j | o
          · by_cases hj : j ∈ inter A I
            · have h1 : meet I v' (Sum.inl j) ≤ v' i₁ (Sum.inl j) := meet_le v' hi₁ _
              simp only [v', Sum.elim_inl] at h1 ⊢
              simp only [setVec, hj, ite_true]
              exact h1.trans (setVec_le_one _ _)
            · obtain ⟨i, hi, hji⟩ : ∃ i ∈ I, j ∉ A i := by
                by_contra hcon
                push Not at hcon
                exact hj ((mem_inter hne).mpr hcon)
              have h1 : meet I v' (Sum.inl j) ≤ v' i (Sum.inl j) := meet_le v' hi _
              simp only [v', Sum.elim_inl, setVec, hji] at h1
              exact h1.trans (Nat.zero_le _)
          · rcases o with _ | y
            · have h1 : meet I v' (Sum.inr none) ≤ v' i₁ (Sum.inr none) := meet_le v' hi₁ _
              simp only [v', Sum.elim_inr, freshVec, Option.elim_none] at h1
              exact h1.trans (Nat.zero_le _)
            · obtain ⟨i, hi, hyi⟩ : ∃ i ∈ I, (y.1 : ι) ≠ i := by
                by_cases h : (y.1 : ι) = i₁
                · exact ⟨i₂, hi₂, fun h' => hne12 (h.symm.trans h')⟩
                · exact ⟨i₁, hi₁, h⟩
              have h1 : meet I v' (Sum.inr (some y)) ≤ v' i (Sum.inr (some y)) := meet_le v' hi _
              simp only [v', Sum.elim_inr, freshVec, Option.elim_some, hyi] at h1
              exact h1.trans (Nat.zero_le _)
        have hw := wt_mono hmeet
        rw [wt_sumElim, wt_setVec] at hw
        have : wt (0 : Option (Σ i : S, Fin (t i)) → ℕ) = 0 := by simp [wt]
        have h := hδ2 I (hI.trans hS'S) hne
        omega
    · rcases x with j | o
      · exact setVec_le_one _ _
      · exact freshVec_le_one _ _
  have hL := finrank_iSup_rootSpace_of_vStar (F := F) hV
  have hsumS' : ∑ i ∈ S', (k - wt (v' i)) = D := by
    have h1 : ∑ i ∈ S', (k - wt (v' i)) = ∑ i ∈ S', δ i :=
      Finset.sum_congr rfl fun i hi => by
        rw [hwt' i (hS'S hi)]
        have := hδi i (hS'S hi)
        omega
    rw [h1, Finset.sum_filter_of_ne fun i _ h => Nat.one_le_iff_ne_zero.mpr h]
    omega
  set a' := genericPoint F (σ ⊕ Option (Σ i : S, Fin (t i)))
  have hle : (⨆ i ∈ S', rootSpace a' k (v' i)) ≤ ⨆ i ∈ S, rootSpace a' k (base i) := by
    refine iSup₂_le fun i hi => le_iSup₂_of_le i (hS'S hi) (rootSpace_mono a' k ?_)
    intro x
    rcases x with j | o
    · exact le_rfl
    · exact Nat.zero_le _
  have hD' : D ≤ finrank (FractionRing (MvPolynomial (σ ⊕ Option (Σ i : S, Fin (t i))) F)) ↥(⨆ i ∈ S, rootSpace a' k (base i)) := by
    rw [← hsumS', ← hL]
    exact Submodule.finrank_mono hle
  -- change of field back to `F(a_j : j ∈ σ)`
  set ψ := renameFrac F (Sum.inl : σ → σ ⊕ Option (Σ i : S, Fin (t i))) Sum.inl_injective
  set n : ι → ℕ := fun i => k - (A i).card
  have hbase : ∀ i, rootPoly a' (base i) = (rootPoly (genericPoint F σ) (setVec (A i))).map ψ := by
    intro i
    rw [map_rootPoly, rootPoly_sumElim_zero]
    congr 1
    funext j
    exact (renameFrac_genericPoint F _ _ j).symm
  have hwb : ∀ i, wt (base i) = (A i).card := fun i => by
    simp only [base, wt_sumElim, wt_setVec]
    simp [wt]
  have hspan' : (⨆ i ∈ S, rootSpace a' k (base i)) = Submodule.span _ (Set.range fun c =>
      (shiftFamily S n (fun i => rootPoly (genericPoint F σ) (setVec (A i))) c).map ψ) := by
    have : (fun c => (shiftFamily S n (fun i => rootPoly (genericPoint F σ) (setVec (A i))) c).map ψ)
        = shiftFamily S n (fun i => rootPoly a' (base i)) := by
      funext c
      simp only [shiftFamily, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X, hbase]
    rw [this, span_shiftFamily]
    refine iSup_congr fun i => iSup_congr fun _ => ?_
    rw [rootSpace, hwb]
  have hspan : (⨆ i ∈ S, rootSpace (genericPoint F σ) k (setVec (A i))) =
      Submodule.span _ (Set.range
        (shiftFamily S n (fun i => rootPoly (genericPoint F σ) (setVec (A i))))) := by
    rw [span_shiftFamily]
    refine iSup_congr fun i => iSup_congr fun _ => ?_
    rw [rootSpace, wt_setVec]
  rw [hspan', finrank_span_map_eq] at hD'
  rw [hspan]
  exact hD'

/-- The intersection formula for generic Reed-Solomon codes, in dual form: the dual form of the
formula of Lemma 3.1 of arXiv:2206.05256v4, specialized to generic Reed-Solomon codes. Let
`a_j` (`j ∈ σ`) be the variables of
the field `F(a_j : j ∈ σ)` of rational functions over a field `F`, let `k` be a natural number,
and let `A i ⊆ σ` (`i ∈ S`) be sets of at most `k` elements. Write `V_k(A)` for the space of the
polynomials of degree less than `k` that vanish at the points `a_j` with `j ∈ A`. Then the
dimension of `∑ i ∈ S, V_k(A i)` is the minimum, over the partitions `Ps` of `S`, of
`∑ P ∈ Ps, (k - |A_P|)`, where `A_P = ⋂ i ∈ P, A i`. -/
theorem finrank_iSup_setVec_eq_min (k : ℕ) (A : ι → Finset σ) (S : Finset ι)
    (hA : ∀ i ∈ S, (A i).card ≤ k) :
    (∀ Ps, IsPartition S Ps →
      finrank (FractionRing (MvPolynomial σ F))
        ↥(⨆ i ∈ S, rootSpace (genericPoint F σ) k (setVec (A i))) ≤
          ∑ P ∈ Ps, (k - (inter A P).card)) ∧
    ∃ Ps, IsPartition S Ps ∧
      finrank (FractionRing (MvPolynomial σ F))
        ↥(⨆ i ∈ S, rootSpace (genericPoint F σ) k (setVec (A i))) =
          ∑ P ∈ Ps, (k - (inter A P).card) := by
  refine ⟨fun Ps hPs => finrank_iSup_setVec_le _ k A S hPs, ?_⟩
  set V : Set ℕ := {m | ∃ Ps, IsPartition S Ps ∧ m = ∑ P ∈ Ps, (k - (inter A P).card)}
  have hVne : V.Nonempty := ⟨_, _, IsPartition.discrete S, rfl⟩
  obtain ⟨Ps₀, hPs₀, hm⟩ := Nat.sInf_mem hVne
  refine ⟨Ps₀, hPs₀, le_antisymm (finrank_iSup_setVec_le _ k A S hPs₀) ?_⟩
  rw [← hm]
  exact le_finrank_iSup_setVec k A S hA _ fun Ps hPs => Nat.sInf_le ⟨Ps, hPs, rfl⟩

end Formula

end OpenTanuki.Coding
