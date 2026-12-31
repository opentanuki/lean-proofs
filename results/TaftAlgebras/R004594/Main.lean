import Catalogue.TaftAlgebras
import Catalogue.RankHelpers.FiniteInstances
import OpenTanuki.Bilinear.Quantities
import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Field.GeomSum
import OpenTanuki.Catalogue.Rosowski
import OpenTanuki.Complexity.Taylor
import Catalogue.RankHelpers.BilinearQuantities

namespace TaftAlgebras.R004594
open OpenTanuki Catalogue

/-- A homogeneous linear form is a combination of the variables. -/
theorem exists_linear_combination {F : Type*} [Field F] {N : ℕ} {p : MvPolynomial (Fin N) F}
    (hp : p.IsHomogeneous 1) : ∃ g : Fin N → F, ∑ i, g i • MvPolynomial.X i = p := by
  apply (Submodule.mem_span_range_iff_exists_fun F).mp
  rw [← MvPolynomial.homogeneousSubmodule_one_eq_span_X]
  exact hp

/-- The coefficient of `X_v` in a combination of the variables. -/
theorem coeff_linear_combination {F : Type*} [Field F] {N : ℕ} (g : Fin N → F) (v : Fin N) :
    (∑ i, g i • MvPolynomial.X i : MvPolynomial (Fin N) F).coeff (Finsupp.single v 1) = g v := by
  classical
  simp [MvPolynomial.coeff_X, Finsupp.single_left_inj one_ne_zero]

/-- A linear form whose coefficient at `X_v` is zero does not change when `X_v` is set to zero. -/
theorem aeval_update_zero {F : Type*} [Field F] {N : ℕ} {p : MvPolynomial (Fin N) F}
    (hp : p.IsHomogeneous 1) (v : Fin N) (hv : p.coeff (Finsupp.single v 1) = 0) :
    MvPolynomial.aeval (Function.update MvPolynomial.X v 0) p = p := by
  classical
  obtain ⟨g, rfl⟩ := exists_linear_combination hp
  rw [coeff_linear_combination] at hv
  simp only [map_sum, map_smul, MvPolynomial.aeval_X]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i = v
  · subst hi
    simp [hv]
  · rw [Function.update_of_ne hi]

/-- A smaller set of polynomials needs no more products. -/
theorem quadraticSpan_mono {F : Type*} [Field F] {N s : ℕ} {S T : Set (MvPolynomial (Fin N) F)}
    (h : StraightLine.QuadraticSpan T s) (hST : S ⊆ T) : StraightLine.QuadraticSpan S s := by
  obtain ⟨a, b, ha, hb, hT⟩ := h
  exact ⟨a, b, ha, hb, hST.trans hT⟩

/-- Elimination of one variable for a set of polynomials: if some member depends on `X_v`, a factor
of one product involves `X_v`, and substituting for `X_v` the solution of that factor vanishing
removes one product. The substitution fixes every other variable. -/
theorem quadraticSpan_drop {F : Type*} [Field F] {N s : ℕ} {S : Set (MvPolynomial (Fin N) F)}
    (hq : StraightLine.QuadraticSpan S (s + 1)) (v : Fin N)
    (hdep : ∃ g ∈ S, MvPolynomial.aeval (Function.update MvPolynomial.X v 0) g ≠ g) :
    ∃ L : Fin N → MvPolynomial (Fin N) F, (∀ i, (L i).IsHomogeneous 1) ∧
      (∀ i, i ≠ v → L i = MvPolynomial.X i) ∧
      StraightLine.QuadraticSpan (MvPolynomial.aeval L '' S) s := by
  classical
  obtain ⟨a, b, ha, hb, hspan⟩ := hq
  have hex : ∃ t, (a t).coeff (Finsupp.single v 1) ≠ 0 ∨ (b t).coeff (Finsupp.single v 1) ≠ 0 := by
    by_contra hcon
    simp only [not_exists, not_or, not_not] at hcon
    obtain ⟨g, hg, ho⟩ := hdep
    apply ho
    have hfix : ∀ p ∈ Submodule.span F (Set.range fun t => a t * b t),
        MvPolynomial.aeval (Function.update MvPolynomial.X v 0) p = p := by
      intro p hp
      induction hp using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨t, rfl⟩ := hx
        rw [map_mul, aeval_update_zero (ha t) v (hcon t).1, aeval_update_zero (hb t) v (hcon t).2]
      | zero => simp
      | add x y _ _ hx hy => rw [map_add, hx, hy]
      | smul c x _ hx => rw [map_smul, hx]
    exact hfix _ (hspan hg)
  obtain ⟨t0, ht0⟩ := hex
  obtain ⟨c0, hc0, hκ, hkill⟩ : ∃ c0 : MvPolynomial (Fin N) F, c0.IsHomogeneous 1 ∧
      c0.coeff (Finsupp.single v 1) ≠ 0 ∧
      ∀ L : Fin N → MvPolynomial (Fin N) F, MvPolynomial.aeval L c0 = 0 →
        MvPolynomial.aeval L (a t0 * b t0) = 0 := by
    rcases ht0 with h | h
    · exact ⟨a t0, ha t0, h, fun L hL => by rw [map_mul, hL, zero_mul]⟩
    · exact ⟨b t0, hb t0, h, fun L hL => by rw [map_mul, hL, mul_zero]⟩
  set κ := c0.coeff (Finsupp.single v 1)
  let L : Fin N → MvPolynomial (Fin N) F :=
    Function.update MvPolynomial.X v (MvPolynomial.X v - MvPolynomial.C κ⁻¹ * c0)
  have hLi : ∀ i, i ≠ v → L i = MvPolynomial.X i := fun i hi => Function.update_of_ne hi _ _
  have hLhom : ∀ i, (L i).IsHomogeneous 1 := by
    intro i
    by_cases hi : i = v
    · subst hi
      simp only [L, Function.update_self]
      exact (MvPolynomial.isHomogeneous_X F _).sub (hc0.C_mul _)
    · rw [hLi i hi]
      exact MvPolynomial.isHomogeneous_X F _
  have hc0L : MvPolynomial.aeval L c0 = 0 := by
    obtain ⟨g0, hg0⟩ := exists_linear_combination hc0
    have hgv : g0 v = κ := by rw [← coeff_linear_combination g0 v, hg0]
    have hsum : MvPolynomial.aeval L c0 = c0 + g0 v • (L v - MvPolynomial.X v) := by
      conv_lhs => rw [← hg0]
      simp only [map_sum, map_smul, MvPolynomial.aeval_X]
      have : ∀ i, g0 i • L i = g0 i • MvPolynomial.X i +
          (if i = v then g0 v • (L v - MvPolynomial.X v) else 0) := by
        intro i
        by_cases hi : i = v
        · subst hi; simp [smul_sub]
        · simp [hi, hLi i hi]
      rw [Finset.sum_congr rfl fun i _ => this i, Finset.sum_add_distrib, hg0,
        Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true]
    rw [hsum, hgv]
    simp only [L, Function.update_self, sub_sub_cancel_left, smul_neg]
    rw [MvPolynomial.smul_eq_C_mul, ← mul_assoc, ← MvPolynomial.C_mul, mul_inv_cancel₀ hκ,
      MvPolynomial.C_1, one_mul, add_neg_cancel]
  have h0 := hkill L hc0L
  refine ⟨L, hLhom, hLi, fun j => MvPolynomial.aeval L (a (t0.succAbove j)),
    fun j => MvPolynomial.aeval L (b (t0.succAbove j)), fun j => ?_, fun j => ?_, ?_⟩
  · simpa only [mul_one] using (ha _).aeval L hLhom
  · simpa only [mul_one] using (hb _).aeval L hLhom
  · rintro _ ⟨g, hg, rfl⟩
    have hm := Submodule.mem_map_of_mem (f := (MvPolynomial.aeval L).toLinearMap) (hspan hg)
    rw [Submodule.map_span, ← Set.range_comp] at hm
    refine Submodule.span_le.mpr ?_ hm
    rintro _ ⟨t, rfl⟩
    simp only [Function.comp_apply, AlgHom.toLinearMap_apply]
    by_cases ht : t = t0
    · subst ht
      rw [h0]
      exact Submodule.zero_mem _
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq ht
      rw [map_mul]
      exact Submodule.subset_span ⟨j, rfl⟩

/-- A set containing a nonzero polynomial needs a product. -/
theorem quadraticSpan_pos {F : Type*} [Field F] {N s : ℕ} {S : Set (MvPolynomial (Fin N) F)}
    (hq : StraightLine.QuadraticSpan S s) {g : MvPolynomial (Fin N) F} (hg : g ∈ S) (h0 : g ≠ 0) :
    ∃ s', s = s' + 1 := by
  rcases s with _ | s
  · obtain ⟨a, b, -, -, hs⟩ := hq
    have h := hs hg
    simp only [Set.range_eq_empty, Submodule.span_empty] at h
    exact absurd ((Submodule.mem_bot F).mp h) h0
  · exact ⟨s, rfl⟩

/-- Removing a member that depends on `X_w`, when no other member involves `X_w`, removes a
product. -/
theorem quadraticSpan_drop_one {F : Type*} [Field F] {N s : ℕ} {S : Set (MvPolynomial (Fin N) F)}
    {g0 : MvPolynomial (Fin N) F} (hq : StraightLine.QuadraticSpan (insert g0 S) s) (w : Fin N)
    (hdep : MvPolynomial.aeval (Function.update MvPolynomial.X w 0) g0 ≠ g0)
    (hfix : ∀ L : Fin N → MvPolynomial (Fin N) F, (∀ i, i ≠ w → L i = MvPolynomial.X i) →
      ∀ g ∈ S, MvPolynomial.aeval L g = g) :
    ∃ s', s = s' + 1 ∧ StraightLine.QuadraticSpan S s' := by
  obtain ⟨s', rfl⟩ := quadraticSpan_pos hq (Set.mem_insert g0 S) (fun h => hdep (by rw [h, map_zero]))
  obtain ⟨L, -, hLi, hq'⟩ := quadraticSpan_drop hq w ⟨g0, Set.mem_insert g0 S, hdep⟩
  refine ⟨s', rfl, quadraticSpan_mono hq' fun g hg => ⟨g, Set.mem_insert_of_mem _ hg, ?_⟩⟩
  exact hfix L hLi g hg

/-- Elimination of two variables `X_v` and `X_w` that occur in no other member, from a member
with the terms `X_p X_w` and `c X_v X_q`: two products fewer suffice for the other members. -/
theorem quadraticSpan_drop_two {F : Type*} [Field F] {N s : ℕ} {S : Set (MvPolynomial (Fin N) F)}
    {g0 : MvPolynomial (Fin N) F} (hq : StraightLine.QuadraticSpan (insert g0 S) s)
    (v w p q : Fin N) (hvw : v ≠ w) (hpv : p ≠ v) (hpw : p ≠ w) (hqv : q ≠ v) (hqw : q ≠ w)
    (hpq : p ≠ q) (c : F) (hc : c ≠ 0) (R : MvPolynomial (Fin N) F)
    (hg0 : g0 = MvPolynomial.X p * MvPolynomial.X w + c • (MvPolynomial.X v * MvPolynomial.X q) + R)
    (hfix : ∀ L : Fin N → MvPolynomial (Fin N) F, (∀ i, i ≠ v → i ≠ w → L i = MvPolynomial.X i) →
      MvPolynomial.aeval L R = R ∧ ∀ g ∈ S, MvPolynomial.aeval L g = g) :
    ∃ s', s = s' + 2 ∧ StraightLine.QuadraticSpan S s' := by
  classical
  have hXX (a b : Fin N) : (MvPolynomial.X a * MvPolynomial.X b : MvPolynomial (Fin N) F) ≠ 0 :=
    mul_ne_zero (MvPolynomial.X_ne_zero a) (MvPolynomial.X_ne_zero b)
  have hv0 : MvPolynomial.aeval (Function.update MvPolynomial.X v 0) g0 =
      MvPolynomial.X p * MvPolynomial.X w + R := by
    have hR := (hfix (Function.update MvPolynomial.X v 0) fun i hi _ => Function.update_of_ne hi _ _).1
    rw [hg0, map_add, map_add, hR, map_smul, map_mul, map_mul]
    simp [Function.update_of_ne hpv, Function.update_of_ne hvw.symm, Function.update_of_ne hqv]
  have hdep1 : MvPolynomial.aeval (Function.update MvPolynomial.X v 0) g0 ≠ g0 := by
    rw [hv0, hg0]
    intro h
    have h' : c • (MvPolynomial.X v * MvPolynomial.X q : MvPolynomial (Fin N) F) = 0 := by
      linear_combination h.symm
    exact (smul_ne_zero hc (hXX v q)) h'
  obtain ⟨s1, rfl⟩ := quadraticSpan_pos hq (Set.mem_insert g0 S)
    (fun h => hdep1 (by rw [h, map_zero]))
  obtain ⟨L1, hL1, hL1i, hq1⟩ := quadraticSpan_drop hq v ⟨g0, Set.mem_insert g0 S, hdep1⟩
  have hS1 : MvPolynomial.aeval L1 '' insert g0 S = insert (MvPolynomial.aeval L1 g0) S := by
    rw [Set.image_insert_eq]
    congr 1
    ext g
    constructor
    · rintro ⟨g', hg', rfl⟩
      rwa [(hfix L1 fun i hi _ => hL1i i hi).2 g' hg']
    · intro hg
      exact ⟨g, hg, (hfix L1 fun i hi _ => hL1i i hi).2 g hg⟩
  rw [hS1] at hq1
  have hg1 : MvPolynomial.aeval L1 g0 =
      MvPolynomial.X p * MvPolynomial.X w + c • (L1 v * MvPolynomial.X q) + R := by
    have hR := (hfix L1 fun i hi _ => hL1i i hi).1
    rw [hg0, map_add, map_add, hR, map_smul, map_mul, map_mul, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, MvPolynomial.aeval_X, MvPolynomial.aeval_X, hL1i p hpv, hL1i w hvw.symm,
      hL1i q hqv]
  have hdep2 : MvPolynomial.aeval (Function.update MvPolynomial.X w 0)
      (MvPolynomial.aeval L1 g0) ≠ MvPolynomial.aeval L1 g0 := by
    intro h
    rw [hg1] at h
    have hR := (hfix (Function.update MvPolynomial.X w 0) fun i _ hi => Function.update_of_ne hi _ _).1
    rw [map_add, map_add, hR, map_smul, map_mul, map_mul] at h
    simp only [MvPolynomial.aeval_X, Function.update_self, Function.update_of_ne hpw,
      Function.update_of_ne hqw, mul_zero, zero_add] at h
    have h2 := congrArg (MvPolynomial.aeval (R := F)
      (Function.update (MvPolynomial.X : Fin N → MvPolynomial (Fin N) F) q 0)) h
    simp only [map_add, map_smul, map_mul, MvPolynomial.aeval_X, Function.update_self, mul_zero,
      smul_zero, zero_add, add_zero, Function.update_of_ne hpq, Function.update_of_ne hqw.symm] at h2
    have h4 : (MvPolynomial.X p * MvPolynomial.X w : MvPolynomial (Fin N) F) = 0 := by
      linear_combination -h2
    exact hXX p w h4
  obtain ⟨s2, hs2, hq2⟩ := quadraticSpan_drop_one hq1 w hdep2
    (fun L hL g hg => (hfix L fun i _ hi => hL i hi).2 g hg)
  exact ⟨s2, by omega, hq2⟩

/-- A program with `c` products for quadratic forms gives a quadratic algorithm with `c`
products. -/
theorem quadraticComplexity_le_multiplicativeComplexity {F : Type*} [Field F] {m n k : ℕ}
    (T : Tensor m n k F) :
    StraightLine.quadraticComplexity T.bilinearPolynomial ≤
      StraightLine.multiplicativeComplexity T.bilinearPolynomial := by
  obtain ⟨l, P, outs, hP, hcost⟩ := (Nat.sInf_mem (T.exists_computableWithin_bilinearPolynomial
    StraightLine.Costs.multiplicative) : StraightLine.ComputableWithin
      StraightLine.Costs.multiplicative T.bilinearPolynomial
      (StraightLine.multiplicativeComplexity T.bilinearPolynomial))
  obtain ⟨a, b, ha, hb, hspan⟩ := P.exists_quadraticProducts
  refine (StraightLine.quadraticComplexity_le ⟨a, b, ha, hb, fun o => ?_⟩).trans hcost
  have h := hspan (outs o)
  rwa [hP o, MvPolynomial.homogeneousComponent_of_mem (T.bilinearPolynomial_isHomogeneous o)] at h

/-- The output `(k, J)` of multiplication in the path basis of a Taft algebra: the paths of
length `J` starting at the vertex `k` of a cycle of length `n`,
`∑_{j ≤ J} x_{k,j} y_{k+j,J-j}`, the variables `x k j` and `y k j` being the coordinates of the
path of length `j` starting at `k`. -/
noncomputable def pathEnt {F : Type*} [Field F] {M : ℕ} (n : ℕ) (x y : Fin n → Fin n → Fin M)
    (k J : Fin n) : MvPolynomial (Fin M) F :=
  ∑ j ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) ≤ J),
    MvPolynomial.X (x k j) * MvPolynomial.X (y ⟨((k : ℕ) + j) % n,
      Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩ ⟨(J : ℕ) - j, by omega⟩)

/-- Every quadratic algorithm for the outputs of multiplication in the path basis uses
`2 |A| + |D|` products for the outputs of the pairs `(k, J)` with `J ≥ 1` in `A` and `(k, 0)` with
`k ∈ D`: the output of a longest path loses two products when `x_{k,J}` and `y_{k,J}` are
eliminated, and each output `x_{k,0} y_{k,0}` loses one. -/
theorem le_path {F : Type*} [Field F] {M : ℕ} (n : ℕ) (x y : Fin n → Fin n → Fin M)
    (hx : Function.Injective (fun q : Fin n × Fin n => x q.1 q.2))
    (hy : Function.Injective (fun q : Fin n × Fin n => y q.1 q.2))
    (hxy : ∀ k j k' j', x k j ≠ y k' j') :
    ∀ (A : Finset (Fin n × Fin n)), (∀ q ∈ A, (q.2 : ℕ) ≠ 0) →
    ∀ (D : Finset (Fin n)) (s : ℕ), StraightLine.QuadraticSpan
      ({g | ∃ k ∈ D, ∃ h : 0 < n, g = pathEnt (F := F) n x y k ⟨0, h⟩} ∪
        {g | ∃ q ∈ A, g = pathEnt (F := F) n x y q.1 q.2}) s →
      2 * A.card + D.card ≤ s := by
  classical
  have hxe : ∀ k j k' j', x k j = x k' j' → k = k' ∧ j = j' := fun k j k' j' h => by
    have := hx (a₁ := (k, j)) (a₂ := (k', j')) h
    simpa using this
  have hye : ∀ k j k' j', y k j = y k' j' → k = k' ∧ j = j' := fun k j k' j' h => by
    have := hy (a₁ := (k, j)) (a₂ := (k', j')) h
    simpa using this
  have hdiag : ∀ (k : Fin n) (h : 0 < n), pathEnt (F := F) n x y k ⟨0, h⟩ =
      MvPolynomial.X (x k ⟨0, h⟩) * MvPolynomial.X (y k ⟨0, h⟩) := by
    intro k h
    have hs : Finset.univ.filter (fun j : Fin n => (j : ℕ) ≤ (⟨0, h⟩ : Fin n)) = {⟨0, h⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      constructor
      · intro hj; exact Nat.le_zero.mp hj
      · intro hj; omega
    simp only [pathEnt, hs, Finset.sum_singleton]
    congr 3
    · ext; simp [Nat.mod_eq_of_lt k.isLt]
  intro A
  induction A using Finset.strongInduction with
  | H A ih =>
    intro hA D s hq
    by_cases hAe : A = ∅
    · subst hAe
      simp only [Finset.card_empty, mul_zero, zero_add]
      clear ih hA
      induction D using Finset.induction_on generalizing s with
      | empty => simp
      | insert k D hkD ihD =>
        have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
        have hset : ({g | ∃ k' ∈ insert k D, ∃ h : 0 < n, g = pathEnt (F := F) n x y k' ⟨0, h⟩} ∪
            {g | ∃ q ∈ (∅ : Finset (Fin n × Fin n)), g = pathEnt (F := F) n x y q.1 q.2}) =
            insert (pathEnt (F := F) n x y k ⟨0, hn⟩)
              ({g | ∃ k' ∈ D, ∃ h : 0 < n, g = pathEnt (F := F) n x y k' ⟨0, h⟩} ∪
                {g | ∃ q ∈ (∅ : Finset (Fin n × Fin n)), g = pathEnt (F := F) n x y q.1 q.2}) := by
          ext g
          simp only [Set.mem_union, Set.mem_ofPred_eq, Finset.mem_insert, Set.mem_insert_iff,
            Finset.notMem_empty, false_and, exists_false, or_false]
          constructor
          · rintro ⟨k', rfl | hk', h, rfl⟩
            · exact Or.inl rfl
            · exact Or.inr ⟨k', hk', h, rfl⟩
          · rintro (rfl | ⟨k', hk', h, rfl⟩)
            · exact ⟨k, Or.inl rfl, hn, rfl⟩
            · exact ⟨k', Or.inr hk', h, rfl⟩
        rw [hset] at hq
        obtain ⟨s', rfl, hq'⟩ := quadraticSpan_drop_one hq (y k ⟨0, hn⟩) (by
            rw [hdiag, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X, Function.update_self,
              mul_zero]
            exact (mul_ne_zero (MvPolynomial.X_ne_zero _) (MvPolynomial.X_ne_zero _)).symm)
          (by
            rintro L hL g (⟨k', hk', h, rfl⟩ | ⟨q, hq, _⟩)
            · rw [hdiag, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
                hL _ (hxy _ _ _ _), hL _ (fun he => hkD ((hye _ _ _ _ he).1 ▸ hk'))]
            · exact absurd hq (Finset.notMem_empty q))
        have := ihD s' hq'
        rw [Finset.card_insert_of_notMem hkD]
        omega
    · obtain ⟨q, hqA, hmax⟩ := Finset.exists_max_image A (fun q => (q.2 : ℕ))
        (Finset.nonempty_iff_ne_empty.mpr hAe)
      obtain ⟨k, J⟩ := q
      have hJ : (J : ℕ) ≠ 0 := hA _ hqA
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
      let kJ : Fin n := ⟨((k : ℕ) + J) % n, Nat.mod_lt _ hn⟩
      have hset : ({g | ∃ k' ∈ D, ∃ h : 0 < n, g = pathEnt (F := F) n x y k' ⟨0, h⟩} ∪
          {g | ∃ q ∈ A, g = pathEnt (F := F) n x y q.1 q.2}) =
          insert (pathEnt (F := F) n x y k J)
            ({g | ∃ k' ∈ D, ∃ h : 0 < n, g = pathEnt (F := F) n x y k' ⟨0, h⟩} ∪
              {g | ∃ q ∈ A.erase (k, J), g = pathEnt (F := F) n x y q.1 q.2}) := by
        ext g
        simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_insert_iff, Finset.mem_erase]
        constructor
        · rintro (h | ⟨q, hq, rfl⟩)
          · exact Or.inr (Or.inl h)
          · by_cases hqe : q = (k, J)
            · exact Or.inl (by rw [hqe])
            · exact Or.inr (Or.inr ⟨q, ⟨hqe, hq⟩, rfl⟩)
        · rintro (rfl | h | ⟨q, ⟨_, hq⟩, rfl⟩)
          · exact Or.inr ⟨(k, J), hqA, rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨q, hq, rfl⟩
      rw [hset] at hq
      let z : Fin n := ⟨0, hn⟩
      have hz : z ∈ Finset.univ.filter (fun j : Fin n => (j : ℕ) ≤ J) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, z]
        exact Nat.zero_le _
      have hJm : J ∈ (Finset.univ.filter (fun j : Fin n => (j : ℕ) ≤ J)).erase z := by
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, le_refl, and_true]
        intro h; exact hJ (by rw [h])
      have hsplit : pathEnt (F := F) n x y k J =
          MvPolynomial.X (x k z) * MvPolynomial.X (y k J) +
            (1 : F) • (MvPolynomial.X (x k J) * MvPolynomial.X (y kJ z)) +
            ∑ j ∈ ((Finset.univ.filter (fun j : Fin n => (j : ℕ) ≤ J)).erase z).erase J,
              MvPolynomial.X (x k j) * MvPolynomial.X (y ⟨((k : ℕ) + j) % n, Nat.mod_lt _ hn⟩
                ⟨(J : ℕ) - j, by omega⟩) := by
        unfold pathEnt
        rw [← Finset.add_sum_erase _ _ hz, ← Finset.add_sum_erase _ _ hJm, one_smul, add_assoc]
        have e1 : (⟨((k : ℕ) + z) % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt)⟩ :
            Fin n) = k := Fin.ext (by simp [z, Nat.mod_eq_of_lt k.isLt])
        have e2 : (⟨(J : ℕ) - z, by omega⟩ : Fin n) = J := Fin.ext (by simp [z])
        have e3 : (⟨(J : ℕ) - J, by omega⟩ : Fin n) = z := Fin.ext (by simp [z])
        rw [e1, e2, e3]
      obtain ⟨s', rfl, hq'⟩ := quadraticSpan_drop_two hq (x k J) (y k J) (x k z) (y kJ z)
        (hxy _ _ _ _)
        (fun h => hJ (by have := (hxe _ _ _ _ h).2; rw [← this]))
        (hxy _ _ _ _)
        (fun h => hxy _ _ _ _ h.symm)
        (fun h => hJ (by have := (hye _ _ _ _ h).2; rw [← this]))
        (hxy _ _ _ _)
        (1 : F) one_ne_zero _ hsplit (by
          intro L hL
          refine ⟨?_, ?_⟩
          · rw [map_sum]
            refine Finset.sum_congr rfl fun j hj => ?_
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            obtain ⟨hjJ, hjz, hjle⟩ := hj
            rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
              hL _ (fun h => hjJ (hxe _ _ _ _ h).2) (hxy _ _ _ _),
              hL _ (fun h => hxy _ _ _ _ h.symm) (fun h => hjz (by
                have := congrArg Fin.val (hye _ _ _ _ h).2
                simp only [Fin.ext_iff, z] at this ⊢
                omega))]
          · rintro g (⟨k', hk', h, rfl⟩ | ⟨⟨k', J'⟩, hq', rfl⟩)
            · rw [hdiag, map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X,
                hL _ (fun he => hJ (by
                  have := congrArg Fin.val (hxe _ _ _ _ he).2
                  simp only at this; omega)) (hxy _ _ _ _),
                hL _ (fun he => hxy _ _ _ _ he.symm) (fun he => hJ (by
                  have := congrArg Fin.val (hye _ _ _ _ he).2
                  simp only at this; omega))]
            · simp only [Finset.mem_erase] at hq'
              obtain ⟨hqne, hqA'⟩ := hq'
              have hm : (J' : ℕ) ≤ J := hmax _ hqA'
              change MvPolynomial.aeval L (pathEnt (F := F) n x y k' J') = pathEnt (F := F) n x y k' J'
              unfold pathEnt
              rw [map_sum]
              refine Finset.sum_congr rfl fun j hj => ?_
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.aeval_X]
              congr 1
              · apply hL
                · intro h
                  obtain ⟨h1, h2⟩ := hxe _ _ _ _ h
                  have hJJ : (J' : ℕ) = J := by
                    have := congrArg Fin.val h2; omega
                  exact hqne (Prod.ext h1 (Fin.ext hJJ))
                · exact hxy _ _ _ _
              · apply hL
                · exact fun h => hxy _ _ _ _ h.symm
                · intro h
                  obtain ⟨h1, h2⟩ := hye _ _ _ _ h
                  have hv := congrArg Fin.val h2
                  simp only at hv
                  have hj0 : (j : ℕ) = 0 := by omega
                  have hk : k' = k := by
                    have := congrArg Fin.val h1
                    simp only [hj0, add_zero, Nat.mod_eq_of_lt k'.isLt] at this
                    exact Fin.ext this
                  have hJJ : (J' : ℕ) = J := by omega
                  exact hqne (Prod.ext hk (Fin.ext hJJ)))
      have hsub : A.erase (k, J) ⊂ A := Finset.erase_ssubset hqA
      have := ih _ hsub (fun q hq => hA q (Finset.mem_of_mem_erase hq)) D s' hq'
      rw [Finset.card_erase_of_mem hqA] at this
      have hpos : 0 < A.card := Finset.card_pos.mpr ⟨_, hqA⟩
      omega

/-- Orthogonality of the powers of a primitive `n`-th root of unity. -/
theorem sum_pow_mul_eq {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (d : ℕ) :
    ∑ i : Fin n, ζ ^ ((i : ℕ) * d) = if n ∣ d then (n : ℂ) else 0 := by
  rw [Fin.sum_univ_eq_sum_range (fun i => ζ ^ (i * d)) n]
  simp only [mul_comm _ d, pow_mul]
  split_ifs with h
  · have : ζ ^ d = 1 := (hζ.pow_eq_one_iff_dvd d).mpr h
    simp [this]
  · have h1 : ζ ^ d ≠ 1 := fun he => h ((hζ.pow_eq_one_iff_dvd d).mp he)
    have h2 : (ζ ^ d) ^ n = 1 := by rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
    rw [geom_sum_eq h1, h2, sub_self, zero_div]

theorem pow_eq_of_mod {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) {a b : ℕ} (h : a % n = b % n) :
    ζ ^ a = ζ ^ b := by
  rw [← Nat.mod_add_div a n, ← Nat.mod_add_div b n, pow_add, pow_add, pow_mul, pow_mul,
    hζ.pow_eq_one, one_pow, one_pow, h]

/-- The change of basis from `g^i x^j` to the paths `e_k x^j`, where
`e_k = (1/n) ∑_i ζ^(-ik) g^i` are the primitive idempotents of the group algebra of `g`. -/
noncomputable def taftP (n : ℕ) (ζ : ℂ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := fun A B =>
  if B.2 = A.2 then ζ ^ ((n - 1) * ((B.1 : ℕ) * A.1)) * (n : ℂ)⁻¹ else 0

/-- The coordinates in the paths `e_k x^J` of a vector given in the basis `g^a x^J`:
`g^a = ∑_k ζ^(ak) e_k`. -/
noncomputable def taftS (n : ℕ) (ζ : ℂ) : Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := fun C D =>
  if D.2 = C.2 then ζ ^ ((D.1 : ℕ) * C.1) else 0

/-- The structure constants of the Taft algebra on pairs `(i, j)` standing for `g^i x^j`. -/
noncomputable def taftT (n : ℕ) (ζ : ℂ) (a b c : Fin n × Fin n) : ℂ :=
  if ((a.1 : ℕ) + b.1) % n = c.1 ∧ (a.2 : ℕ) + b.2 = c.2 then ζ ^ ((a.2 : ℕ) * b.1) else 0

/-- The structure constants in the path basis: `(e_k x^j)(e_l x^m) = e_k x^(j+m)` when
`l = k + j` modulo `n` and `j + m < n`. -/
def taftU (n : ℕ) (a b c : Fin n × Fin n) : ℂ :=
  if (b.1 : ℕ) = ((a.1 : ℕ) + a.2) % n ∧ c.1 = a.1 ∧ (c.2 : ℕ) = a.2 + b.2 then 1 else 0

/-- In the path basis, the Taft algebra has the structure constants `taftU`. -/
theorem taft_change {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n)
    (A B C : Fin n × Fin n) :
    ∑ q1, taftP n ζ A q1 * ∑ q2, taftP n ζ B q2 * ∑ q3, taftS n ζ C q3 * taftT n ζ q1 q2 q3 =
      taftU n A B C := by
  classical
  obtain ⟨k, j⟩ := A
  obtain ⟨l, m⟩ := B
  obtain ⟨k', J⟩ := C
  -- collapse the sums over the powers of `x`
  have hinner : ∀ i1 j1 i2 j2 : Fin n, ∑ q3 : Fin n × Fin n, taftS n ζ (k', J) q3 *
      taftT n ζ (i1, j1) (i2, j2) q3 =
      if (j1 : ℕ) + j2 = J then ζ ^ ((((i1 : ℕ) + i2) % n) * k') * ζ ^ ((j1 : ℕ) * i2) else 0 := by
    intro i1 j1 i2 j2
    rw [Fintype.sum_prod_type]
    simp only [taftS, taftT, ite_mul, zero_mul]
    rw [Finset.sum_eq_single ⟨((i1 : ℕ) + i2) % n, Nat.mod_lt _ hn⟩]
    · rw [Finset.sum_eq_single J]
      · by_cases h : (j1 : ℕ) + j2 = J <;> simp [h]
      · intro J' _ hJ'
        simp [hJ']
      · simp
    · intro a _ ha
      refine Finset.sum_eq_zero fun J' _ => ?_
      have : ¬(((i1 : ℕ) + i2) % n = a) := fun h' => ha (Fin.ext h'.symm)
      simp [this]
    · simp
  simp only [hinner]
  -- collapse the sums over the powers of `x` in the inputs
  have houter : ∀ (f : Fin n × Fin n → ℂ), ∑ q1 : Fin n × Fin n, taftP n ζ (k, j) q1 * f q1 =
      ∑ i1 : Fin n, ζ ^ ((n - 1) * ((i1 : ℕ) * k)) * (n : ℂ)⁻¹ * f (i1, j) := by
    intro f
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i1 _ => ?_
    rw [Finset.sum_eq_single j]
    · simp [taftP]
    · intro j1 _ hj1; simp [taftP, hj1]
    · simp
  have houter2 : ∀ (f : Fin n × Fin n → ℂ), ∑ q2 : Fin n × Fin n, taftP n ζ (l, m) q2 * f q2 =
      ∑ i2 : Fin n, ζ ^ ((n - 1) * ((i2 : ℕ) * l)) * (n : ℂ)⁻¹ * f (i2, m) := by
    intro f
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun i2 _ => ?_
    rw [Finset.sum_eq_single m]
    · simp [taftP]
    · intro j2 _ hj2; simp [taftP, hj2]
    · simp
  rw [houter]
  simp only [houter2]
  by_cases hJ : (j : ℕ) + m = J
  · simp only [hJ, ite_true]
    have hexp : ∀ i1 i2 : Fin n, ζ ^ ((n - 1) * ((i1 : ℕ) * k)) * (n : ℂ)⁻¹ *
        (ζ ^ ((n - 1) * ((i2 : ℕ) * l)) * (n : ℂ)⁻¹ *
          (ζ ^ ((((i1 : ℕ) + i2) % n) * k') * ζ ^ ((j : ℕ) * i2))) =
        (n : ℂ)⁻¹ * (n : ℂ)⁻¹ * (ζ ^ ((i1 : ℕ) * (k' + (n - 1) * k)) *
          ζ ^ ((i2 : ℕ) * (k' + (n - 1) * l + j))) := by
      intro i1 i2
      have hm : ζ ^ ((((i1 : ℕ) + i2) % n) * k') = ζ ^ (((i1 : ℕ) + i2) * k') :=
        pow_eq_of_mod hζ (Nat.mod_mul_mod _ _ _)
      have he' : ζ ^ ((i1 : ℕ) * (k' + (n - 1) * k)) * ζ ^ ((i2 : ℕ) * (k' + (n - 1) * l + j)) =
          ζ ^ ((n - 1) * ((i1 : ℕ) * k)) * ζ ^ ((n - 1) * ((i2 : ℕ) * l)) *
            (ζ ^ (((i1 : ℕ) + i2) * k') * ζ ^ ((j : ℕ) * i2)) := by
        simp only [← pow_add]
        congr 1
        ring
      rw [hm, he']
      ring
    have hsum : ∑ i1 : Fin n, ζ ^ ((n - 1) * ((i1 : ℕ) * k)) * (n : ℂ)⁻¹ *
        ∑ i2 : Fin n, ζ ^ ((n - 1) * ((i2 : ℕ) * l)) * (n : ℂ)⁻¹ *
          (ζ ^ ((((i1 : ℕ) + i2) % n) * k') * ζ ^ ((j : ℕ) * i2)) =
        (n : ℂ)⁻¹ * (n : ℂ)⁻¹ * ((∑ i1 : Fin n, ζ ^ ((i1 : ℕ) * (k' + (n - 1) * k))) *
          (∑ i2 : Fin n, ζ ^ ((i2 : ℕ) * (k' + (n - 1) * l + j)))) := by
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i1 _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i2 _ => ?_
      rw [hexp]
    rw [hsum, sum_pow_mul_eq hζ, sum_pow_mul_eq hζ]
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hsub : (n - 1) * n + n = n * n := by
      have : n - 1 + 1 = n := Nat.sub_add_cancel hn
      calc (n - 1) * n + n = (n - 1 + 1) * n := by ring
        _ = n * n := by rw [this]
    have hd1 : n ∣ (k' : ℕ) + (n - 1) * k ↔ k' = k := by
      have e : (k' : ℕ) + (n - 1) * k + k = k' + n * k := by
        have : (n - 1) * (k : ℕ) + k = n * k := by
          have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
          calc (n - 1) * (k : ℕ) + k = (n - 1 + 1) * k := by ring
            _ = n * k := by rw [h1]
        omega
      constructor
      · rintro ⟨c, hc⟩
        have h1 : ((k' : ℕ) + n * k) % n = (n * c + k) % n := by rw [← e, hc]
        rw [Nat.add_mul_mod_self_left, Nat.mul_add_mod, Nat.mod_eq_of_lt k'.isLt,
          Nat.mod_eq_of_lt k.isLt] at h1
        exact Fin.ext h1
      · rintro rfl
        refine ⟨k', ?_⟩
        have : (n - 1) * (k' : ℕ) + k' = n * k' := by
          have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
          calc (n - 1) * (k' : ℕ) + k' = (n - 1 + 1) * k' := by ring
            _ = n * k' := by rw [h1]
        omega
    have hd2 : n ∣ (k' : ℕ) + (n - 1) * l + j ↔ (l : ℕ) = ((k' : ℕ) + j) % n := by
      have e : (k' : ℕ) + (n - 1) * l + j + l = k' + j + n * l := by
        have : (n - 1) * (l : ℕ) + l = n * l := by
          have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
          calc (n - 1) * (l : ℕ) + l = (n - 1 + 1) * l := by ring
            _ = n * l := by rw [h1]
        omega
      constructor
      · rintro ⟨c, hc⟩
        have h1 : ((k' : ℕ) + j + n * l) % n = (n * c + l) % n := by rw [← e, hc]
        rw [Nat.add_mul_mod_self_left, Nat.mul_add_mod, Nat.mod_eq_of_lt l.isLt] at h1
        exact h1.symm
      · intro hl
        refine ⟨((k' : ℕ) + j) / n + l, ?_⟩
        have h2 := Nat.mod_add_div ((k' : ℕ) + j) n
        rw [← hl] at h2
        have h3 : (n - 1) * (l : ℕ) + l = n * l := by
          have h1 : n - 1 + 1 = n := Nat.sub_add_cancel hn
          calc (n - 1) * (l : ℕ) + l = (n - 1 + 1) * l := by ring
            _ = n * l := by rw [h1]
        nlinarith
    unfold taftU
    simp only [hd1, hd2]
    have hJ' : (J : ℕ) = j + m := hJ.symm
    by_cases h1 : k' = k
    · subst h1
      by_cases h2 : (l : ℕ) = ((k' : ℕ) + j) % n
      · simp only [h2, hJ', and_self, ite_true]
        field_simp
      · simp [h2]
    · simp [h1]
  · simp only [hJ, ite_false, mul_zero, Finset.sum_const_zero]
    have hJ' : ¬((J : ℕ) = j + m) := fun h => hJ h.symm
    simp only [taftU, hJ', and_false, ite_false]

/-- The change of basis on the flattened indices. -/
noncomputable def taftPM (n : ℕ) (ζ : ℂ) : Matrix (Fin (n * n)) (Fin (n * n)) ℂ := fun a b =>
  taftP n ζ (finProdFinEquiv.symm a) (finProdFinEquiv.symm b)

noncomputable def taftSM (n : ℕ) (ζ : ℂ) : Matrix (Fin (n * n)) (Fin (n * n)) ℂ := fun a b =>
  taftS n ζ (finProdFinEquiv.symm a) (finProdFinEquiv.symm b)

/-- The structure constants in the path basis on the flattened indices. -/
def taftUM (n : ℕ) : Tensor (n * n) (n * n) (n * n) ℂ := fun a b c =>
  taftU n (finProdFinEquiv.symm a) (finProdFinEquiv.symm b) (finProdFinEquiv.symm c)

theorem taft_transform {n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ n) (hn : 0 < n) :
    (TaftAlgebras.tensor n ℂ ζ).transform (taftPM n ζ) (taftPM n ζ) (taftSM n ζ) = taftUM n := by
  funext a b c
  rw [Tensor.transform_apply]
  obtain ⟨qa, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨qb, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨qc, rfl⟩ := finProdFinEquiv.surjective c
  rw [← Equiv.sum_comp finProdFinEquiv]
  have h : ∀ q1 : Fin n × Fin n, taftPM n ζ (finProdFinEquiv qa) (finProdFinEquiv q1) *
      ∑ j, taftPM n ζ (finProdFinEquiv qb) j * ∑ o, taftSM n ζ (finProdFinEquiv qc) o *
        TaftAlgebras.tensor n ℂ ζ (finProdFinEquiv q1) j o =
      taftP n ζ qa q1 * ∑ q2, taftP n ζ qb q2 * ∑ q3, taftS n ζ qc q3 * taftT n ζ q1 q2 q3 := by
    intro q1
    rw [← Equiv.sum_comp finProdFinEquiv]
    congr 1
    · simp [taftPM]
    · refine Finset.sum_congr rfl fun q2 _ => ?_
      rw [← Equiv.sum_comp finProdFinEquiv]
      congr 1
      · simp [taftPM]
      · refine Finset.sum_congr rfl fun q3 _ => ?_
        simp only [taftSM, Equiv.symm_apply_apply, TaftAlgebras.tensor,
          HopfQuiverLocal.numbered, HopfQuiverLocal.relTensor, taftT]
  rw [Finset.sum_congr rfl fun q1 _ => h q1, taft_change hζ hn]
  simp [taftUM]

/-- The coordinate of the path `(k, j)` in the first input. -/
noncomputable def taftX (n : ℕ) (k j : Fin n) : Fin (n * n + n * n) :=
  Fin.castAdd _ (finProdFinEquiv (k, j))

/-- The coordinate of the path `(k, j)` in the second input. -/
noncomputable def taftY (n : ℕ) (k j : Fin n) : Fin (n * n + n * n) :=
  Fin.natAdd _ (finProdFinEquiv (k, j))

/-- The outputs of the path tensor. -/
theorem bilinearPolynomial_taftUM {n : ℕ} (k J : Fin n) :
    (taftUM n).bilinearPolynomial (finProdFinEquiv (k, J)) =
      pathEnt n (taftX n) (taftY n) k J := by
  classical
  rw [Tensor.bilinearPolynomial_eq_sum, ← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single k]
  · unfold pathEnt
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Equiv.sum_comp finProdFinEquiv, Fintype.sum_prod_type]
    by_cases hj : (j : ℕ) ≤ J
    · simp only [hj, ↓reduceIte]
      have hn : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) k.isLt
      rw [Finset.sum_eq_single ⟨((k : ℕ) + j) % n, Nat.mod_lt _ hn⟩]
      · rw [Finset.sum_eq_single ⟨(J : ℕ) - j, by omega⟩]
        · simp [taftUM, taftU, taftX, taftY]
          omega
        · intro m _ hm
          have : ¬((J : ℕ) = j + m) := fun h => hm (Fin.ext (by simp only; omega))
          simp [taftUM, taftU, this]
        · simp
      · intro l _ hl
        refine Finset.sum_eq_zero fun m _ => ?_
        have : ¬((l : ℕ) = ((k : ℕ) + j) % n) := fun h => hl (Fin.ext h)
        simp [taftUM, taftU, this]
      · simp
    · simp only [hj, ↓reduceIte]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun m _ => ?_
      have : ¬((J : ℕ) = j + m) := by omega
      simp [taftUM, taftU, this]
  · intro k' _ hk'
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun q _ => ?_
    simp [taftUM, taftU, Ne.symm hk']
  · simp


theorem main (n : ℕ) (ζ : ℂ) (hζ : IsPrimitiveRoot ζ n) (h_n : 2 ≤ n) :
    (2 * n ^ 2 - n) ≤ OpenTanuki.StraightLine.multiplicativeComplexity (OpenTanuki.bilinearPolynomials (Catalogue.taftMultiplication n ℂ ζ hζ)) := by
  classical
  have hn : 0 < n := by omega
  have hb : StraightLine.multiplicativeComplexity
      (bilinearPolynomials (taftMultiplication n ℂ ζ hζ)) =
      StraightLine.multiplicativeComplexity (TaftAlgebras.tensor n ℂ ζ).bilinearPolynomial :=
    Phase1.multiplicativeComplexity_bilinearPolynomials_structAlg _
  rw [hb]
  refine le_trans ?_ (quadraticComplexity_le_multiplicativeComplexity _)
  refine le_trans ?_ (Tensor.quadraticComplexity_transform_le _ (taftPM n ζ) (taftPM n ζ)
    (taftSM n ζ))
  rw [taft_transform hζ hn]
  have hq := Nat.sInf_mem (Tensor.exists_quadraticWithin_bilinearPolynomial (taftUM n))
  set A := Finset.univ.filter (fun q : Fin n × Fin n => (q.2 : ℕ) ≠ 0) with hAdef
  have hspan : StraightLine.QuadraticSpan
      ({g | ∃ k ∈ (Finset.univ : Finset (Fin n)), ∃ h : 0 < n,
          g = pathEnt (F := ℂ) n (taftX n) (taftY n) k ⟨0, h⟩} ∪
        {g | ∃ q ∈ A, g = pathEnt (F := ℂ) n (taftX n) (taftY n) q.1 q.2})
      (StraightLine.quadraticComplexity (taftUM n).bilinearPolynomial) := by
    obtain ⟨a, b, ha, hb, hs⟩ := hq
    refine ⟨a, b, ha, hb, ?_⟩
    rintro g (⟨k, -, h, rfl⟩ | ⟨⟨k, J⟩, -, rfl⟩)
    · have h' := hs (finProdFinEquiv (k, ⟨0, h⟩))
      rwa [bilinearPolynomial_taftUM] at h'
    · have h' := hs (finProdFinEquiv (k, J))
      rwa [bilinearPolynomial_taftUM] at h'
  have hx : Function.Injective (fun q : Fin n × Fin n => taftX n q.1 q.2) := by
    intro q q' h
    simp only [taftX] at h
    exact finProdFinEquiv.injective (Fin.castAdd_injective _ _ h)
  have hy : Function.Injective (fun q : Fin n × Fin n => taftY n q.1 q.2) := by
    intro q q' h
    simp only [taftY] at h
    exact finProdFinEquiv.injective (Fin.natAdd_injective _ _ h)
  have hxy : ∀ k j k' j', taftX n k j ≠ taftY n k' j' := by
    intro k j k' j' h
    have := congrArg Fin.val h
    simp only [taftX, taftY, Fin.val_castAdd, Fin.val_natAdd] at this
    have := (finProdFinEquiv (k, j)).isLt
    omega
  have key := le_path (F := ℂ) n (taftX n) (taftY n) hx hy hxy A
    (fun q hq => by simpa [hAdef] using hq) Finset.univ _ hspan
  have hA : A = (Finset.univ : Finset (Fin n)) ×ˢ (Finset.univ.erase ⟨0, hn⟩) := by
    ext ⟨k, j⟩
    simp [hAdef, Fin.ext_iff]
  rw [hA, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at key
  have h1 : n * (n - 1) + n = n * n := by
    rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_self n)]
  have h2 : n ≤ n * n := Nat.le_mul_self n
  have h3 : n ^ 2 = n * n := by ring
  rw [h3]
  omega

end TaftAlgebras.R004594