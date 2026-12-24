import Catalogue.FinitelyGeneratedAbelianGroups
import Catalogue.Properties.Support.GroupFamilies

/-! The properties of the finitely generated abelian groups `A ≔ ℤ^r ⊕ ℤ/d_1 ⊕ ⋯ ⊕ ℤ/d_k` that the
record O000701 asserts: `A` is abelian, nilpotent, solvable, and supersolvable; it is finite exactly
when `r = 0`; it is cyclic when `r = 0` and `k ≤ 1` or when `r = 1` and `k = 0`, and not cyclic when
`r ≥ 2`, when `r ≥ 1` and `k ≥ 1`, or when `k ≥ 2`; and it is perfect exactly when `r = k = 0`. In
Lean `A` is the framework's `FGAb r d` written multiplicatively; the invariant-factor conditions
`2 ≤ d_i` and `d_i ∣ d_j` for `i ≤ j` are the framework's `IsInvariantFactors d`, assumed only where
a statement needs them. -/

namespace Catalogue.FinitelyGeneratedAbelianGroups

open Catalogue.Properties Catalogue.Properties.GroupFamilies OpenTanuki.GroupTheory

variable {k : ℕ} (r : ℕ) (d : Fin k → ℕ)

/-- The generator `x_j` of the `j`-th infinite cyclic summand of `A`. -/
def freeGenerator (j : Fin r) : FinitelyGeneratedAbelianGroups r d :=
  Multiplicative.ofAdd ((Pi.single j 1, 0) : FGAb r d)

/-- The generator `y_i` of the `i`-th finite cyclic summand `ℤ/d_i` of `A`. -/
def torsionGenerator (i : Fin k) : FinitelyGeneratedAbelianGroups r d :=
  Multiplicative.ofAdd ((0, Pi.single i 1) : FGAb r d)

/-- Every element of `A` is a product of powers of the generators `x_1, …, x_r, y_1, …, y_k`. -/
theorem eq_prod_generators (x : FinitelyGeneratedAbelianGroups r d) :
    x = (∏ j, freeGenerator r d j ^ (Multiplicative.toAdd x).1 j) *
      ∏ i, torsionGenerator r d i ^ (ZMod.cast ((Multiplicative.toAdd x).2 i) : ℤ) := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_mul, toAdd_prod, toAdd_prod]
  simp only [freeGenerator, torsionGenerator, toAdd_zpow, toAdd_ofAdd]
  ext j
  · simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, smul_zero, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_apply]
    simp [Pi.single_apply]
  · simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, smul_zero, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [Ne.symm hij]
    · simp

/-- The group `A` is abelian. -/
theorem isCommutative : IsCommutative (FinitelyGeneratedAbelianGroups r d) :=
  isCommutative_of_comm mul_comm

/-- Let `r = 0` and `d_1, …, d_k ≥ 1`. Then `A = ℤ/d_1 ⊕ ⋯ ⊕ ℤ/d_k` is finite. -/
theorem finite (hd : ∀ i, d i ≠ 0) : Finite (FinitelyGeneratedAbelianGroups 0 d) := by
  have : ∀ i, NeZero (d i) := fun i => ⟨hd i⟩
  exact inferInstanceAs (Finite ((Fin 0 → ℤ) × ((i : Fin k) → ZMod (d i))))

/-- Let `r ≥ 1`. Then `A` is infinite, since the powers of the generator `x_1` are pairwise
distinct. -/
theorem not_finite (hr : 1 ≤ r) : ¬ Finite (FinitelyGeneratedAbelianGroups r d) := by
  intro hfin
  have hinj : Function.Injective fun z : ℤ => freeGenerator r d ⟨0, hr⟩ ^ z := by
    intro a b h
    have := congrArg (fun x : FinitelyGeneratedAbelianGroups r d =>
      (Multiplicative.toAdd x).1 ⟨0, hr⟩) h
    simpa [freeGenerator, toAdd_zpow] using this
  have : Finite ℤ := Finite.of_injective _ hinj
  exact _root_.not_finite ℤ

/-- Let `r = 0` and `k ≤ 1`. Then `A` is cyclic: it is trivial for `k = 0` and `ℤ/d_1` for
`k = 1`. -/
theorem isCyclicGroup_of_rank_zero (hk : k ≤ 1) : IsCyclicGroup (FinitelyGeneratedAbelianGroups 0 d) := by
  interval_cases k
  · exact isCyclic_of_subsingleton
  · let e : FGAb 0 d ≃+ ZMod (d 0) :=
      (AddEquiv.uniqueProd).trans (AddEquiv.piUnique fun i => ZMod (d i))
    exact (e.toMultiplicative.isCyclic).2 (isCyclic_multiplicative (α := ZMod (d 0)))

/-- Let `r = 1` and `k = 0`. Then `A = ℤ` is cyclic. -/
theorem isCyclicGroup_of_rank_one (d : Fin 0 → ℕ) : IsCyclicGroup (FinitelyGeneratedAbelianGroups 1 d) := by
  let e : FGAb 1 d ≃+ ℤ := (AddEquiv.prodUnique).trans (AddEquiv.piUnique fun _ => ℤ)
  exact (e.toMultiplicative.isCyclic).2 (isCyclic_multiplicative (α := ℤ))

/-- Let `r ≥ 2`. Then `A` is not cyclic: if `x_1 = g^a` and `x_2 = g^b`, then `x_1^b = x_2^a`, which
forces `a = b = 0` and `x_1 = 1`. -/
theorem not_isCyclicGroup_of_two_le_rank (hr : 2 ≤ r) :
    ¬ IsCyclicGroup (FinitelyGeneratedAbelianGroups r d) := by
  intro hc
  have : IsCyclic (FinitelyGeneratedAbelianGroups r d) := hc
  obtain ⟨g, hg⟩ := exists_zpow_surjective (FinitelyGeneratedAbelianGroups r d)
  let i₀ : Fin r := ⟨0, by omega⟩
  let i₁ : Fin r := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  obtain ⟨a, ha⟩ := hg (freeGenerator r d i₀)
  obtain ⟨b, hb⟩ := hg (freeGenerator r d i₁)
  have key : freeGenerator r d i₀ ^ b = freeGenerator r d i₁ ^ a := by
    simp only at ha hb
    rw [← ha, ← hb, ← zpow_mul, ← zpow_mul, mul_comm]
  have e0 := congrArg (fun x : FinitelyGeneratedAbelianGroups r d => (Multiplicative.toAdd x).1 i₀) key
  have e1 := congrArg (fun x : FinitelyGeneratedAbelianGroups r d => (Multiplicative.toAdd x).1 i₁) key
  simp [freeGenerator, toAdd_zpow, h01, h01.symm] at e0 e1
  subst e0
  subst e1
  have := congrArg (fun x : FinitelyGeneratedAbelianGroups r d => (Multiplicative.toAdd x).1 i₀) ha
  simp [freeGenerator] at this

/-- Let `r ≥ 1`, `k ≥ 1`, and `d_1 ≥ 2`. Then `A` is not cyclic: a generator `g` would have a power
`y_1 ≠ 1` of finite order, so `g` would have finite order, while `x_1 = g^a` has infinite order. -/
theorem not_isCyclicGroup_of_rank_of_torsion (hr : 1 ≤ r) (hk : 1 ≤ k) (hd : 2 ≤ d ⟨0, hk⟩) :
    ¬ IsCyclicGroup (FinitelyGeneratedAbelianGroups r d) := by
  intro hc
  have : IsCyclic (FinitelyGeneratedAbelianGroups r d) := hc
  obtain ⟨g, hg⟩ := exists_zpow_surjective (FinitelyGeneratedAbelianGroups r d)
  let j₀ : Fin r := ⟨0, hr⟩
  let i₀ : Fin k := ⟨0, hk⟩
  have : Fact (1 < d i₀) := ⟨hd⟩
  obtain ⟨a, ha⟩ := hg (freeGenerator r d j₀)
  obtain ⟨b, hb⟩ := hg (torsionGenerator r d i₀)
  simp only at ha hb
  have ht1 : torsionGenerator r d i₀ ≠ 1 := fun h => by
    have := congrArg (fun x : FinitelyGeneratedAbelianGroups r d => (Multiplicative.toAdd x).2 i₀) h
    simp [torsionGenerator] at this
  have hb0 : b ≠ 0 := fun h => ht1 (by rw [← hb, h, zpow_zero])
  have htd : torsionGenerator r d i₀ ^ (d i₀ : ℤ) = 1 := by
    apply Multiplicative.toAdd.injective
    ext i
    · simp [torsionGenerator]
    · by_cases h : i = i₀
      · subst h; simp [torsionGenerator]
      · simp [torsionGenerator, h]
  have hd0 : (d i₀ : ℤ) ≠ 0 := by have : 2 ≤ d i₀ := hd; omega
  have hm0 : b * (d i₀ : ℤ) ≠ 0 := mul_ne_zero hb0 hd0
  have hgm : g ^ (b * (d i₀ : ℤ)) = 1 := by rw [zpow_mul, hb, htd]
  have hx : freeGenerator r d j₀ ^ (b * (d i₀ : ℤ)) = 1 := by
    rw [← ha, ← zpow_mul, mul_comm, zpow_mul, hgm, one_zpow]
  have := congrArg (fun x : FinitelyGeneratedAbelianGroups r d => (Multiplicative.toAdd x).1 j₀) hx
  simp [freeGenerator, toAdd_zpow] at this
  rcases this with h | h
  · exact hb0 h
  · exact hd0 (by exact_mod_cast h)

/-- Let `k ≥ 2` and let `d_1, …, d_k` be invariant factors. Then `A` is not cyclic: its finite part
`ℤ/d_1 ⊕ ⋯ ⊕ ℤ/d_k` would be a cyclic subgroup, while `x^{d_k} = 1` for each of its elements `x` and
its order `d_1 ⋯ d_k` is larger than `d_k`. -/
theorem not_isCyclicGroup_of_two_le_torsion (hk : 2 ≤ k) (hd : IsInvariantFactors d) :
    ¬ IsCyclicGroup (FinitelyGeneratedAbelianGroups r d) := by
  intro hc
  have : IsCyclic (FinitelyGeneratedAbelianGroups r d) := hc
  have : ∀ i, NeZero (d i) := fun i => ⟨by have := hd.1 i; omega⟩
  let f : ((i : Fin k) → ZMod (d i)) →+ FGAb r d := AddMonoidHom.inr _ _
  have hf : Function.Injective f := fun a b h => (Prod.ext_iff.1 h).2
  have hT : IsCyclic (Multiplicative ((i : Fin k) → ZMod (d i))) :=
    isCyclic_of_injective (AddMonoidHom.toMultiplicative f) hf
  let last : Fin k := ⟨k - 1, by omega⟩
  have hdiv : ∀ i, Fintype.card (ZMod (d i)) ∣ d last := fun i => by
    rw [ZMod.card]; exact hd.2 (Fin.mk_le_mk.2 (by omega) : i ≤ last)
  refine not_isCyclicGroup_of_pow_eq_one (G := Multiplicative ((i : Fin k) → ZMod (d i)))
    (e := d last) (by have := hd.1 last; omega)
    (multiplicative_pow_eq_one (pi_nsmul_eq_zero hdiv)) ?_ hT
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_multiplicative, Fintype.card_pi, ZMod.card]
  exact lt_prod_of_two_le d hd.1 (j' := ⟨0, by omega⟩) (by simp [last, Fin.ext_iff]; omega)

/-- The group `A` is nilpotent. -/
theorem isNilpotentGroup : IsNilpotentGroup (FinitelyGeneratedAbelianGroups r d) :=
  isNilpotentGroup_of_comm mul_comm

/-- The group `A` is solvable. -/
theorem isSolvableGroup : IsSolvableGroup (FinitelyGeneratedAbelianGroups r d) :=
  isSolvableGroup_of_comm mul_comm

/-- The generators `x_1, …, x_r, y_1, …, y_k` generate `A`. -/
theorem closure_generators : Subgroup.closure
    {x | x ∈ List.ofFn (freeGenerator r d) ++ List.ofFn (torsionGenerator r d)} = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  rw [eq_prod_generators r d x]
  refine Subgroup.mul_mem _ (Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _
    (Subgroup.subset_closure ?_) _) (Subgroup.prod_mem _ fun i _ => Subgroup.zpow_mem _
    (Subgroup.subset_closure ?_) _) <;> simp

/-- The group `A` is supersolvable: the subgroups generated by the first `j` of the generators
`x_1, …, x_r, y_1, …, y_k` form a normal series with cyclic factors. -/
theorem isSupersolvableGroup : IsSupersolvableGroup (FinitelyGeneratedAbelianGroups r d) :=
  isSupersolvableGroup_of_comm_of_closure mul_comm _ (closure_generators r d)

/-- Let `r = k = 0`. Then `A` is trivial, hence perfect. -/
theorem isPerfectGroup_trivial (d : Fin 0 → ℕ) : IsPerfectGroup (FinitelyGeneratedAbelianGroups 0 d) :=
  isPerfectGroup_of_subsingleton

/-- Let `r ≥ 1`. Then `A` is not perfect. -/
theorem not_isPerfectGroup_of_rank (hr : 1 ≤ r) : ¬ IsPerfectGroup (FinitelyGeneratedAbelianGroups r d) := by
  have : Nontrivial (FinitelyGeneratedAbelianGroups r d) :=
    ⟨⟨freeGenerator r d ⟨0, hr⟩, 1, fun h => by
      have := congrArg (fun x : FinitelyGeneratedAbelianGroups r d =>
        (Multiplicative.toAdd x).1 ⟨0, hr⟩) h
      simp [freeGenerator] at this⟩⟩
  exact not_isPerfectGroup_of_comm mul_comm

/-- Let `k ≥ 1` and `d_1 ≥ 2`. Then `A` is not perfect. -/
theorem not_isPerfectGroup_of_torsion (hk : 1 ≤ k) (hd : 2 ≤ d ⟨0, hk⟩) :
    ¬ IsPerfectGroup (FinitelyGeneratedAbelianGroups r d) := by
  have : Fact (1 < d ⟨0, hk⟩) := ⟨hd⟩
  have : Nontrivial (FinitelyGeneratedAbelianGroups r d) :=
    ⟨⟨torsionGenerator r d ⟨0, hk⟩, 1, fun h => by
      have := congrArg (fun x : FinitelyGeneratedAbelianGroups r d =>
        (Multiplicative.toAdd x).2 ⟨0, hk⟩) h
      simp [torsionGenerator] at this⟩⟩
  exact not_isPerfectGroup_of_comm mul_comm

end Catalogue.FinitelyGeneratedAbelianGroups
