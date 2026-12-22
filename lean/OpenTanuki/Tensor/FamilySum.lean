import OpenTanuki.Tensor.KroneckerTransform
import Mathlib.Data.Fintype.Sigma

/-! Finite direct sums of tensors whose block dimensions can vary. Selecting
blocks and distributing Kronecker products over the direct sum use explicit
coordinate maps. -/

namespace OpenTanuki.Tensor

variable {R : Type*} [CommRing R] {ι κ : Type*} [Fintype ι] [Fintype κ]
  {m n k : ι → ℕ}

/-- The coordinates in the direct sum of a family of finite coordinate spaces. -/
noncomputable def familyIndex (d : ι → ℕ) : (Σ i, Fin (d i)) ≃ Fin (∑ i, d i) :=
  Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])

private noncomputable def familyEntry (T : ∀ i, Tensor (m i) (n i) (k i) R)
    (x : Σ i, Fin (m i)) (y : Σ i, Fin (n i)) (z : Σ i, Fin (k i)) : R := by
  classical
  exact if h : y.1 = x.1 ∧ z.1 = x.1 then
    T x.1 x.2 (h.1 ▸ y.2) (h.2 ▸ z.2)
  else 0

/-- A finite direct sum has the entries of its summands on matching blocks and zero elsewhere. -/
noncomputable def directSumFamily (T : ∀ i, Tensor (m i) (n i) (k i) R) :
    Tensor (∑ i, m i) (∑ i, n i) (∑ i, k i) R :=
  fun i j o => familyEntry T ((familyIndex m).symm i) ((familyIndex n).symm j) ((familyIndex k).symm o)

@[simp] theorem directSumFamily_apply (T : ∀ a, Tensor (m a) (n a) (k a) R)
    (a : ι) (i : Fin (m a)) (j : Fin (n a)) (o : Fin (k a)) :
    directSumFamily T (familyIndex m ⟨a, i⟩) (familyIndex n ⟨a, j⟩) (familyIndex k ⟨a, o⟩) =
      T a i j o := by
  simp only [directSumFamily, Equiv.symm_apply_apply]
  simp [familyEntry]

theorem directSumFamily_apply_eq_zero (T : ∀ a, Tensor (m a) (n a) (k a) R)
    {a b c : ι} (i : Fin (m a)) (j : Fin (n b)) (o : Fin (k c)) (h : ¬ (b = a ∧ c = a)) :
    directSumFamily T (familyIndex m ⟨a, i⟩) (familyIndex n ⟨b, j⟩) (familyIndex k ⟨c, o⟩) = 0 := by
  simp only [directSumFamily, Equiv.symm_apply_apply]
  simp [familyEntry, h]

private noncomputable def familyMapIndex {a : ι → ℕ} {b : κ → ℕ} (s : κ → ι)
    (f : ∀ i, Fin (b i) → Fin (a (s i))) : Fin (∑ i, b i) → Fin (∑ i, a i) :=
  fun z =>
    let x := (familyIndex b).symm z
    familyIndex a ⟨s x.1, f x.1 x.2⟩

private theorem familyMapIndex_apply {a : ι → ℕ} {b : κ → ℕ} (s : κ → ι)
    (f : ∀ i, Fin (b i) → Fin (a (s i))) (i : κ) (x : Fin (b i)) :
    familyMapIndex s f (familyIndex b ⟨i, x⟩) = familyIndex a ⟨s i, f i x⟩ := by
  exact congrArg (fun z : Σ j, Fin (b j) => familyIndex a ⟨s z.1, f z.1 z.2⟩)
    ((familyIndex b).symm_apply_apply ⟨i, x⟩)

/-- A subfamily of coordinate restrictions is a coordinate restriction of the direct sum. -/
theorem directSumFamily_reindex {m' n' k' : κ → ℕ}
    (T : ∀ i, Tensor (m i) (n i) (k i) R) (U : ∀ i, Tensor (m' i) (n' i) (k' i) R)
    (s : κ → ι) (hs : Function.Injective s)
    (f : ∀ i, Fin (m' i) → Fin (m (s i))) (g : ∀ i, Fin (n' i) → Fin (n (s i)))
    (h : ∀ i, Fin (k' i) → Fin (k (s i))) (he : ∀ i, (T (s i)).reindex (f i) (g i) (h i) = U i) :
    ∃ x y z, (directSumFamily T).reindex x y z = directSumFamily U := by
  refine ⟨familyMapIndex s f, familyMapIndex s g, familyMapIndex s h, ?_⟩
  funext i j o
  obtain ⟨⟨a, i⟩, rfl⟩ := (familyIndex m').surjective i
  obtain ⟨⟨b, j⟩, rfl⟩ := (familyIndex n').surjective j
  obtain ⟨⟨c, o⟩, rfl⟩ := (familyIndex k').surjective o
  simp only [reindex, familyMapIndex_apply]
  by_cases hbc : b = a ∧ c = a
  · obtain ⟨hb, hc⟩ := hbc
    subst b
    subst c
    simp only [directSumFamily_apply]
    exact congrFun (congrFun (congrFun (he a) i) j) o
  · rw [directSumFamily_apply_eq_zero U i j o hbc, directSumFamily_apply_eq_zero T _ _ _]
    exact fun hh => hbc ⟨hs hh.1, hs hh.2⟩

private noncomputable def familyKronIndex (d : ι → ℕ) (e : κ → ℕ) :
    Fin (∑ z : ι × κ, d z.1 * e z.2) → Fin ((∑ i, d i) * (∑ j, e j)) :=
  fun i =>
    let z := (familyIndex (fun z : ι × κ => d z.1 * e z.2)).symm i
    let p := finProdFinEquiv.symm z.2
    finProdFinEquiv (familyIndex d ⟨z.1.1, p.1⟩, familyIndex e ⟨z.1.2, p.2⟩)

private theorem familyKronIndex_apply (d : ι → ℕ) (e : κ → ℕ) (a : ι) (b : κ)
    (z : Fin (d a * e b)) :
    familyKronIndex d e (familyIndex (fun z : ι × κ => d z.1 * e z.2) ⟨(a, b), z⟩) =
      finProdFinEquiv (familyIndex d ⟨a, (finProdFinEquiv.symm z).1⟩,
        familyIndex e ⟨b, (finProdFinEquiv.symm z).2⟩) := by
  exact congrArg (fun w : Σ x : ι × κ, Fin (d x.1 * e x.2) =>
    finProdFinEquiv (familyIndex d ⟨w.1.1, (finProdFinEquiv.symm w.2).1⟩,
      familyIndex e ⟨w.1.2, (finProdFinEquiv.symm w.2).2⟩))
    ((familyIndex (fun x : ι × κ => d x.1 * e x.2)).symm_apply_apply ⟨(a, b), z⟩)

/-- The Kronecker product of two direct sums contains the direct sum of all pairs of blocks. -/
theorem directSumFamily_kron_reindex {m' n' k' : κ → ℕ}
    (T : ∀ i, Tensor (m i) (n i) (k i) R) (U : ∀ j, Tensor (m' j) (n' j) (k' j) R) :
    ∃ x y z, ((directSumFamily T).kron (directSumFamily U)).reindex x y z =
      directSumFamily (fun a : ι × κ => (T a.1).kron (U a.2)) := by
  refine ⟨familyKronIndex m m', familyKronIndex n n', familyKronIndex k k', ?_⟩
  funext i j o
  obtain ⟨⟨⟨a, a'⟩, i⟩, rfl⟩ := (familyIndex (fun x : ι × κ => m x.1 * m' x.2)).surjective i
  obtain ⟨⟨⟨b, b'⟩, j⟩, rfl⟩ := (familyIndex (fun x : ι × κ => n x.1 * n' x.2)).surjective j
  obtain ⟨⟨⟨c, c'⟩, o⟩, rfl⟩ := (familyIndex (fun x : ι × κ => k x.1 * k' x.2)).surjective o
  simp only [reindex, familyKronIndex_apply, kron_apply]
  by_cases h : b = a ∧ c = a
  · by_cases h' : b' = a' ∧ c' = a'
    · rcases h with ⟨rfl, rfl⟩
      rcases h' with ⟨rfl, rfl⟩
      simp [kron]
    · rw [directSumFamily_apply_eq_zero U _ _ _ h', mul_zero, directSumFamily_apply_eq_zero]
      exact fun hh => h' ⟨congrArg Prod.snd hh.1, congrArg Prod.snd hh.2⟩
  · rw [directSumFamily_apply_eq_zero T _ _ _ h, zero_mul, directSumFamily_apply_eq_zero]
    exact fun hh => h ⟨congrArg Prod.fst hh.1, congrArg Prod.fst hh.2⟩

/-- A direct sum of a constant family contains the corresponding number of independent copies. -/
theorem kron_unit_reindex_directSumFamily {p q s : ℕ} (T : Tensor p q s R) :
    ∃ f g h, (directSumFamily (fun _ : ι => T)).reindex f g h = (unit (Fintype.card ι)).kron T := by
  classical
  let e := Fintype.equivFin ι
  let f (d : ℕ) (x : Fin (Fintype.card ι * d)) :=
    familyIndex (fun _ : ι => d) ⟨e.symm (finProdFinEquiv.symm x).1, (finProdFinEquiv.symm x).2⟩
  refine ⟨f p, f q, f s, ?_⟩
  funext i j o
  obtain ⟨⟨a, i⟩, rfl⟩ := finProdFinEquiv.surjective i
  obtain ⟨⟨b, j⟩, rfl⟩ := finProdFinEquiv.surjective j
  obtain ⟨⟨c, o⟩, rfl⟩ := finProdFinEquiv.surjective o
  simp only [reindex, f, Equiv.symm_apply_apply, kron_apply, unit]
  by_cases h : a = b ∧ b = c
  · rcases h with ⟨rfl, rfl⟩
    simp
  · rw [ite_eq_right h, zero_mul, directSumFamily_apply_eq_zero]
    intro hh
    exact h ⟨(e.symm.injective hh.1).symm, e.symm.injective (hh.1.trans hh.2.symm)⟩

end OpenTanuki.Tensor
