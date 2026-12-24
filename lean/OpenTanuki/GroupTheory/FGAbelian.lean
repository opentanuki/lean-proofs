import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.ZMod.QuotientRing

/-! The coordinate model for finitely generated abelian groups. The prime-power decomposition
splits cyclic coordinates by the Chinese remainder theorem. Sorting the exponent lists and
combining the columns gives the invariant-factor form. -/

namespace OpenTanuki.GroupTheory

open Finset

/-- An abelian group on `r` free coordinates and one cyclic coordinate for each modulus in `d`. -/
abbrev FGAb {k : ℕ} (r : ℕ) (d : Fin k → ℕ) :=
  (Fin r → ℤ) × ((i : Fin k) → ZMod (d i))

/-- The moduli are invariant factors when they are at least two and each divides every later one. -/
def IsInvariantFactors {k : ℕ} (d : Fin k → ℕ) : Prop :=
  (∀ i, 2 ≤ d i) ∧ ∀ ⦃i j⦄, i ≤ j → d i ∣ d j

/-- The Chinese remainder decomposition of the cyclic coordinates into their prime-power factors. -/
noncomputable def fgAbPrimePowers {r k : ℕ} (d : Fin k → ℕ) (h : ∀ i, d i ≠ 0) :
    FGAb r d ≃+ (Fin r → ℤ) ×
      ((i : Fin k) → (p : (d i).primeFactors) → ZMod ((p : ℕ) ^ (d i).factorization p)) :=
  (AddEquiv.refl _).prodCongr (AddEquiv.piCongrRight fun i => (ZMod.equivPi (d i) (h i)).toAddEquiv)

private def reindexAddPi {ι κ : Type*} (G : ι → Type*) [∀ i, Add (G i)] (e : κ ≃ ι) :
    ((i : ι) → G i) ≃+ ((j : κ) → G (e j)) :=
  ⟨Equiv.piCongrLeft' G e.symm, fun _ _ => rfl⟩

/-- Every finitely generated abelian group has a free part and a finite list of prime-power cyclic
coordinates. -/
theorem exists_fgAb_primePowers (G : Type*) [AddCommGroup G] [AddGroup.FG G] :
    ∃ (r k : ℕ) (p e : Fin k → ℕ), (∀ i, Nat.Prime (p i)) ∧
      Nonempty (G ≃+ FGAb r (fun i => p i ^ e i)) := by
  obtain ⟨r, ι, inst, p, hp, e, ⟨f⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod G
  let index := (Fintype.equivFin ι).symm
  refine ⟨r, Fintype.card ι, p ∘ index, e ∘ index, fun i => hp (index i), ⟨?_⟩⟩
  exact f.trans <| (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin r)).toAddEquiv.prodCongr
    ((DirectSum.addEquivProd _).trans (reindexAddPi (fun i => ZMod (p i ^ e i)) index))

private def exponentAt {k : ℕ} (p e : Fin k → ℕ) (q : ℕ) (i : Fin k) : ℕ :=
  if p i = q then e i else 0

private def sortedExponent {k : ℕ} (p e : Fin k → ℕ) (q : ℕ) : Fin k → ℕ :=
  exponentAt p e q ∘ Tuple.sort (exponentAt p e q)

/-- Aligning the sorted, zero-padded exponent lists of the primes gives a divisibility chain
which may begin with trivial factors of modulus one. -/
def combinePrimePowers {k : ℕ} (p e : Fin k → ℕ) (i : Fin k) : ℕ :=
  ∏ q : Finset.univ.image p, (q : ℕ) ^ sortedExponent p e q i

/-- The combined factors form a divisibility chain. -/
theorem combinePrimePowers_dvd {k : ℕ} (p e : Fin k → ℕ) {i j : Fin k} (h : i ≤ j) :
    combinePrimePowers p e i ∣ combinePrimePowers p e j := by
  unfold combinePrimePowers
  exact Finset.prod_dvd_prod_of_dvd _ _ fun q _ =>
    Nat.pow_dvd_pow _ (Tuple.monotone_sort (exponentAt p e q) h)

private theorem combinePrimePowers_pos {k : ℕ} (p e : Fin k → ℕ) (hp : ∀ i, Nat.Prime (p i))
    (i : Fin k) : 0 < combinePrimePowers p e i := by
  unfold combinePrimePowers
  apply Finset.prod_pos
  intro q _
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp q.property
  exact pow_pos (hj ▸ (hp j).pos) _

private theorem distinctPrimePowersCoprime {k : ℕ} (p : Fin k → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) (exponent : (Finset.univ.image p) → ℕ) :
    Pairwise (fun q s : (Finset.univ.image p) => Nat.Coprime ((q : ℕ) ^ exponent q) ((s : ℕ) ^ exponent s)) := by
  intro q s h
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp q.property
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp s.property
  have hq : Nat.Prime (q : ℕ) := hi ▸ hp i
  have hs : Nat.Prime (s : ℕ) := hj ▸ hp j
  exact ((Nat.coprime_primes hq hs).mpr (fun h' => h (Subtype.ext h'))).pow _ _

private theorem originalPrimePower {k : ℕ} (p e : Fin k → ℕ) (i : Fin k) :
    (∏ q : Finset.univ.image p, (q : ℕ) ^ exponentAt p e q i) = p i ^ e i := by
  let q : Finset.univ.image p := ⟨p i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  rw [Finset.prod_eq_single q]
  · simp [q, exponentAt]
  · intro s _ hs
    have h : p i ≠ (s : ℕ) := fun eq => hs (Subtype.ext eq.symm)
    simp [exponentAt, h]
  · simp

/-- The invariant-factor conversion preserves the cyclic product, including any padded factors
of modulus one. -/
noncomputable def equivCombinePrimePowers {k : ℕ} (p e : Fin k → ℕ)
    (hp : ∀ i, Nat.Prime (p i)) :
    ((i : Fin k) → ZMod (p i ^ e i)) ≃+ ((i : Fin k) → ZMod (combinePrimePowers p e i)) := by
  let P := Finset.univ.image p
  let split : ((i : Fin k) → ZMod (p i ^ e i)) ≃+
      ((i : Fin k) → (q : P) → ZMod ((q : ℕ) ^ exponentAt p e q i)) :=
    AddEquiv.piCongrRight fun i => ((ZMod.ringEquivCongr (originalPrimePower p e i).symm).trans
      (ZMod.prodEquivPi (fun q : P => (q : ℕ) ^ exponentAt p e q i)
        (distinctPrimePowersCoprime p hp (fun q => exponentAt p e q i)))).toAddEquiv
  let swap : ((i : Fin k) → (q : P) → ZMod ((q : ℕ) ^ exponentAt p e q i)) ≃+
      ((q : P) → (i : Fin k) → ZMod ((q : ℕ) ^ exponentAt p e q i)) :=
    ⟨Equiv.piComm _, fun _ _ => rfl⟩
  let sort : ((q : P) → (i : Fin k) → ZMod ((q : ℕ) ^ exponentAt p e q i)) ≃+
      ((q : P) → (i : Fin k) → ZMod ((q : ℕ) ^ sortedExponent p e q i)) :=
    AddEquiv.piCongrRight fun q =>
      reindexAddPi (fun i => ZMod ((q : ℕ) ^ exponentAt p e q i)) (Tuple.sort (exponentAt p e q))
  let unswap : ((q : P) → (i : Fin k) → ZMod ((q : ℕ) ^ sortedExponent p e q i)) ≃+
      ((i : Fin k) → (q : P) → ZMod ((q : ℕ) ^ sortedExponent p e q i)) :=
    ⟨Equiv.piComm _, fun _ _ => rfl⟩
  let combine : ((i : Fin k) → (q : P) → ZMod ((q : ℕ) ^ sortedExponent p e q i)) ≃+
      ((i : Fin k) → ZMod (combinePrimePowers p e i)) :=
    AddEquiv.piCongrRight fun i =>
      (ZMod.prodEquivPi (fun q : P => (q : ℕ) ^ sortedExponent p e q i)
        (distinctPrimePowersCoprime p hp (fun q => sortedExponent p e q i))).symm.toAddEquiv
  exact split.trans (swap.trans (sort.trans (unswap.trans combine)))

private def dropUnitFactors {k : ℕ} (d : Fin k → ℕ) :
    ((i : Fin k) → ZMod (d i)) ≃+ ((i : {i // d i ≠ 1}) → ZMod (d i.val)) where
  toFun a i := a i.val
  invFun b i := if h : d i ≠ 1 then b ⟨i, h⟩ else 0
  left_inv a := by
    funext i
    by_cases h : d i = 1
    · have : Subsingleton (ZMod (d i)) := by rw [h]; infer_instance
      exact Subsingleton.elim _ _
    · exact dite_eq_left h
  right_inv b := by
    funext i
    exact dite_eq_left i.property
  map_add' _ _ := rfl

/-- Every finitely generated abelian group has an invariant-factor decomposition. -/
theorem exists_fgAb_invariantFactors (G : Type*) [AddCommGroup G] [AddGroup.FG G] :
    ∃ (r k : ℕ) (d : Fin k → ℕ), IsInvariantFactors d ∧ Nonempty (G ≃+ FGAb r d) := by
  obtain ⟨r, k, p, e, hp, ⟨f⟩⟩ := exists_fgAb_primePowers G
  let d := combinePrimePowers p e
  let I := {i : Fin k // d i ≠ 1}
  let ordered : Fin (Fintype.card I) ≃o I := Fintype.orderIsoFinOfCardEq I rfl
  refine ⟨r, Fintype.card I, fun i => d (ordered i).val, ⟨?_, ?_⟩, ⟨?_⟩⟩
  · intro i
    have h := combinePrimePowers_pos p e hp (ordered i).val
    have ne : d (ordered i).val ≠ 1 := (ordered i).property
    change 0 < d (ordered i).val at h
    change 2 ≤ d (ordered i).val
    omega
  · intro i j h
    exact combinePrimePowers_dvd p e (ordered.monotone h)
  exact f.trans ((AddEquiv.refl _).prodCongr ((equivCombinePrimePowers p e hp).trans
    ((dropUnitFactors d).trans (reindexAddPi (fun i : I => ZMod (d i.val)) ordered.toEquiv))))

end OpenTanuki.GroupTheory
