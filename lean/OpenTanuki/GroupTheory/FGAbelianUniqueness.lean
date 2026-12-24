import OpenTanuki.GroupTheory.FGAbelian
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Uniqueness of the finitely generated abelian group's invariant factors. Torsion has zero
free coordinate. The cardinalities of the kernels of multiplication by prime powers recover
the nondecreasing lists of prime exponents in the invariant factors. -/

namespace OpenTanuki.GroupTheory

open Finset

variable {r s k l : ℕ} {d : Fin k → ℕ} {e : Fin l → ℕ}

private theorem mapsTorsionToZeroFree (f : FGAb r d ≃+ FGAb s e)
    (hd : ∀ i, d i ≠ 0) (y : (i : Fin k) → ZMod (d i)) : (f (0, y)).1 = 0 := by
  let nz (i : Fin k) : NeZero (d i) := ⟨hd i⟩
  let m := addOrderOf y
  have hm : m ≠ 0 := (addOrderOf_pos y).ne'
  have hy : m • ((0, y) : FGAb r d) = 0 :=
    Prod.ext (nsmul_zero _) (addOrderOf_nsmul_eq_zero y)
  have h : m • f (0, y) = 0 := by rw [← map_nsmul, hy, map_zero]
  funext i
  have hi : m • (f (0, y)).1 i = 0 := congrFun (congrArg Prod.fst h) i
  rw [nsmul_eq_mul] at hi
  exact (mul_eq_zero.mp hi).resolve_left (Int.ofNat_ne_zero.mpr hm)

private theorem mapFreeProjection (f : FGAb r d ≃+ FGAb s e) (hd : ∀ i, d i ≠ 0)
    (a : FGAb r d) : (f a).1 = (f (a.1, 0)).1 := by
  calc
    (f a).1 = (f ((a.1, 0) + (0, a.2))).1 := by simp
    _ = (f (a.1, 0)).1 := by simp only [map_add, Prod.fst_add, mapsTorsionToZeroFree f hd, add_zero]

private def freeEquiv (f : FGAb r d ≃+ FGAb s e) (hd : ∀ i, d i ≠ 0) (he : ∀ j, e j ≠ 0) :
    (Fin r → ℤ) ≃+ (Fin s → ℤ) where
  toFun x := (f (x, 0)).1
  invFun x := (f.symm (x, 0)).1
  left_inv x := by
    change (f.symm ((f (x, 0)).1, 0)).1 = x
    rw [← mapFreeProjection f.symm he (f (x, 0)), AddEquiv.symm_apply_apply]
  right_inv x := by
    change (f ((f.symm (x, 0)).1, 0)).1 = x
    rw [← mapFreeProjection f hd (f.symm (x, 0)), AddEquiv.apply_symm_apply]
  map_add' x y := by
    simpa only [Prod.mk_add_mk, add_zero, Prod.fst_add] using congrArg Prod.fst (f.map_add (x, 0) (y, 0))

private def torsionEquiv (f : FGAb r d ≃+ FGAb s e) (hd : ∀ i, d i ≠ 0) (he : ∀ j, e j ≠ 0) :
    ((i : Fin k) → ZMod (d i)) ≃+ ((j : Fin l) → ZMod (e j)) where
  toFun x := (f (0, x)).2
  invFun x := (f.symm (0, x)).2
  left_inv x := by
    change (f.symm (0, (f (0, x)).2)).2 = x
    have hx : (0, (f (0, x)).2) = f (0, x) := Prod.ext (mapsTorsionToZeroFree f hd x).symm rfl
    rw [hx, AddEquiv.symm_apply_apply]
  right_inv x := by
    change (f (0, (f.symm (0, x)).2)).2 = x
    have hx : (0, (f.symm (0, x)).2) = f.symm (0, x) :=
      Prod.ext (mapsTorsionToZeroFree f.symm he x).symm rfl
    rw [hx, AddEquiv.apply_symm_apply]
  map_add' x y := by
    simpa only [Prod.mk_add_mk, add_zero, Prod.snd_add] using congrArg Prod.snd (f.map_add (0, x) (0, y))

/-- The free rank is invariant under isomorphism when all listed cyclic moduli are nonzero. -/
theorem fgAb_freeRank_eq (f : FGAb r d ≃+ FGAb s e) (hd : ∀ i, d i ≠ 0) (he : ∀ j, e j ≠ 0) : r = s := by
  simpa only [Module.finrank_fin_fun] using (freeEquiv f hd he).toIntLinearEquiv.finrank_eq

private def nsmulKernelPi (d : Fin k → ℕ) (m : ℕ) :
    (nsmulAddMonoidHom (α := (i : Fin k) → ZMod (d i)) m).ker ≃
      ((i : Fin k) → (nsmulAddMonoidHom (α := ZMod (d i)) m).ker) where
  toFun y i := ⟨y.val i, congrFun y.prop i⟩
  invFun y := ⟨fun i => (y i).val, funext fun i => (y i).prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem card_nsmulKernelPi (d : Fin k → ℕ) (hd : ∀ i, d i ≠ 0) (m : ℕ) :
    Nat.card (nsmulAddMonoidHom (α := (i : Fin k) → ZMod (d i)) m).ker = ∏ i, (d i).gcd m := by
  rw [Nat.card_congr (nsmulKernelPi d m), Nat.card_pi]
  refine prod_congr rfl fun i _ => ?_
  let nz : NeZero (d i) := ⟨hd i⟩
  simpa only [Nat.card_zmod] using IsAddCyclic.card_nsmulAddMonoidHom_ker (ZMod (d i)) m

private theorem gcdProducts_eq (f : FGAb r d ≃+ FGAb s e)
    (hd : ∀ i, d i ≠ 0) (he : ∀ j, e j ≠ 0) (m : ℕ) :
    (∏ i, (d i).gcd m) = ∏ j, (e j).gcd m := by
  let t := torsionEquiv f hd he
  rw [← card_nsmulKernelPi d hd m, ← card_nsmulKernelPi e he m]
  apply Nat.card_congr (t.toEquiv.subtypeEquiv _)
  intro a
  change m • a = 0 ↔ m • t a = 0
  rw [← map_nsmul, ← map_zero t]
  exact t.injective.eq_iff.symm

private theorem gcdProduct_factorization (d : Fin k → ℕ) (hd : ∀ i, d i ≠ 0)
    (p a : ℕ) (hp : p.Prime) :
    (∏ i, (d i).gcd (p ^ a)).factorization p = ∑ i, min ((d i).factorization p) a := by
  rw [Nat.factorization_prod_apply (fun i _ => Nat.gcd_ne_zero_left (hd i))]
  refine sum_congr rfl fun i _ => ?_
  rw [Nat.factorization_gcd (hd i) (pow_ne_zero _ hp.ne_zero), Finsupp.inf_apply,
    Nat.factorization_pow_self hp]

private theorem sum_min_succ (v : Fin k → ℕ) (a : ℕ) :
    (∑ i, min (v i) (a + 1)) = (∑ i, min (v i) a) + (univ.filter fun i => a < v i).card := by
  rw [Finset.card_eq_sum_ones, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : a < v i
  · rw [min_eq_right (by omega : a + 1 ≤ v i), min_eq_right h.le, ite_eq_left h]
  · rw [min_eq_left (not_lt.mp h), min_eq_left (by omega : v i ≤ a + 1), ite_eq_right h, add_zero]

private theorem exponentCounts_eq (f : FGAb r d ≃+ FGAb s e) (hd : ∀ i, d i ≠ 0)
    (he : ∀ j, e j ≠ 0) (p a : ℕ) (hp : p.Prime) :
    (univ.filter fun i => a < (d i).factorization p).card =
      (univ.filter fun j => a < (e j).factorization p).card := by
  have sums (b : ℕ) : (∑ i, min ((d i).factorization p) b) = ∑ j, min ((e j).factorization p) b := by
    rw [← gcdProduct_factorization d hd p b hp, ← gcdProduct_factorization e he p b hp,
      gcdProducts_eq f hd he]
  have h := sums (a + 1)
  rw [sum_min_succ (fun i => (d i).factorization p),
    sum_min_succ (fun j => (e j).factorization p), sums a] at h
  exact Nat.add_left_cancel h

private theorem factorCount_le (f : FGAb r d ≃+ FGAb s e) (hd : IsInvariantFactors d)
    (hD : ∀ i, d i ≠ 0) (hE : ∀ j, e j ≠ 0) : k ≤ l := by
  rcases k with _ | k
  · exact Nat.zero_le _
  have hd0 : d 0 ≠ 1 := by have := hd.1 0; omega
  obtain ⟨p, hp, h0⟩ := Nat.exists_prime_and_dvd hd0
  have hpos (i : Fin (k + 1)) : 0 < (d i).factorization p :=
    hp.factorization_pos_of_dvd (hD i) (h0.trans (hd.2 (Fin.zero_le i)))
  have h := exponentCounts_eq f hD hE p 0 hp
  rw [Finset.filter_true_of_mem (fun i _ => hpos i), Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq (by simp)

private theorem count_eq_of_lt_impossible (v w : Fin k → ℕ) (hv : Monotone v) (hw : Monotone w)
    (h : ∀ a, (univ.filter fun i => a < v i).card = (univ.filter fun i => a < w i).card)
    {i : Fin k} (hlt : v i < w i) : False := by
  let A := univ.filter fun j => v i < v j
  let B := univ.filter fun j => v i < w j
  have hsub : A ⊆ B := by
    intro j hj
    have hgt : v i < v j := (Finset.mem_filter.mp hj).2
    have hle : i ≤ j := le_of_not_ge (fun hji => not_lt_of_ge (hv hji) hgt)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le hlt (hw hle)⟩
  have hne : A ≠ B := by
    intro eq
    have hbi : i ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩
    have hai : i ∈ A := eq.symm ▸ hbi
    exact lt_irrefl _ (Finset.mem_filter.mp hai).2
  exact (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)).ne (h (v i))

/-- An additive isomorphism between two invariant-factor presentations preserves the free rank
and each factor in its order. -/
theorem fgAb_invariantFactors_unique (f : FGAb r d ≃+ FGAb s e)
    (hd : IsInvariantFactors d) (he : IsInvariantFactors e) :
    r = s ∧ ∃ h : k = l, ∀ i : Fin k, d i = e (Fin.cast h i) := by
  have hD (i) : d i ≠ 0 := by have := hd.1 i; omega
  have hE (j) : e j ≠ 0 := by have := he.1 j; omega
  refine ⟨fgAb_freeRank_eq f hD hE, ?_⟩
  have h : k = l := le_antisymm (factorCount_le f hd hD hE) (factorCount_le f.symm he hE hD)
  subst l
  refine ⟨rfl, fun i => ?_⟩
  change d i = e i
  apply Nat.eq_of_factorization_eq (hD i) (hE i)
  intro p
  by_cases hp : p.Prime
  · let v (j : Fin k) := (d j).factorization p
    let w (j : Fin k) := (e j).factorization p
    have hv : Monotone v := fun j m hj =>
      (Nat.factorization_le_iff_dvd (hD j) (hD m)).mpr (hd.2 hj) p
    have hw : Monotone w := fun j m hj =>
      (Nat.factorization_le_iff_dvd (hE j) (hE m)).mpr (he.2 hj) p
    change v i = w i
    have counts : ∀ a, (univ.filter fun j => a < v j).card = (univ.filter fun j => a < w j).card :=
      fun a => exponentCounts_eq f hD hE p a hp
    exact le_antisymm
      (le_of_not_gt fun hlt => count_eq_of_lt_impossible w v hw hv (fun a => (counts a).symm) hlt)
      (le_of_not_gt fun hlt => count_eq_of_lt_impossible v w hv hw counts hlt)
  · rw [Nat.factorization_eq_zero_of_not_prime _ hp, Nat.factorization_eq_zero_of_not_prime _ hp]

end OpenTanuki.GroupTheory
