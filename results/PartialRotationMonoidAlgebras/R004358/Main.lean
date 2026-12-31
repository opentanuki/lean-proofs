import Mathlib.Basic.Complex.Basic
import Catalogue.PartialRotationMonoidAlgebras
import OpenTanuki.Bilinear.Coordinates
import OpenTanuki.Bilinear.OperationCount
import Catalogue.Properties.PartialRotationMonoidAlgebras
import Mathlib.Data.List.GetD

namespace PartialRotationMonoidAlgebras.R004358
open OpenTanuki Catalogue

/-- In an algebra with a two-sided identity the coordinates of the product are linearly
independent, so every program performs at least one operation per coordinate. -/
theorem unital_le {F : Type} [Field F] {A : Type} [NonUnitalNonAssocRing A] [Module F A]
    [SMulCommClass F A A] [IsScalarTower F A A] {d : ℕ} (b : Module.Basis (Fin d) F A)
    (h : _root_.IsUnital A) :
    d ≤ StraightLine.totalComplexity (coordinatePolynomialsIn b b b (LinearMap.mul F A)) := by
  obtain ⟨e, he⟩ := @IsUnital.isUnital A _ h
  have hli : LinearIndependent F fun k => (structureTensor b).bilinearPolynomial (id k) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h1 := congrArg (MvPolynomial.eval (Fin.append (b.repr e) (Finsupp.single j (1 : F)))) hg
    have h2 : ∀ k, MvPolynomial.eval (Fin.append (b.repr e) (Finsupp.single j (1 : F)))
        ((structureTensor b).bilinearPolynomial k) = if j = k then 1 else 0 := by
      intro k
      have h3 := eval_coordinatePolynomialsIn b b b (LinearMap.mul F A) e (b j) k
      rw [Module.Basis.repr_self, LinearMap.mul_apply', (he (b j)).1, Module.Basis.repr_self,
        Finsupp.single_apply] at h3
      exact h3
    simp only [map_sum, MvPolynomial.smul_eval, map_zero, id, h2] at h1
    simpa using h1
  rw [coordinatePolynomialsIn_mul]
  exact Tensor.le_totalComplexity_of_linearIndependent _ id hli


/-- The word of the restriction of the rotation `x ↦ x + j` of `ℤ/n` to the set `D`. -/
def rword (n j : ℕ) (D : Finset ℕ) : List ℕ :=
  (List.range n).map fun x => if x ∈ D then (x + j) % n + 1 else 0

theorem rword_getD (n j : ℕ) (D : Finset ℕ) (x : ℕ) (hx : x < n) :
    (rword n j D).getD x 0 = if x ∈ D then (x + j) % n + 1 else 0 := by
  rw [List.getD_eq_getElem (l := rword n j D) (d := 0) (by simp [rword, hx])]
  simp [rword]

theorem rword_mem (n : ℕ) [NeZero n] (j : ℕ) (hj : j < n) (D : Finset ℕ) :
    rword n j D ∈ (PartialRotationMonoidAlgebras.monoid n).elems := by
  rw [PartialRotationMonoidAlgebras.monoid, ListMonoid.mem_partialMaps]
  refine ⟨by simp [rword], fun v hv => ?_, ?_⟩
  · simp only [rword, List.mem_map, List.mem_range] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    have := Nat.mod_lt (x + j) (Nat.pos_of_ne_zero (NeZero.ne n))
    split_ifs <;> omega
  · simp only [PartialRotationMonoidAlgebras.IsRotation, List.any_eq_true, List.all_eq_true,
      decide_eq_true_eq, List.mem_range]
    refine ⟨j, hj, fun x hx => ?_⟩
    rw [rword_getD n j D x hx]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl

theorem rword_inj (n j j' : ℕ) (hj : j < n) (hj' : j' < n) (D D' : Finset ℕ)
    (hD : D ⊆ Finset.range n) (hD' : D' ⊆ Finset.range n) (hne : D.Nonempty)
    (h : rword n j D = rword n j' D') : j = j' ∧ D = D' := by
  have hg : ∀ x < n, (if x ∈ D then (x + j) % n + 1 else 0) =
      (if x ∈ D' then (x + j') % n + 1 else 0) := fun x hx => by
    rw [← rword_getD n j D x hx, ← rword_getD n j' D' x hx, h]
  have hDD : D = D' := by
    ext x
    constructor
    · intro hx
      have := hg x (Finset.mem_range.mp (hD hx))
      by_contra hx'
      simp only [hx, hx', ↓reduceIte] at this
      omega
    · intro hx
      have := hg x (Finset.mem_range.mp (hD' hx))
      by_contra hx'
      simp only [hx, hx', ↓reduceIte] at this
      omega
  refine ⟨?_, hDD⟩
  obtain ⟨x, hx⟩ := hne
  have := hg x (Finset.mem_range.mp (hD hx))
  rw [← hDD] at this
  simp only [hx, ↓reduceIte, Nat.add_right_cancel_iff] at this
  have h2 : j % n = j' % n := Nat.ModEq.add_left_cancel' x this
  rwa [Nat.mod_eq_of_lt hj, Nat.mod_eq_of_lt hj'] at h2

/-- At least `n 2^n - n + 1` restrictions of rotations: one for each rotation and nonempty
domain, and the empty map. -/
theorem count_lower (n : ℕ) [NeZero n] :
    n * 2 ^ n - n + 1 ≤ (PartialRotationMonoidAlgebras.monoid n).elems.length := by
  classical
  have hnd := (PartialRotationMonoidAlgebras.monoid n).nodup
  have hsub : insert (rword n 0 ∅) (((Finset.range n) ×ˢ ((Finset.range n).powerset.erase ∅)).image
      fun p => rword n p.1 p.2) ⊆ (PartialRotationMonoidAlgebras.monoid n).elems.toFinset := by
    intro w hw
    rw [List.mem_toFinset]
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact rword_mem n 0 (Nat.pos_of_ne_zero (NeZero.ne n)) ∅
    · obtain ⟨⟨j, D⟩, hp, rfl⟩ := Finset.mem_image.mp hw
      exact rword_mem n j (Finset.mem_range.mp (Finset.mem_product.mp hp).1) D
  have hcardP : (((Finset.range n) ×ˢ ((Finset.range n).powerset.erase ∅)).image
      fun p => rword n p.1 p.2).card = n * (2 ^ n - 1) := by
    rw [Finset.card_image_of_injOn, Finset.card_product, Finset.card_range,
      Finset.card_erase_of_mem (Finset.empty_mem_powerset _), Finset.card_powerset,
      Finset.card_range]
    rintro ⟨j, D⟩ hp ⟨j', D'⟩ hp' h
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Finset.mem_range,
      Finset.mem_erase, Finset.mem_powerset] at hp hp'
    obtain ⟨h1, h2⟩ := rword_inj n j j' hp.1 hp'.1 D D' hp.2.2 hp'.2.2
      (Finset.nonempty_iff_ne_empty.mpr hp.2.1) h
    rw [h1, h2]
  have hnot : rword n 0 ∅ ∉ ((Finset.range n) ×ˢ ((Finset.range n).powerset.erase ∅)).image
      fun p => rword n p.1 p.2 := by
    intro hm
    obtain ⟨⟨j, D⟩, hp, he⟩ := Finset.mem_image.mp hm
    simp only [Finset.mem_product, Finset.mem_range, Finset.mem_erase,
      Finset.mem_powerset] at hp
    obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hp.2.1
    have hxn := Finset.mem_range.mp (hp.2.2 hx)
    have := congrArg (fun w => w.getD x 0) he
    simp only [rword_getD n _ _ x hxn, hx, Finset.notMem_empty, ↓reduceIte] at this
    omega
  have h3 := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnd, Finset.card_insert_of_notMem hnot, hcardP] at h3
  have h2 : n * 2 ^ n - n = n * (2 ^ n - 1) := by rw [Nat.mul_sub, mul_one]
  omega

theorem main (n : ℕ) [NeZero n] :
    (n * 2 ^ n - n + 1) ≤ OpenTanuki.StraightLine.totalComplexity (OpenTanuki.coordinatePolynomialsIn (Catalogue.PartialRotationMonoidAlgebras.basis n ℂ) (Catalogue.PartialRotationMonoidAlgebras.basis n ℂ) (Catalogue.PartialRotationMonoidAlgebras.basis n ℂ) (Catalogue.partialRotationMonoidMultiplication n ℂ)) := by
  rw [Catalogue.partialRotationMonoidMultiplication]
  exact le_trans (count_lower n) (unital_le _ (PartialRotationMonoidAlgebras.isUnital n ℂ))

end PartialRotationMonoidAlgebras.R004358