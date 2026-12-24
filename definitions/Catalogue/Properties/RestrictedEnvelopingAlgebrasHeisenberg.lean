import Catalogue.RestrictedEnvelopingAlgebrasHeisenberg
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the restricted enveloping algebras `u(h_{2m+1})` of the Heisenberg Lie
algebras that the record O000279 asserts and that are proved here, and their commutativity.

* The monomial `1 = x^0 y^0 z^0` is an identity, so `u(h_{2m+1})` is unital (`isUnital`): with the
  zero exponent vector on one side, the structure constant forces the shift `k` to vanish and the
  other exponent vector to equal the result (`coeff_zero_left`, `coeff_zero_right`).
* For `m ≥ 1` and `p ≥ 2` it is not commutative (`not_isCommutative`): `y_1 x_1 = x_1 y_1 - z`, so
  the coordinate of `y_1 x_1` at `z` is `-1`, while that of `x_1 y_1` is `0`.

The claims that `u(h_{2m+1})` is associative and local rest on the normal-ordering identity behind
the structure constants, which is not proved here. -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal

namespace RestrictedEnvelopingAlgebrasHeisenberg

/-- Every position of the exponent vector is that of some `x_i`, some `y_i`, or `z`. -/
theorem pos_cases {m : ℕ} (t : Fin (2 * m + 1)) :
    (∃ i, t = posX i) ∨ (∃ i, t = posY i) ∨ t = posZ m := by
  by_cases h1 : (t : ℕ) < m
  · exact Or.inl ⟨⟨t, h1⟩, Fin.ext rfl⟩
  by_cases h2 : (t : ℕ) < 2 * m
  · exact Or.inr (Or.inl ⟨⟨t - m, by omega⟩, Fin.ext (by simp only [posY]; omega)⟩)
  · exact Or.inr (Or.inr (Fin.ext (by simp only [posZ]; have := t.isLt; omega)))

/-- Two exponent vectors that agree at the positions of the `x_i`, the `y_i`, and `z` are equal. -/
theorem vec_ext {m p : ℕ} {v w : Fin (2 * m + 1) → Fin p} (hx : ∀ i, v (posX i) = w (posX i))
    (hy : ∀ i, v (posY i) = w (posY i)) (hz : v (posZ m) = w (posZ m)) : v = w := by
  funext t
  rcases pos_cases t with ⟨i, rfl⟩ | ⟨i, rfl⟩ | rfl
  exacts [hx i, hy i, hz]

/-- The structure constants with the monomial `1` on the left: `coeff 0 v w` is `1` when `v = w`
and `0` otherwise. -/
theorem coeff_zero_left {m p : ℕ} (hp : 0 < p) (v w : Fin (2 * m + 1) → Fin p) :
    coeff m p (fun _ => ⟨0, hp⟩) v w = if v = w then 1 else 0 := by
  unfold coeff
  by_cases hvw : v = w
  · subst hvw
    rw [ite_eq_left ⟨fun i => by simp, by simp⟩, ite_eq_left rfl]
    simp
  · rw [ite_eq_right, ite_eq_right hvw]
    rintro ⟨h, hz⟩
    apply hvw
    have hk : ∀ i, (v (posX i) : ℕ) - w (posX i) = 0 := fun i => by
      have := (h i).2.1
      simp only [zero_add] at this
      omega
    refine vec_ext (fun i => Fin.ext ?_) (fun i => Fin.ext ?_) (Fin.ext ?_)
    · have := (h i).1; have := hk i; simp only [zero_add] at *; omega
    · have := (h i).2.2.2; simp only [zero_add, hk i] at this ⊢; omega
    · simp only [zero_add, hk, sum_const_zero, add_zero] at hz; exact hz.symm

/-- The structure constants with the monomial `1` on the right: `coeff u 0 w` is `1` when `u = w`
and `0` otherwise. -/
theorem coeff_zero_right {m p : ℕ} (hp : 0 < p) (u w : Fin (2 * m + 1) → Fin p) :
    coeff m p u (fun _ => ⟨0, hp⟩) w = if u = w then 1 else 0 := by
  unfold coeff
  by_cases huw : u = w
  · subst huw
    rw [ite_eq_left ⟨fun i => by simp, by simp⟩, ite_eq_left rfl]
    simp
  · rw [ite_eq_right, ite_eq_right huw]
    rintro ⟨h, hz⟩
    apply huw
    have hk : ∀ i, (u (posX i) : ℕ) - w (posX i) = 0 := fun i => by
      have := (h i).2.2.1
      simp only [add_zero] at this
      omega
    refine vec_ext (fun i => Fin.ext ?_) (fun i => Fin.ext ?_) (Fin.ext ?_)
    · have := (h i).1; have := hk i; simp only [add_zero] at *; omega
    · have := (h i).2.2.2; simp only [add_zero, hk i] at this ⊢; omega
    · simp only [add_zero, hk, sum_const_zero] at hz; exact hz.symm

/-- For `p ≥ 1`, `u(h_{2m+1})` is unital, with identity the monomial `1`, over every field `F` of
characteristic `p`. -/
theorem isUnital (m : ℕ) {p : ℕ} (hp : 0 < p) (F : Type*) [Field F] [CharP F p] :
    Properties.IsUnital (RestrictedEnvelopingAlgebrasHeisenberg m p F) := by
  refine StructAlg.isUnital_of_tensor ((indexEquiv m p).symm fun _ => ⟨0, hp⟩)
    (fun j k => ?_) (fun i k => ?_)
  · simp only [tensor, numbered, Equiv.apply_symm_apply, coeff_zero_left hp,
      (indexEquiv m p).injective.eq_iff]
    split_ifs <;> simp
  · simp only [tensor, numbered, Equiv.apply_symm_apply, coeff_zero_right hp,
      (indexEquiv m p).injective.eq_iff]
    split_ifs <;> simp

/-- The exponent vector with a single exponent `1` at the position `t`. -/
def single {m p : ℕ} (hp : 1 < p) (t : Fin (2 * m + 1)) : Fin (2 * m + 1) → Fin p :=
  fun s => if s = t then ⟨1, hp⟩ else ⟨0, by omega⟩

theorem single_apply {m p : ℕ} (hp : 1 < p) (t s : Fin (2 * m + 1)) :
    (single hp t s : ℕ) = if s = t then 1 else 0 := by
  unfold single; split_ifs <;> rfl

/-- For `m ≥ 1` and `p ≥ 2`, `u(h_{2m+1})` is not commutative over any field `F` of characteristic
`p`: the coordinate of `y_1 x_1` at `z` is `-1`, while that of `x_1 y_1` is `0`. -/
theorem not_isCommutative {m p : ℕ} (hm : 1 ≤ m) (hp : 1 < p) (F : Type*) [Field F] [CharP F p] :
    ¬IsCommutative (RestrictedEnvelopingAlgebrasHeisenberg m p F) := by
  let i₀ : Fin m := ⟨0, hm⟩
  let x := single (m := m) hp (posX i₀)
  let y := single (m := m) hp (posY i₀)
  let z := single (m := m) hp (posZ m)
  have hXY : ∀ i j : Fin m, posX i ≠ posY j := fun i j h => by
    have := congrArg Fin.val h; simp only [posX, posY] at this; omega
  have hXZ : ∀ i : Fin m, posX i ≠ posZ m := fun i h => by
    have := congrArg Fin.val h; simp only [posX, posZ] at this; omega
  have hYZ : ∀ i : Fin m, posY i ≠ posZ m := fun i h => by
    have := congrArg Fin.val h; simp only [posY, posZ] at this; omega
  have hX : ∀ i j : Fin m, posX i = posX j ↔ i = j := fun i j =>
    ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simpa [posX] using this), fun h => h ▸ rfl⟩
  have hY : ∀ i j : Fin m, posY i = posY j ↔ i = j := fun i j =>
    ⟨fun h => Fin.ext (by have := congrArg Fin.val h; simp only [posY] at this; omega),
      fun h => h ▸ rfl⟩
  -- `coeff y x z = -1`
  have hyx : coeff m p y x z = -1 := by
    unfold coeff
    simp only [x, y, z, single_apply, hX, hY, (hXY _ _).symm, hXY, hXZ, hYZ, ite_true, ite_false,
      zero_add, add_zero, Fin.ext_iff]
    rw [ite_eq_left]
    · rw [prod_eq_single i₀ (fun i _ hi => by simp [Fin.ext_iff] at hi ⊢; simp [hi])
        (fun h => absurd (mem_univ _) h)]
      simp
    · refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : (i : ℕ) = 0 <;> simp [hi]
      · rw [sum_eq_single i₀ (fun i _ hi => by simp [Fin.ext_iff] at hi ⊢; simp [hi])
          (fun h => absurd (mem_univ _) h)]
        simp [i₀]
        show ¬(2 * m = m + 0) ∧ ¬(2 * m = 0)
        omega
  -- `coeff x y z = 0`
  have hxy : coeff m p x y z = 0 := by
    unfold coeff
    rw [ite_eq_right]
    rintro ⟨h, -⟩
    have := (h i₀).2.1
    simp only [x, y, z, single_apply, (hXY _ _).symm, hXY, hXZ, ite_true, ite_false,
      add_zero] at this
    omega
  refine not_isCommutative_of_tensor (i := (indexEquiv m p).symm y) (j := (indexEquiv m p).symm x)
    (k := (indexEquiv m p).symm z) ?_
  simp only [tensor, numbered, Equiv.apply_symm_apply, hyx, hxy, Int.cast_neg, Int.cast_one,
    Int.cast_zero]
  exact neg_ne_zero.2 one_ne_zero

end RestrictedEnvelopingAlgebrasHeisenberg

end Catalogue
