import Catalogue.TwistedDrinfeldDoubles
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the twisted Drinfeld doubles `D^ω(G)` that the record O000276 asserts.

The product of `D^ω(G)` is `⟨h, y⟩⟨g, x⟩ = δ_{y, gxg⁻¹} θ_x(h, g) ⟨hg, x⟩` with
`θ_x(h, g) := ω(h, g, x) ω(hgx(hg)⁻¹, h, g) / ω(h, gxg⁻¹, g)`, the tensor of a partial product on
`G × G` with the coefficients `θ` (`tensor_eq`).

* When `ω` satisfies the 3-cocycle identity
  `ω(b, c, d) ω(a, bc, d) ω(a, b, c) = ω(ab, c, d) ω(a, b, cd)`, the coefficients satisfy the
  twisted 2-cocycle identity `θ_x(h, g) θ_z(hg, k) = θ_z(g, k) θ_z(h, gk)` for `x = kzk⁻¹`, which
  follows from four instances of the 3-cocycle identity (`theta_cocycle`), and `D^ω(G)` is
  associative (`isAssociative`).
* When `ω` is normalized, that is, `ω(a, b, c) = 1` whenever one of `a`, `b`, `c` is `1`, the sum
  `∑_x ⟨1, x⟩` is an identity and `D^ω(G)` is unital (`isUnital`). -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal

namespace TwistedDrinfeldDoubles

variable {G : Type*} [Group G] [DecidableEq G] {N : ℕ} {e : Fin N ≃ G} {F : Type*} [Field F]
  {ω : G → G → G → Fˣ}

/-- The numbering of the basis by the pairs `(h, y) ∈ G × G`: the index `N i + j` stands for
`⟨e i, e j⟩`. -/
def pairEquiv (e : Fin N ≃ G) : Fin (N * N) ≃ G × G :=
  finProdFinEquiv.symm.trans (Equiv.prodCongr e e)

/-- The partial product of the basis: `⟨h, y⟩⟨g, x⟩ = ⟨hg, x⟩` when `y = gxg⁻¹`. -/
def IsProduct (u v w : G × G) : Prop := u.2 = v.1 * v.2 * v.1⁻¹ ∧ w.1 = u.1 * v.1 ∧ w.2 = v.2

/-- Whether a basis element is the product of two others is decidable. -/
instance (u v w : G × G) : Decidable (IsProduct u v w) := by unfold IsProduct; infer_instance

/-- The coefficient `θ_x(h, g) = ω(h, g, x) ω(hgx(hg)⁻¹, h, g) / ω(h, gxg⁻¹, g)` of the product of
`⟨h, y⟩` and `⟨g, x⟩`. -/
def theta (ω : G → G → G → Fˣ) (u v : G × G) : F :=
  ((ω u.1 v.1 v.2 * ω (u.1 * v.1 * v.2 * (u.1 * v.1)⁻¹) u.1 v.1 / ω u.1 (v.1 * v.2 * v.1⁻¹) v.1 :
    Fˣ) : F)

/-- The structure constants of `D^ω(G)` are those of the partial product `IsProduct` with the
coefficients `θ`, numbered by `pairEquiv e`. -/
theorem tensor_eq :
    tensor G N e F ω = numbered (pairEquiv e) (relTensor IsProduct (theta ω)) :=
  rfl

omit [DecidableEq G] in
/-- The twisted 2-cocycle identity `θ_x(h, g) θ_z(hg, k) = θ_z(g, k) θ_z(h, gk)` for `x = kzk⁻¹`,
from four instances of the 3-cocycle identity of `ω`. -/
theorem theta_cocycle
    (hω : ∀ a b c d, ω b c d * ω a (b * c) d * ω a b c = ω (a * b) c d * ω a b (c * d))
    (h g k z : G) :
    theta ω (h, g * (k * z * k⁻¹) * g⁻¹) (g, k * z * k⁻¹) * theta ω (h * g, k * z * k⁻¹) (k, z) =
      theta ω (g, k * z * k⁻¹) (k, z) * theta ω (h, g * k * z * (g * k)⁻¹) (g * k, z) := by
  have e1 : h * g * (k * z * k⁻¹) * (h * g)⁻¹ = h * g * k * z * (h * g * k)⁻¹ := by group
  have e2 : g * (k * z * k⁻¹) * g⁻¹ = g * k * z * (g * k)⁻¹ := by group
  have e3 : h * (g * k) * z * (h * (g * k))⁻¹ = h * g * k * z * (h * g * k)⁻¹ := by group
  have e4 : h * g * k * z * (h * g * k)⁻¹ * h = h * (g * k * z * (g * k)⁻¹) := by group
  have e5 : g * k * z * (g * k)⁻¹ * g = g * (k * z * k⁻¹) := by group
  have e6 : k * z * k⁻¹ * k = k * z := by group
  have h1 := congrArg Units.val (hω h g k z)
  have h2 := congrArg Units.val (hω (h * g * k * z * (h * g * k)⁻¹) h g k)
  have h3 := congrArg Units.val (hω h (g * k * z * (g * k)⁻¹) g k)
  have h4 := congrArg Units.val (hω h g (k * z * k⁻¹) k)
  rw [e4] at h2
  rw [e5] at h3
  rw [e6] at h4
  simp only [theta, e1, e2, e3, Units.val_mul, Units.val_div_eq_div_val] at h1 h2 h3 h4 ⊢
  set w := h * g * k * z * (h * g * k)⁻¹
  set y := g * k * z * (g * k)⁻¹
  set x := k * z * k⁻¹
  have hne : ∀ a b c, (ω a b c : F) ≠ 0 := fun a b c => Units.ne_zero _
  -- solve the four identities for `ω(h, g, x)`, `ω(w, h, g)`, `ω(h, y, g)`, `ω(hg, k, z)`
  have hA : (ω h g x : F) = ω (h * g) x k * ω h g (k * z) / (ω g x k * ω h (g * x) k) :=
    eq_div_of_mul_eq (mul_ne_zero (hne _ _ _) (hne _ _ _)) (by linear_combination h4)
  have hB : (ω w h g : F) = ω (h * y) g k * ω w h (g * k) / (ω h g k * ω w (h * g) k) :=
    eq_div_of_mul_eq (mul_ne_zero (hne _ _ _) (hne _ _ _)) (by linear_combination h2)
  have hC : (ω h y g : F) = ω (h * y) g k * ω h y (g * k) / (ω y g k * ω h (g * x) k) :=
    eq_div_of_mul_eq (mul_ne_zero (hne _ _ _) (hne _ _ _)) (by linear_combination h3)
  have hD : (ω (h * g) k z : F) = ω g k z * ω h (g * k) z * ω h g k / ω h g (k * z) :=
    eq_div_of_mul_eq (hne _ _ _) (by linear_combination -h1)
  rw [hA, hB, hC, hD]
  have := hne (h * g) x k
  have := hne h g (k * z)
  have := hne g x k
  have := hne h (g * x) k
  have := hne (h * y) g k
  have := hne w h (g * k)
  have := hne h g k
  have := hne w (h * g) k
  have := hne h y (g * k)
  have := hne y g k
  have := hne g k z
  have := hne h (g * k) z
  field_simp

/-- When `ω` satisfies the 3-cocycle identity, the structure constants of `D^ω(G)` satisfy the
associativity equations. -/
theorem tensor_assoc
    (hω : ∀ a b c d, ω b c d * ω a (b * c) d * ω a b c = ω (a * b) c d * ω a b (c * d)) :
    IsAssoc (tensor G N e F ω) := by
  have : Fintype G := Fintype.ofEquiv _ e
  rw [tensor_eq]
  refine numbered_assoc _ (relTensor_assoc _ _ (fun u v w w' h h' => ?_) (fun u v w l => ?_)
    (fun u v w l m m' h1 h2 h3 h4 => ?_))
  · exact Prod.ext (h.2.1.trans h'.2.1.symm) (h.2.2.trans h'.2.2.symm)
  · obtain ⟨h, y⟩ := u
    obtain ⟨g, x⟩ := v
    obtain ⟨k, z⟩ := w
    constructor
    · rintro ⟨m, ⟨hy, hm1, hm2⟩, hx, hl1, hl2⟩
      simp only at hy hm1 hm2 hx hl1 hl2
      rw [hm2] at hx
      refine ⟨(g * k, z), ⟨hx, rfl, rfl⟩, ?_, ?_, hl2⟩
      · simp only [hy, hx]; group
      · simp only [hl1, hm1]; group
    · rintro ⟨m, ⟨hx, hm1, hm2⟩, hy, hl1, hl2⟩
      simp only at hx hm1 hm2 hy hl1 hl2
      refine ⟨(h * g, x), ⟨?_, rfl, rfl⟩, hx, ?_, ?_⟩
      · simp only [hy, hm1, hm2, hx]; group
      · simp only [hl1, hm1]; group
      · rw [hl2, hm2]
  · obtain ⟨h, y⟩ := u
    obtain ⟨g, x⟩ := v
    obtain ⟨k, z⟩ := w
    obtain ⟨hy, hm1, hm2⟩ := h1
    obtain ⟨hx, hm1', hm2'⟩ := h3
    simp only at hy hx hm1 hm2 hm1' hm2'
    have hm : m = (h * g, x) := Prod.ext hm1 hm2
    have hm' : m' = (g * k, z) := Prod.ext hm1' hm2'
    subst hm hm' hy hx
    exact theta_cocycle hω h g k z

/-- When `ω` satisfies the 3-cocycle identity, `D^ω(G)` is associative over every field `F`. -/
theorem isAssociative (G : Type*) [Group G] [DecidableEq G] (N : ℕ) (e : Fin N ≃ G) (F : Type*)
    [Field F] (ω : G → G → G → Fˣ)
    (hω : ∀ a b c d, ω b c d * ω a (b * c) d * ω a b c = ω (a * b) c d * ω a b (c * d)) :
    IsAssociative (TwistedDrinfeldDoubles G N e F ω) :=
  isAssociative_iff.2 (StructAlg.mul_assoc_of_isAssoc (tensor_assoc hω))

/-- The coordinates of `∑_x ⟨1, x⟩` on `G × G`. -/
def unitVec (F : Type*) [Field F] (u : G × G) : F := if u.1 = 1 then 1 else 0

/-- When `ω` is normalized, `∑_x ⟨1, x⟩` is a left identity. -/
theorem unit_isLeftUnit [Fintype G] (hn1 : ∀ a b, ω 1 a b = 1) (hn2 : ∀ a b, ω a 1 b = 1) :
    IsLeftUnit (relTensor IsProduct (theta ω)) (unitVec F) := by
  intro v w
  obtain ⟨g, x⟩ := v
  rw [Fintype.sum_prod_type, sum_eq_single 1 (fun b _ hb => sum_eq_zero fun y _ => by
      rw [unitVec, ite_eq_right hb, zero_mul]) (fun h => absurd (mem_univ 1) h),
    sum_eq_single (g * x * g⁻¹) (fun y _ hy => by
      rw [relTensor, ite_eq_right (fun h => hy h.1), mul_zero]) (fun h => absurd (mem_univ _) h)]
  simp only [unitVec, ite_true, one_mul, relTensor, IsProduct, true_and, one_mul]
  by_cases hw : w = (g, x)
  · subst hw
    simp only [and_self, ite_true, theta, hn1, one_mul, div_one]
    simp [hn2]
  · rw [ite_eq_right (fun h => hw (Prod.ext h.1 h.2)), ite_eq_right (fun h => hw h.symm)]

/-- When `ω` is normalized, `∑_x ⟨1, x⟩` is a right identity. -/
theorem unit_isRightUnit [Fintype G] (hn2 : ∀ a b, ω a 1 b = 1) (hn3 : ∀ a b, ω a b 1 = 1) :
    IsRightUnit (relTensor IsProduct (theta ω)) (unitVec F) := by
  intro u w
  obtain ⟨h, y⟩ := u
  rw [Fintype.sum_prod_type, sum_eq_single 1 (fun b _ hb => sum_eq_zero fun x _ => by
      rw [unitVec, ite_eq_right hb, zero_mul]) (fun h => absurd (mem_univ 1) h),
    sum_eq_single y (fun x _ hx => by
      rw [relTensor, ite_eq_right (fun h => hx (by simpa using h.1.symm)), mul_zero])
      (fun h => absurd (mem_univ _) h)]
  simp only [unitVec, ite_true, one_mul, relTensor, IsProduct, mul_one, inv_one, true_and]
  by_cases hw : w = (h, y)
  · subst hw
    simp only [and_self, ite_true, theta, hn2, hn3, mul_one, inv_one, one_mul, div_one,
      Units.val_one]
  · rw [ite_eq_right (fun h => hw (Prod.ext h.1 h.2)), ite_eq_right (fun h => hw h.symm)]

/-- When `ω` is normalized, `D^ω(G)` is unital over every field `F`, with identity
`∑_x ⟨1, x⟩`. -/
theorem isUnital (G : Type*) [Group G] [DecidableEq G] (N : ℕ) (e : Fin N ≃ G) (F : Type*)
    [Field F] (ω : G → G → G → Fˣ) (hn1 : ∀ a b, ω 1 a b = 1) (hn2 : ∀ a b, ω a 1 b = 1)
    (hn3 : ∀ a b, ω a b 1 = 1) : Properties.IsUnital (TwistedDrinfeldDoubles G N e F ω) := by
  have : Fintype G := Fintype.ofEquiv _ e
  have hl := numbered_isLeftUnit (pairEquiv e) (unit_isLeftUnit (F := F) hn1 hn2)
  have hr := numbered_isRightUnit (pairEquiv e) (unit_isRightUnit (F := F) hn2 hn3)
  rw [← tensor_eq] at hl hr
  exact ⟨⟨_, fun x => ⟨StructAlg.mul_of_isLeftUnit hl x, StructAlg.mul_of_isRightUnit hr x⟩⟩⟩

end TwistedDrinfeldDoubles

end Catalogue
