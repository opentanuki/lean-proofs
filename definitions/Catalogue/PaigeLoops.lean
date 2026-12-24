import Catalogue.SplitOctonions
import OpenTanuki.Structures.NormOne
import OpenTanuki.Structures.LoopConstructions

/-! The Paige loops: O000600 (Paige loops).

For a field `F` with `q` elements, `PaigeLoops.Zorn F` is the split octonions over `F` as a unital
ring, with Zorn's product, the identity `e_1 + e_2`, and the conjugation
`(a, u; v, b) ↦ (b, -u; -v, a)` as its involution. The split octonions are alternative
(`PaigeLoops.isAlternative`), so the framework's `NormOne` gives the Moufang loop `M(q)` of the
elements `x` with `x x̄ = x̄ x = 1`, which are the elements of norm `ab - u ⬝ᵥ v = 1`. The Paige loop
`M*(q)` is the quotient of `M(q)` by the congruence `x ~ ±x` (`PaigeLoops.signCon`), whose classes
are the cosets of the center `{±1}`. -/

namespace Catalogue

open OpenTanuki Structures

namespace PaigeLoops

/-- The split octonions over a commutative ring `F` as a unital ring with the conjugation as its
involution: a copy of `SplitOctonions F`. -/
def Zorn (F : Type*) [CommRing F] : Type _ := SplitOctonions F

variable (F : Type*) [CommRing F]

/-- The vector space structure and Zorn's product of the split octonions. -/
instance : NonUnitalNonAssocRing (Zorn F) :=
  inferInstanceAs (NonUnitalNonAssocRing (SplitOctonions F))

/-- The identity `e_1 + e_2` makes the split octonions a unital ring. -/
instance : NonAssocRing (Zorn F) :=
  { (inferInstance : NonUnitalNonAssocRing (Zorn F)) with
    one := SplitOctonions.identity F
    one_mul := SplitOctonions.identity_mul (R := F)
    mul_one := SplitOctonions.mul_identity (R := F) }

/-- The conjugation `(a, u; v, b) ↦ (b, -u; -v, a)` of the split octonions. -/
def conj (x : Zorn F) : Zorn F :=
  splitOctonionConjugation F (x : SplitOctonions F)

/-- The conjugation in coordinates. -/
theorem conj_apply (x : Zorn F) :
    conj F x = (![x 7, -x 1, -x 2, -x 3, -x 4, -x 5, -x 6, x 0] : Fin 8 → F) :=
  funext fun _ => rfl

/-- The product of `Zorn F` is Zorn's product. -/
theorem mul_def (x y : Zorn F) :
    x * y = (SplitOctonions.zornProduct F (x : Fin 8 → F) (y : Fin 8 → F) : Fin 8 → F) :=
  SplitOctonions.mul_eq_zornProduct (R := F) x y

/-- The conjugation `(a, u; v, b) ↦ (b, -u; -v, a)` on coordinate vectors. -/
private def conjVec (x : Fin 8 → F) : Fin 8 → F := ![x 7, -x 1, -x 2, -x 3, -x 4, -x 5, -x 6, x 0]

private theorem conjVec_zornProduct (x y : Fin 8 → F) :
    conjVec F (SplitOctonions.zornProduct F x y) =
      SplitOctonions.zornProduct F (conjVec F y) (conjVec F x) := by
  funext k
  fin_cases k <;>
    simp [conjVec, SplitOctonions.zornProduct, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private theorem zornProduct_left_alternative (x y : Fin 8 → F) :
    SplitOctonions.zornProduct F x (SplitOctonions.zornProduct F x y) =
      SplitOctonions.zornProduct F (SplitOctonions.zornProduct F x x) y := by
  funext k
  fin_cases k <;>
    simp [SplitOctonions.zornProduct, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

private theorem zornProduct_right_alternative (x y : Fin 8 → F) :
    SplitOctonions.zornProduct F (SplitOctonions.zornProduct F y x) x =
      SplitOctonions.zornProduct F y (SplitOctonions.zornProduct F x x) := by
  funext k
  fin_cases k <;>
    simp [SplitOctonions.zornProduct, cross_apply, dotProduct, Fin.sum_univ_three] <;> ring

/-- The conjugation is an involutive anti-automorphism of the product. -/
instance : StarMul (Zorn F) where
  star := conj F
  star_involutive x := by
    rw [conj_apply, conj_apply]
    funext k
    fin_cases k <;> simp
  star_mul x y := by
    rw [mul_def, mul_def]
    exact conjVec_zornProduct F x y

/-- The split octonions are alternative: `x(xy) = (xx)y` and `(yx)x = y(xx)`. -/
theorem isAlternative : Catalogue.Properties.IsAlternative (Zorn F) := by
  intro x y
  refine ⟨?_, ?_⟩
  · rw [mul_def, mul_def, mul_def, mul_def]
    exact zornProduct_left_alternative F x y
  · rw [mul_def, mul_def, mul_def, mul_def]
    exact zornProduct_right_alternative F x y

end PaigeLoops

/-- The loop `M(q)` of the split octonions of norm one over `F`, the elements `x` with
`x x̄ = x̄ x = 1`, under Zorn's product. -/
abbrev PaigeLoops.NormOneLoop (F : Type*) [CommRing F] : Type _ := NormOne (PaigeLoops.Zorn F)

/-- The norm-one split octonions form a loop under Zorn's product, with the conjugate as inverse. -/
instance (F : Type*) [CommRing F] : Loop (PaigeLoops.NormOneLoop F) :=
  NormOne.loop (PaigeLoops.isAlternative F)

namespace PaigeLoops

variable (F : Type*) [CommRing F]

private theorem neg_mul' (x y : NormOneLoop F) : -(x * y).val = (-x.val) * y.val := by
  change -(x.val * y.val) = _
  rw [neg_mul]

/-- The congruence `x ~ y` when `y = x` or `y = -x` on the norm-one split octonions, whose classes
are the cosets of the center `{±1}`. -/
def signCon : LoopCon (NormOneLoop F) where
  r x y := x = y ∨ x.val = -y.val
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (h | h)
      · exact Or.inl h.symm
      · exact Or.inr (by rw [h, neg_neg])
    · rintro x y z (h | h) (h' | h')
      · exact Or.inl (h.trans h')
      · exact Or.inr (by rw [h, h'])
      · exact Or.inr (by rw [h, ← h'])
      · exact Or.inl (Subtype.ext (by rw [h, h', neg_neg]))
  mul := by
    rintro a b c d (h | h) (h' | h')
    · exact Or.inl (by rw [h, h'])
    · right
      change a.val * c.val = -(b.val * d.val)
      rw [h, h', mul_neg]
    · right
      change a.val * c.val = -(b.val * d.val)
      rw [h, h', neg_mul]
    · left
      apply Subtype.ext
      change a.val * c.val = b.val * d.val
      rw [h, h', neg_mul_neg]
  ldiv := by
    have hs : ∀ x : Zorn F, star (-x) = -star x := fun x => map_neg (splitOctonionConjugation F) x
    rintro a b c d (h | h) (h' | h')
    · exact Or.inl (by rw [h, h'])
    · right
      change star a.val * c.val = -(star b.val * d.val)
      rw [h, h', mul_neg]
    · right
      change star a.val * c.val = -(star b.val * d.val)
      rw [h, h', hs, neg_mul]
    · left
      apply Subtype.ext
      change star a.val * c.val = star b.val * d.val
      rw [h, h', hs, neg_mul_neg]
  rdiv := by
    have hs : ∀ x : Zorn F, star (-x) = -star x := fun x => map_neg (splitOctonionConjugation F) x
    rintro a b c d (h | h) (h' | h')
    · exact Or.inl (by rw [h, h'])
    · right
      change a.val * star c.val = -(b.val * star d.val)
      rw [h, h', hs, mul_neg]
    · right
      change a.val * star c.val = -(b.val * star d.val)
      rw [h, h', neg_mul]
    · left
      apply Subtype.ext
      change a.val * star c.val = b.val * star d.val
      rw [h, h', hs, neg_mul_neg]

end PaigeLoops

/-- The Paige loop `M*(q)` over a field `F` with `q` elements: the norm-one split octonions over `F`
modulo `±1`, with the product induced by Zorn's product. -/
abbrev PaigeLoops (F : Type*) [Field F] : Type _ := (PaigeLoops.signCon F).Quotient

/-- The class `±x` of a norm-one split octonion `x` in the Paige loop. -/
def PaigeLoops.mk (F : Type*) [Field F] (x : PaigeLoops.NormOneLoop F) : PaigeLoops F :=
  (PaigeLoops.signCon F).mk' x

end Catalogue
