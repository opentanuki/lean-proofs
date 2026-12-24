import Catalogue.FiniteSemifields
import Catalogue.Properties.Support.Nonassociative
import Mathlib.RingTheory.LittleWedderburn

/-! The properties of the finite semifields that the record O000221 asserts, for every prime `p`,
every `N ≥ 1`, and every structure tensor `T` over `ZMod p` that is the product of a semifield.

* The semifield is unital (`isUnital`), since the definition requires an identity.
* The semifield is a division algebra (`isDivisionAlgebra`): it has no zero divisors, so
  multiplication by a nonzero element on either side is injective, hence bijective on the finite
  space `(ZMod p)^N`.
* An associative semifield is a finite domain, hence a field by Wedderburn's little theorem
  (`isCommutative_of_isAssociative`). So a semifield that is not a field, as the record's label
  requires, is not associative (`not_isAssociative`). The definition does not encode the label, so
  the statement assumes that the semifield is not a field, that is, not both associative and
  commutative. -/

namespace Catalogue.FiniteSemifields

open Properties

variable {p N : ℕ} [Fact p.Prime] {T : OpenTanuki.Tensor N N N (ZMod p)}

/-- For every prime `p` and every semifield tensor `T` of size `N` over `ZMod p`, the finite
semifield with structure tensor `T` is unital. -/
theorem isUnital (hT : IsSemifieldTensor p N T) : Properties.IsUnital (FiniteSemifields p N T hT) :=
  ⟨⟨hT.1.choose, fun x => hT.1.choose_spec x⟩⟩

/-- In the finite semifield, `xy = 0` only when `x = 0` or `y = 0`. -/
private theorem eq_zero_or_eq_zero (hT : IsSemifieldTensor p N T) {x y : FiniteSemifields p N T hT}
    (h : x * y = 0) : x = 0 ∨ y = 0 :=
  hT.2 x y h

/-- The finite semifield of positive dimension has an element other than `0`. -/
private theorem nontrivial (hT : IsSemifieldTensor p N T) (hN : 0 < N) :
    Nontrivial (FiniteSemifields p N T hT) :=
  ⟨⟨StructAlg.basis ⟨0, hN⟩, 0, fun h => one_ne_zero (α := ZMod p) (by
    have := congrArg (fun v : FiniteSemifields p N T hT => v ⟨0, hN⟩) h
    simp [StructAlg.basis_apply] at this)⟩⟩

/-- For every prime `p`, every `N ≥ 1`, and every semifield tensor `T` of size `N` over `ZMod p`,
the finite semifield with structure tensor `T` is a division algebra. -/
theorem isDivisionAlgebra (hT : IsSemifieldTensor p N T) (hN : 0 < N) :
    IsDivisionAlgebra (FiniteSemifields p N T hT) := by
  have : Finite (FiniteSemifields p N T hT) := inferInstanceAs (Finite (Fin N → ZMod p))
  refine ⟨nontrivial hT hN, fun a ha => ⟨Finite.injective_iff_bijective.1 fun x y hxy => ?_,
    Finite.injective_iff_bijective.1 fun x y hxy => ?_⟩⟩
  · have h : a * (x - y) = 0 := by rw [mul_sub]; exact sub_eq_zero.2 hxy
    exact sub_eq_zero.1 ((eq_zero_or_eq_zero hT h).resolve_left ha)
  · have h : (x - y) * a = 0 := by rw [sub_mul]; exact sub_eq_zero.2 hxy
    exact sub_eq_zero.1 ((eq_zero_or_eq_zero hT h).resolve_right ha)

/-- Wedderburn's little theorem for semifields: for every prime `p`, every `N ≥ 1`, and every
semifield tensor `T` of size `N` over `ZMod p`, a finite semifield that is associative is
commutative, and hence a field. -/
theorem isCommutative_of_isAssociative (hT : IsSemifieldTensor p N T) (hN : 0 < N)
    (h : IsAssociative (FiniteSemifields p N T hT)) :
    IsCommutative (FiniteSemifields p N T hT) := by
  obtain ⟨e, he⟩ := hT.1
  let _ : Ring (FiniteSemifields p N T hT) :=
    StructAlg.ring e (fun x => (he x).1) (fun x => (he x).2) (isAssociative_iff.1 h)
  have := nontrivial hT hN
  have : NoZeroDivisors (FiniteSemifields p N T hT) := ⟨fun h0 => eq_zero_or_eq_zero hT h0⟩
  have : IsDomain (FiniteSemifields p N T hT) := NoZeroDivisors.to_isDomain _
  have : Finite (FiniteSemifields p N T hT) := inferInstanceAs (Finite (Fin N → ZMod p))
  exact isCommutative_iff.2 (Finite.isDomain_to_isField _).mul_comm

/-- For every prime `p`, every `N ≥ 1`, and every semifield tensor `T` of size `N` over `ZMod p`
whose semifield is not a field, that is, not both associative and commutative, as the record's
label requires, the finite semifield with structure tensor `T` is not associative. -/
theorem not_isAssociative (hT : IsSemifieldTensor p N T) (hN : 0 < N)
    (hnf : ¬(IsAssociative (FiniteSemifields p N T hT) ∧
      IsCommutative (FiniteSemifields p N T hT))) :
    ¬IsAssociative (FiniteSemifields p N T hT) :=
  fun h => hnf ⟨h, isCommutative_of_isAssociative hT hN h⟩

end Catalogue.FiniteSemifields
