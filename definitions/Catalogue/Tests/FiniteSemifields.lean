import Catalogue.FiniteSemifields

/-! Checks of the finite semifield definitions against the records O000221, M000471, M000703,
M000704, and M000705, on the two nonfield semifields of order `16`, which represent the record's
classes `S_{2^4} #2` and `#3` (the sources do not say which is which). They were computed outside
Lean from the spread sets of Lavrauw and Sheekey (The tensor rank of semifields of order 16 and 81,
Section 4): `S₁`, with basis `33825, 51250, 63940, 24136` and a nucleus of order `4`, and `S₂`, with
basis `33825, 22594, 11684, 51864` and trivial nuclei; the integer `∑ a_{ij} 2^(4(i-1)+(j-1))`
encodes the matrix `(a_{ij})`. The presemifield product is `u ∘ y := (∑ u_i A_i) y` and the
semifield `x ⋆ y := R⁻¹(x) ∘ y` with `R(x) := x ∘ e_0`, whose identity is `e_0`; the computation
outside Lean confirms that the left, middle, and right nuclei have `4` elements for `S₁` and `2` for
`S₂`. The values at `x = (0, 0, 1, 1)`, `y = (0, 1, 1, 1)`, and `z = (0, 0, 1, 1)` come from the
same products. Here `IsSemifieldTensor` is checked by evaluating all `256` products. -/

namespace Catalogue.Tests.FiniteSemifields

open Catalogue OpenTanuki MvPolynomial Module

instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The structure tensor of `S₁`, `T₁ i j = e_i ⋆ e_j`. -/
def T₁ : Tensor 4 4 4 (ZMod 2) :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], ![1, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 1]],
    ![![0, 0, 1, 0], ![0, 0, 1, 1], ![1, 0, 1, 0], ![1, 1, 0, 1]],
    ![![0, 0, 0, 1], ![0, 0, 1, 0], ![0, 1, 1, 1], ![1, 0, 1, 0]]]

/-- The structure tensor of `S₂`, `T₂ i j = e_i ⋆ e_j`. -/
def T₂ : Tensor 4 4 4 (ZMod 2) :=
  ![![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1]],
    ![![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1], ![1, 1, 1, 1]],
    ![![0, 0, 1, 0], ![0, 1, 0, 1], ![1, 0, 1, 0], ![0, 1, 1, 0]],
    ![![0, 0, 0, 1], ![1, 0, 0, 0], ![0, 1, 0, 1], ![0, 0, 1, 0]]]

theorem semifield₁ : IsSemifieldTensor 2 4 T₁ := by
  refine ⟨⟨![1, 0, 0, 0], ?_⟩, ?_⟩ <;> unfold Tensor.eval T₁ <;> decide

theorem semifield₂ : IsSemifieldTensor 2 4 T₂ := by
  refine ⟨⟨![1, 0, 0, 0], ?_⟩, ?_⟩ <;> unfold Tensor.eval T₂ <;> decide

/-- The element of `S₁` with coordinates `v`. -/
def el₁ (v : Fin 4 → ZMod 2) : FiniteSemifields 2 4 T₁ semifield₁ := v

/-- The element of `S₂` with coordinates `v`. -/
def el₂ (v : Fin 4 → ZMod 2) : FiniteSemifields 2 4 T₂ semifield₂ := v

/-! `S₁`: `xy = (1, 0, 1, 1)`, `yx = (1, 0, 0, 0)`, `x^2 = (1, 0, 1, 0)`, and
`(xy)z - x(yz) = (1, 0, 1, 0)`. -/

example : finiteSemifieldMultiplication 2 4 T₁ semifield₁ (el₁ ![0, 0, 1, 1]) (el₁ ![0, 1, 1, 1]) =
    el₁ ![1, 0, 1, 1] := by
  funext k
  fin_cases k <;> rfl

example : finiteSemifieldCommutator 2 4 T₁ semifield₁ (el₁ ![0, 0, 1, 1]) (el₁ ![0, 1, 1, 1]) =
    el₁ ![0, 0, 1, 1] := by
  funext k
  fin_cases k <;> rfl

example : finiteSemifieldAssociator 2 4 T₁ semifield₁ (el₁ ![0, 0, 1, 1]) (el₁ ![0, 1, 1, 1])
    (el₁ ![0, 0, 1, 1]) = el₁ ![1, 0, 1, 0] := by
  rw [finiteSemifieldAssociator, associatorMap_apply]
  funext k
  fin_cases k <;> rfl

example : (fun k => eval ![0, 0, 1, 1] (finiteSemifieldSquaring 2 4 T₁ semifield₁ k)) =
    ![1, 0, 1, 0] := by
  funext k
  have e := eval_diagonalPolynomial (FiniteSemifields.basis 2 4 T₁ semifield₁)
    (FiniteSemifields.basis 2 4 T₁ semifield₁)
    (LinearMap.mul (ZMod 2) (FiniteSemifields 2 4 T₁ semifield₁)) (el₁ ![0, 0, 1, 1]) k
  simp only [FiniteSemifields.basis, StructAlg.basis_repr] at e
  rw [finiteSemifieldSquaring]
  refine e.trans ?_
  fin_cases k <;> rfl

/-! `S₂`: `xy = (0, 1, 1, 0)`, `yx = (0, 1, 0, 1)`, `x^2 = (1, 0, 1, 1)`, and
`(xy)z - x(yz) = (1, 0, 1, 1)`. -/

example : finiteSemifieldMultiplication 2 4 T₂ semifield₂ (el₂ ![0, 0, 1, 1]) (el₂ ![0, 1, 1, 1]) =
    el₂ ![0, 1, 1, 0] := by
  funext k
  fin_cases k <;> rfl

example : finiteSemifieldCommutator 2 4 T₂ semifield₂ (el₂ ![0, 0, 1, 1]) (el₂ ![0, 1, 1, 1]) =
    el₂ ![0, 0, 1, 1] := by
  funext k
  fin_cases k <;> rfl

example : finiteSemifieldAssociator 2 4 T₂ semifield₂ (el₂ ![0, 0, 1, 1]) (el₂ ![0, 1, 1, 1])
    (el₂ ![0, 0, 1, 1]) = el₂ ![1, 0, 1, 1] := by
  rw [finiteSemifieldAssociator, associatorMap_apply]
  funext k
  fin_cases k <;> rfl

example : (fun k => eval ![0, 0, 1, 1] (finiteSemifieldSquaring 2 4 T₂ semifield₂ k)) =
    ![1, 0, 1, 1] := by
  funext k
  have e := eval_diagonalPolynomial (FiniteSemifields.basis 2 4 T₂ semifield₂)
    (FiniteSemifields.basis 2 4 T₂ semifield₂)
    (LinearMap.mul (ZMod 2) (FiniteSemifields 2 4 T₂ semifield₂)) (el₂ ![0, 0, 1, 1]) k
  simp only [FiniteSemifields.basis, StructAlg.basis_repr] at e
  rw [finiteSemifieldSquaring]
  refine e.trans ?_
  fin_cases k <;> rfl

end Catalogue.Tests.FiniteSemifields
