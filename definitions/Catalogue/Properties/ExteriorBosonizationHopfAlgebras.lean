import Catalogue.ExteriorBosonizationHopfAlgebras
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the Hopf algebras `E(n)` that the record O000277 asserts, and their
commutativity.

* `E(n)` is associative (`isAssociative`) and unital, with identity `g^0 x_∅` (`isUnital`), over
  every field `F`.
* For `n ≥ 1`, over every field in which `2 ≠ 0`, it is not commutative (`not_isCommutative`):
  `gx_1` is a basis element and `x_1 g = -gx_1`. -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal

namespace ExteriorBosonizationHopfAlgebras

/-- `E(n)` is associative over every field `F`. -/
theorem isAssociative (n : ℕ) (F : Type*) [Field F] :
    IsAssociative (ExteriorBosonizationHopfAlgebras n F) :=
  isAssociative_ring

/-- `E(n)` is unital, with identity `g^0 x_∅`, over every field `F`. -/
theorem isUnital (n : ℕ) (F : Type*) [Field F] :
    Properties.IsUnital (ExteriorBosonizationHopfAlgebras n F) :=
  isUnital_ring

/-- The set `{1}`, with the binary digits `1`, has one element. -/
theorem card_one {n : ℕ} (hn : 1 ≤ n) : card n 1 = 1 := by
  rw [card, Finset.card_eq_one]
  refine ⟨⟨0, hn⟩, Finset.ext fun s => ?_⟩
  simp only [mem_filter, mem_univ, true_and, mem_singleton, Fin.ext_iff,
    Nat.testBit_one_eq_true_iff_self_eq_zero]

/-- For `n ≥ 1`, `E(n)` is not commutative over any field `F` in which `2 ≠ 0`: `gx_1` is a basis
element and `x_1 g = -gx_1`. -/
theorem not_isCommutative {n : ℕ} (hn : 1 ≤ n) {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    ¬IsCommutative (ExteriorBosonizationHopfAlgebras n F) := by
  have h1 : 1 < 2 ^ n := Nat.one_lt_two_pow (by omega)
  let g : Fin 2 × Fin (2 ^ n) := (1, ⟨0, by omega⟩)
  let x : Fin 2 × Fin (2 ^ n) := (0, ⟨1, h1⟩)
  let gx : Fin 2 × Fin (2 ^ n) := (1, ⟨1, h1⟩)
  refine not_isCommutative_of_tensor (i := (indexEquiv n).symm g) (j := (indexEquiv n).symm x)
    (k := (indexEquiv n).symm gx) ?_
  have hs1 : sign n F 0 1 = 1 := by simp [sign]
  have hs2 : sign n F 1 0 = 1 := by simp [sign]
  simp only [tensor, numbered, relTensor, Equiv.apply_symm_apply, g, x, gx]
  simp only [Fin.isValue, Fin.val_one, Fin.val_zero, Nat.zero_and, Nat.and_zero, Nat.zero_xor,
    Nat.xor_zero, add_zero, zero_add, Nat.one_mod, and_self, ite_true, zero_mul, pow_zero,
    hs1, hs2, card_one hn, pow_one, mul_one]
  intro h
  apply h2
  linear_combination h

end ExteriorBosonizationHopfAlgebras

end Catalogue
