import Catalogue.TaftAlgebras
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the Taft algebras `T_n(ζ)` that the record O000278 asserts, and their
commutativity.

* `T_n(ζ)` is associative (`isAssociative`) and unital, with identity `g^0 x^0` (`isUnital`), over
  every field `F` and for every primitive `n`-th root of unity `ζ`.
* For `n ≥ 2` it is not commutative (`not_isCommutative`): `gx` is a basis element and
  `xg = ζ gx` with `ζ ≠ 1`. -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal

namespace TaftAlgebras

/-- `T_n(ζ)` is associative over every field `F`, for every primitive `n`-th root of unity `ζ`. -/
theorem isAssociative (n : ℕ) (F : Type*) [Field F] (ζ : F) (hζ : IsPrimitiveRoot ζ n) :
    IsAssociative (TaftAlgebras n F ζ hζ) :=
  isAssociative_ring

/-- `T_n(ζ)` is unital, with identity `g^0 x^0`, over every field `F`, for every primitive `n`-th
root of unity `ζ`. -/
theorem isUnital (n : ℕ) (F : Type*) [Field F] (ζ : F) (hζ : IsPrimitiveRoot ζ n) :
    Properties.IsUnital (TaftAlgebras n F ζ hζ) :=
  isUnital_ring

/-- For `n ≥ 2`, `T_n(ζ)` is not commutative over any field `F`, for every primitive `n`-th root of
unity `ζ`: `xg = ζ gx` with `ζ ≠ 1`. -/
theorem not_isCommutative {n : ℕ} (hn : 2 ≤ n) (F : Type*) [Field F] (ζ : F)
    (hζ : IsPrimitiveRoot ζ n) : ¬IsCommutative (TaftAlgebras n F ζ hζ) := by
  let g : Fin n × Fin n := (⟨1, by omega⟩, ⟨0, by omega⟩)
  let x : Fin n × Fin n := (⟨0, by omega⟩, ⟨1, by omega⟩)
  let gx : Fin n × Fin n := (⟨1, by omega⟩, ⟨1, by omega⟩)
  refine not_isCommutative_of_tensor (i := finProdFinEquiv g) (j := finProdFinEquiv x)
    (k := finProdFinEquiv gx) ?_
  have h1 : (1 : ℕ) % n = 1 := Nat.mod_eq_of_lt (by omega)
  simp only [tensor, numbered, relTensor, Equiv.symm_apply_apply, g, x, gx, add_zero, zero_add,
    h1, and_self, ite_true, mul_zero, mul_one, pow_zero, pow_one]
  exact fun h => hζ.ne_one (by omega) h.symm

end TaftAlgebras

end Catalogue
