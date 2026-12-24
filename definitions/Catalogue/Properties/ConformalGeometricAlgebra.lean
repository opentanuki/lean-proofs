import Catalogue.ConformalGeometricAlgebra
import Catalogue.Properties.CliffordAlgebras

/-! The properties of conformal geometric algebra `Cl_{4,1}(R)` that the record O000347 asserts.

* Conformal geometric algebra is unital, with identity `1 = e_∅` (`isUnital`), and associative
  (`isAssociative`), over every commutative ring.
* It is not commutative over every commutative ring in which `2 ≠ 0` (`not_isCommutative`), and
  commutative over every commutative ring in which `2 = 0` (`isCommutative_of_two_eq_zero`).
* It is not a division algebra over any nonzero commutative ring (`not_isDivisionAlgebra`), since
  `(1 + e_1)(1 - e_1) = 1 - e_1^2 = 0`.
* Over every field `F` in which `2 ≠ 0` it is semisimple (`isSemisimple`), and over every field
  in which `-1` is not a square, such as the real numbers, it is simple (`isSimple`).

Conformal geometric algebra is the Clifford algebra `Cl_{4,1}(R)`, so the first four properties
are those of `Catalogue.Properties.CliffordAlgebras`. It has an odd number `5` of generators, and
its pseudoscalar `ω = e_{12345}` squares to `-1` (`sign_pseudoscalar`). Conjugation by the
generators reduces a nonzero two-sided ideal, or the Jacobson radical, to an element `α + βω`,
whose product with `α - βω` is `α^2 + β^2` (`Blade.isSimple_of_odd`,
`Blade.isSemisimple_of_odd`). -/

namespace Catalogue

open OpenTanuki Finset Properties

namespace ConformalGeometricAlgebra

/-- Conformal geometric algebra is unital: `1 = e_∅` is a two-sided identity. -/
theorem isUnital (R : Type*) [CommRing R] : Properties.IsUnital (ConformalGeometricAlgebra R) :=
  CliffordAlgebras.isUnital 4 1 R

/-- Conformal geometric algebra is associative, over every commutative ring. -/
theorem isAssociative (R : Type*) [CommRing R] : IsAssociative (ConformalGeometricAlgebra R) :=
  CliffordAlgebras.isAssociative 4 1 R

/-- Conformal geometric algebra is not commutative over every commutative ring in which `2 ≠ 0`:
`e_1 e_2 = e_{12} = -e_2 e_1`. -/
theorem not_isCommutative {R : Type*} [CommRing R] (h2 : (2 : R) ≠ 0) :
    ¬IsCommutative (ConformalGeometricAlgebra R) :=
  CliffordAlgebras.not_isCommutative (by norm_num) h2

/-- Conformal geometric algebra is commutative over every commutative ring in which `2 = 0`, such
as a ring of characteristic `2`. -/
theorem isCommutative_of_two_eq_zero {R : Type*} [CommRing R] (h2 : (2 : R) = 0) :
    IsCommutative (ConformalGeometricAlgebra R) :=
  CliffordAlgebras.isCommutative_of_two_eq_zero 4 1 h2

/-- Conformal geometric algebra is not a division algebra over any nonzero commutative ring:
`(1 + e_1)(1 - e_1) = 1 - e_1^2 = 0`. -/
theorem not_isDivisionAlgebra (R : Type*) [CommRing R] [Nontrivial R] :
    ¬IsDivisionAlgebra (ConformalGeometricAlgebra R) :=
  Blade.not_isDivisionAlgebra_of_square_one _ (i := ⟨0, by norm_num⟩) (by simp)
    CliffordAlgebras.tensor_eq_blade

/-- The pseudoscalar `e_{12345}` of conformal geometric algebra squares to `-1`. -/
theorem sign_pseudoscalar (R : Type*) [CommRing R] :
    Blade.sign (fun i : Fin (4 + 1) => if 4 ≤ (i : ℕ) then (-1 : R) else 1) (2 ^ (4 + 1) - 1)
      (2 ^ (4 + 1) - 1) = -1 := by
  have hs : Blade.swaps (4 + 1) (2 ^ (4 + 1) - 1) (2 ^ (4 + 1) - 1) = 10 := by decide +kernel
  have hb : ∀ s : Fin (4 + 1), (2 ^ (4 + 1) - 1).testBit (s : ℕ) = true := fun s => by
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true s.2
  rw [Blade.sign, hs, prod_eq_single (⟨4, by norm_num⟩ : Fin (4 + 1))]
  · rw [ite_eq_left ⟨hb _, hb _⟩, ite_eq_left (le_refl 4)]
    norm_num
  · intro s _ hs4
    rw [ite_eq_left ⟨hb s, hb s⟩, ite_eq_right]
    intro h
    exact hs4 (Fin.ext (show (s : ℕ) = 4 by have := s.2; omega))
  · simp

/-- Conformal geometric algebra is semisimple over every field in which `2 ≠ 0`. -/
theorem isSemisimple (F : Type*) [Field F] (h2 : (2 : F) ≠ 0) :
    IsSemisimple (ConformalGeometricAlgebra F) :=
  Blade.isSemisimple_of_odd _ (fun i => by split_ifs <;> simp) (by decide) h2
    CliffordAlgebras.tensor_eq_blade _ _ _

/-- Conformal geometric algebra is simple over every field in which `-1` is not a square, such as
the real numbers. -/
theorem isSimple (F : Type*) [Field F] (hF : ∀ a : F, a ^ 2 ≠ -1) :
    IsSimple (ConformalGeometricAlgebra F) := by
  have h2 : (2 : F) ≠ 0 := fun h => hF 1 (by linear_combination h)
  exact Blade.isSimple_of_odd _ (fun i => by split_ifs <;> simp) (by decide) h2
    (fun a h => hF a (h.trans (sign_pseudoscalar F))) CliffordAlgebras.tensor_eq_blade

end ConformalGeometricAlgebra

end Catalogue
