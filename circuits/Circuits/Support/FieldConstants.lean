import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Tactic.ComputeDegree

/-! Lemmas that the generated proofs of circuits over a finite field use. The field of such a
circuit is `AdjoinRoot g` for a monic polynomial `g` over `ZMod p`, and its constants are
polynomials in the class of `X`.

* A polynomial of degree 1, 2, or 3 over `ZMod p` without a root is irreducible
  (`irreducible_of_no_root`), which gives the instance `Fact (Irreducible g)` that makes
  `AdjoinRoot g` a field for the moduli of degree 2 and 3.
* The prime `p` vanishes in `AdjoinRoot g` (`natCast_char_eq_zero`), so that a polynomial
  identity in the class of `X` follows from one over the integers modulo `p` and the relation
  `g(X) = 0`. -/

namespace Circuits.FieldConstants

open Polynomial

/-- Let `p` be a prime and `f` a polynomial over `ZMod p` of degree `n` with `1 ≤ n ≤ 3` and no
root. Then `f` is irreducible. -/
theorem irreducible_of_no_root {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]} {n : ℕ}
    (hn : n ∈ Finset.Icc 1 3) (hdeg : f.natDegree = n) (hroot : ∀ a : ZMod p, ¬ f.IsRoot a) :
    Irreducible f :=
  Polynomial.irreducible_of_degree_le_three_of_not_isRoot (hdeg ▸ hn) hroot

/-- Let `f` be a polynomial over `ZMod p`. Then `p` is zero in `AdjoinRoot f`. -/
theorem natCast_char_eq_zero (p : ℕ) (f : (ZMod p)[X]) : ((p : ℕ) : AdjoinRoot f) = 0 := by
  rw [← map_natCast (AdjoinRoot.of f), ZMod.natCast_self, map_zero]

end Circuits.FieldConstants
