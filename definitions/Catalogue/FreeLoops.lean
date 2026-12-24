import Catalogue.Support.Loops

/-! The free loops: O000616 (Free loops).

The free loop on `k` generators is `PresentedLoop (Fin k) E` with no identities `E`: the terms in
the product and the two divisions over the variables `Option (Fin k)`, in which `none` is the
identity `1` and `some i` the generator `x_{i+1}`, modulo the smallest congruence that contains the
quasigroup axioms and the identity laws `1 · s ~ s ~ s · 1`. -/

namespace Catalogue

/-- The free loop on `k` generators: the terms in the product, the two divisions, and the identity
`1` over the generators, modulo the smallest congruence that contains the quasigroup axioms and the
identity laws `1 · s ~ s` and `s · 1 ~ s`. -/
abbrev FreeLoops (k : ℕ) : Type := PresentedLoop (Fin k) fun _ _ => False

/-- The generator `x_{i+1}` of the free loop. -/
def FreeLoops.gen {k : ℕ} (i : Fin k) : FreeLoops k := PresentedLoop.of _ i

end Catalogue
