import Catalogue.Support.Loops

/-! The free quasigroups: O000618 (Free quasigroups).

The free quasigroup on `k` generators is `PresentedQuasigroup (Fin k) E` with no identities `E`:
the terms in the product and the two divisions over the generators `x_1, …, x_k`, with `x_{i+1}`
the variable `i : Fin k`, modulo the smallest congruence that contains the quasigroup axioms. -/

namespace Catalogue

/-- The free quasigroup on `k` generators: the terms in the product `s · t`, the left division
`s \ t`, and the right division `s / t` over the generators, modulo the smallest congruence that
contains `s(s\t) ~ t`, `s\(st) ~ t`, `(s/t)t ~ s`, and `(st)/t ~ s`. -/
abbrev FreeQuasigroups (k : ℕ) : Type := PresentedQuasigroup (Fin k) fun _ _ => False

/-- The generator `x_{i+1}` of the free quasigroup. -/
def FreeQuasigroups.gen {k : ℕ} (i : Fin k) : FreeQuasigroups k := PresentedQuasigroup.of _ i

end Catalogue
