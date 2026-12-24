import OpenTanuki.Structures.Steiner

/-! The Steiner loops: O000608 (Steiner loops).

A Steiner triple system on the points `1, …, v` is given by the framework's `SteinerTable v`, its
operation table on `Fin v`, in which the point `p` has the label `p - 1`, two distinct points
multiply to the third point of their block, and every point is idempotent. The Steiner loop is the
framework's `SteinerLoop t` on `Option (Fin v)`, with `none` as the identity `e`; the numbering
`SteinerLoops.equiv` gives `e` the index `0` and the point with label `i` the index `i + 1`. -/

namespace Catalogue

open OpenTanuki Structures

/-- The Steiner loop `L(S)` of a Steiner triple system `S` on `v` points, given by its table `t`: the
points and an identity `e`, with `xx := e` and `xy := z` for distinct points `x`, `y` of the block
`{x, y, z}`. -/
abbrev SteinerLoops {v : ℕ} (t : SteinerTable v) : Type := SteinerLoop t

/-- The numbering `e, 1, …, v` of the Steiner loop: `e` has the index `0` and the point with label
`i` the index `i + 1`. -/
def SteinerLoops.equiv {v : ℕ} (t : SteinerTable v) : SteinerLoops t ≃ Fin (v + 1) :=
  (finSuccEquiv v).symm

end Catalogue
