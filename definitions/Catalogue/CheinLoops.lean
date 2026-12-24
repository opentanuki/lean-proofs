import OpenTanuki.Structures.Chein

/-! The Chein loops: O000602 (Chein loops).

For a group `G`, the Chein loop `M(G, 2)` is the framework's `CheinLoop G` on `G × Bool`, in which
`(g, false)` stands for `(g, 0)` and `(g, true)` for `(g, 1)`, with the product of the record. The
numbering `CheinLoops.equiv e` lists `(g, 0)` before `(g, 1)`, each in the order of a numbering `e`
of `G`. -/

namespace Catalogue

open OpenTanuki Structures

/-- The Chein loop `M(G, 2)` of a group `G`: the set `G × {0, 1}` with the product
`(g, 0)(h, 0) := (gh, 0)`, `(g, 0)(h, 1) := (hg, 1)`, `(g, 1)(h, 0) := (gh⁻¹, 1)`, and
`(g, 1)(h, 1) := (h⁻¹g, 0)`, where `false` stands for `0` and `true` for `1`. -/
abbrev CheinLoops (G : Type*) [Group G] : Type _ := CheinLoop G

/-- The numbering of `M(G, 2)` from a numbering `e` of `G` with `m` elements: `(g, 0)` has the index
`e g` and `(g, 1)` the index `m + e g`. -/
def CheinLoops.equiv {G : Type*} [Group G] {m : ℕ} (e : G ≃ Fin m) : CheinLoops G ≃ Fin (m + m) :=
  ((Equiv.prodComm G Bool).trans (Equiv.boolProdEquivSum G)).trans ((Equiv.sumCongr e e).trans finSumFinEquiv)

end Catalogue
