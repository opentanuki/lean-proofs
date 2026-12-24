import OpenTanuki.Structures.CodeLoop

/-! The code loops: O000604 (Code loops).

For a doubly even binary linear code `C ⊆ 𝔽₂ⁿ` and a factor set `f` with the square, commutator,
and associator conditions of the record, the code loop is the framework's `CodeLoop h f` on
`ZMod 2 × C`, with the product `(s, x)(t, y) := (s + t + f(x, y), x + y)`. Griess proves that the
loop does not depend on the factor set up to isomorphism, so the factor set is part of the data of
the definition. The numbering `CodeLoops.equiv e` lists `(0, c)` before `(1, c)`, each in the order
of a numbering `e` of the codewords. -/

namespace Catalogue

open OpenTanuki Structures

/-- The code loop `L(C)` of a doubly even binary code `C` with a factor set `f`: the set
`𝔽₂ × C` with the product `(s, x)(t, y) := (s + t + f(x, y), x + y)`. -/
abbrev CodeLoops {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : IsDoublyEven C)
    (f : CodeFactorSet C) : Type := CodeLoop h f

/-- The numbering of `L(C)` from a numbering `e` of the `2^k` codewords: `(s, c)` has the index
`2^k s + e c`. -/
def CodeLoops.equiv {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : IsDoublyEven C)
    (f : CodeFactorSet C) {k : ℕ} (e : C ≃ Fin (2 ^ k)) : CodeLoops h f ≃ Fin (2 ^ (k + 1)) :=
  (Equiv.prodCongr (Equiv.refl (Fin 2)) e).trans
    (finProdFinEquiv.trans (finCongr (by rw [pow_succ, mul_comm])))

end Catalogue
