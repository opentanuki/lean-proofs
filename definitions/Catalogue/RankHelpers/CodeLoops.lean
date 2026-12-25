import Catalogue.CodeLoops

/-! A code loop is the set `𝔽_2 × C` of signed codewords of a doubly even binary code `C`, so it
is finite. The instance below records this, so that the tensor rank of the maps of its loop
algebra, among them those of the Parker loop algebra, can be stated. -/

namespace Catalogue.CodeLoops

open OpenTanuki Structures

/-- The code loop of a doubly even binary code `C ⊆ 𝔽_2^n` with a factor set `f` is finite, since
it is the set `𝔽_2 × C` with the twisted product. -/
instance instFinite {n : ℕ} {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (h : IsDoublyEven C)
    (f : CodeFactorSet C) : Finite (CodeLoops h f) :=
  inferInstanceAs (Finite (ZMod 2 × C))

end Catalogue.CodeLoops
