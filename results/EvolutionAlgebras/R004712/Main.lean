import OpenTanuki.Catalogue.DiagonalMinor

/-! Over every field of characteristic zero, the evolution algebra `A₆` of Celorrio and Velasco,
with `e₁² = w e₁ + r e₂` and `e₂² = w' e₁ + s e₂` for nonzero `r` and `s`, has multiplication of
tensor rank 2. Its first flattening has a diagonal minor as large as a decomposition with one term
for each nonzero square. -/

namespace EvolutionAlgebras.R004712

open OpenTanuki

/-- Over every field of characteristic zero, the evolution algebra `A₆` of Celorrio and Velasco,
with `e₁² = w e₁ + r e₂` and `e₂² = w' e₁ + s e₂` for nonzero `r` and `s`, has multiplication of
tensor rank 2. -/
theorem main (F : Type) [Field F] [CharZero F] (w r w' s : F) (hr : r ≠ 0) (hs : s ≠ 0) :
    tensorRank (Tensor.evolutionTensor !![w, r; w', s]) = 2 := by
  exact (Tensor.rank_evolution _ id ![1, 1] Function.injective_id (fun i hi => absurd rfl (hi i))
    (by intro t; fin_cases t <;> simpa)).1

end EvolutionAlgebras.R004712
