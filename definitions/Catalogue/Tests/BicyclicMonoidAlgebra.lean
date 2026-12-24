import Catalogue.BicyclicMonoidAlgebra
import Catalogue.PlacticMonoidAlgebras
import Catalogue.Properties.PlacticMonoids

/-! Checks of the definitions of the bicyclic monoid, the plactic monoids, and their algebras
against the records O000637, O000638, O000639, and O000640, with values computed outside Lean:
products of normal forms `q^a p^b` by deleting the factors `pq` from the concatenated word, and
equivalent and inequivalent words of the plactic monoid found by Schensted row insertion and a
search over Knuth moves. -/

namespace Catalogue.Tests.BicyclicMonoidAlgebra

open Catalogue

/-- `q^2p^3 · qp^5 = q^2p^7` and `qp^4 · q^6p^2 = q^3p^2`. -/
example : (⟨2, 3⟩ * ⟨1, 5⟩ : BicyclicMonoid) = ⟨2, 7⟩ ∧ (⟨1, 4⟩ * ⟨6, 2⟩ : BicyclicMonoid) = ⟨3, 2⟩ := by
  decide

/-- `pq = 1`, while `qp = q^1p^1`, and `q^3 · p^2 = q^3p^2`. -/
example : BicyclicMonoid.p * BicyclicMonoid.q = 1 ∧ BicyclicMonoid.q * BicyclicMonoid.p = ⟨1, 1⟩ ∧
    (⟨3, 0⟩ * ⟨0, 2⟩ : BicyclicMonoid) = ⟨3, 2⟩ := by
  decide

/-- In `ℤ[𝓑]` the product `[p][q]` is the identity basis element `[q^0p^0]`. -/
example : BicyclicMonoidAlgebra.basis ℤ BicyclicMonoid.p * BicyclicMonoidAlgebra.basis ℤ BicyclicMonoid.q =
    BicyclicMonoidAlgebra.basis ℤ 1 := by
  simp only [BicyclicMonoidAlgebra.basis, MonoidAlgebra.basis_apply, MonoidAlgebra.single_mul_single,
    mul_one]
  congr 1

/-- The Knuth relation `010 ≡ 100` of `Pl_2`, the relation `xzy ≡ zxy` with `x = y = 0 < z = 1`. -/
theorem knuth_010 : PlacticMonoids.mk (FreeMonoid.ofList [0, 1, 0] : FreeMonoid (Fin 2)) =
    PlacticMonoids.mk (FreeMonoid.ofList [1, 0, 0]) :=
  (Con.eq _).2 (ConGen.Rel.of _ _ (PlacticMonoids.Knuth.xzy (by decide) (by decide)))

/-- In `Pl_2` the words `0010` and `1000` are equivalent, as their insertion tableaux, with rows
`000` and `1`, agree; no single Knuth relation joins them, and the proof passes through `0100`. -/
example : PlacticMonoids.mk (FreeMonoid.ofList [0, 0, 1, 0] : FreeMonoid (Fin 2)) =
    PlacticMonoids.mk (FreeMonoid.ofList [1, 0, 0, 0]) := by
  have e1 : (FreeMonoid.ofList [0, 0, 1, 0] : FreeMonoid (Fin 2)) =
      FreeMonoid.ofList [0] * FreeMonoid.ofList [0, 1, 0] := rfl
  have e2 : (FreeMonoid.ofList [0] : FreeMonoid (Fin 2)) * FreeMonoid.ofList [1, 0, 0] =
      FreeMonoid.ofList [0, 1, 0] * FreeMonoid.ofList [0] := rfl
  have e3 : (FreeMonoid.ofList [1, 0, 0] : FreeMonoid (Fin 2)) * FreeMonoid.ofList [0] =
      FreeMonoid.ofList [1, 0, 0, 0] := rfl
  calc PlacticMonoids.mk (FreeMonoid.ofList [0, 0, 1, 0])
      = PlacticMonoids.mk (FreeMonoid.ofList [0]) * PlacticMonoids.mk (FreeMonoid.ofList [0, 1, 0]) := by
        rw [e1]; rfl
    _ = PlacticMonoids.mk (FreeMonoid.ofList [0]) * PlacticMonoids.mk (FreeMonoid.ofList [1, 0, 0]) := by
        rw [knuth_010]
    _ = PlacticMonoids.mk (FreeMonoid.ofList [0, 1, 0] * FreeMonoid.ofList [0]) := by
        rw [← e2]; rfl
    _ = PlacticMonoids.mk (FreeMonoid.ofList [0, 1, 0]) * PlacticMonoids.mk (FreeMonoid.ofList [0]) :=
        rfl
    _ = PlacticMonoids.mk (FreeMonoid.ofList [1, 0, 0]) * PlacticMonoids.mk (FreeMonoid.ofList [0]) := by
        rw [knuth_010]
    _ = PlacticMonoids.mk (FreeMonoid.ofList [1, 0, 0, 0]) := by
        rw [← e3]; rfl

/-- In `Pl_2` the words `01` and `10` are not equivalent: their insertion tableaux are the row
`01` and the column with entries `0` and `1`. -/
example : PlacticMonoids.mk (FreeMonoid.ofList [0, 1] : FreeMonoid (Fin 2)) ≠
    PlacticMonoids.mk (FreeMonoid.ofList [1, 0]) := fun h => by
  rcases PlacticMonoids.conGen_le_shortCon 2 ((Con.eq _).1 h) with h | h
  · exact absurd (congrArg FreeMonoid.toList h) (by decide)
  · exact absurd h.1 (by decide)

end Catalogue.Tests.BicyclicMonoidAlgebra
