import Catalogue.RadicalSquareZeroPathAlgebras
import Catalogue.Properties.Support.LocalQuiverHopf

/-! The properties of the radical-square-zero path algebras `FQ/J²` that the record O000265
asserts, and their commutativity.

* `FQ/J²` is associative (`isAssociative`) and unital, with the sum of the trivial paths as
  identity (`isUnital`), for every finite quiver `Q` and every field `F`.
* `FQ/J²` is commutative when every arrow of `Q` is a loop (`isCommutative`), and not commutative
  when some arrow `α` joins distinct vertices (`not_isCommutative`), since then
  `e_{s(α)} α = α` while `α e_{s(α)} = 0`. -/

namespace Catalogue

open OpenTanuki Finset Properties Properties.LocalQuiverHopf HopfQuiverLocal

namespace RadicalSquareZeroPathAlgebras

/-- `FQ/J²` is associative for every finite quiver `Q` and every field `F`. -/
theorem isAssociative (v a : ℕ) (s t : Fin a → Fin v) (F : Type*) [Field F] :
    IsAssociative (RadicalSquareZeroPathAlgebras v a s t F) :=
  isAssociative_ring

/-- `FQ/J²` is unital, with the sum of the trivial paths as identity, for every finite quiver `Q`
and every field `F`. -/
theorem isUnital (v a : ℕ) (s t : Fin a → Fin v) (F : Type*) [Field F] :
    Properties.IsUnital (RadicalSquareZeroPathAlgebras v a s t F) :=
  isUnital_ring

/-- `FQ/J²` is commutative when every arrow of `Q` is a loop, `s(α) = t(α)`. -/
theorem isCommutative {v a : ℕ} {s t : Fin a → Fin v} (hst : ∀ α, s α = t α) (F : Type*)
    [Field F] : IsCommutative (RadicalSquareZeroPathAlgebras v a s t F) :=
  isCommutative_relTensor _ _ fun p q r => by
    rcases p with i | α <;> rcases q with j | β <;> simp only [IsProduct, hst]
    exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h1 ▸ h2⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h1 ▸ h2⟩⟩

/-- `FQ/J²` is not commutative when some arrow `α` of `Q` joins distinct vertices,
`s(α) ≠ t(α)`: then `e_{s(α)} α = α` and `α e_{s(α)} = 0`. -/
theorem not_isCommutative {v a : ℕ} {s t : Fin a → Fin v} {α : Fin a} (hα : s α ≠ t α)
    (F : Type*) [Field F] : ¬IsCommutative (RadicalSquareZeroPathAlgebras v a s t F) :=
  not_isCommutative_relTensor _ (IsProduct s t) (i := .inl (s α)) (j := .inr α) (k := .inr α)
    ⟨rfl, rfl⟩ fun h => hα h.1.symm

end RadicalSquareZeroPathAlgebras

end Catalogue
