import Catalogue.BernsteinAlgebrasOneAnnihilatingCoordinate
import Catalogue.Properties.Support.Nonassociative

/-! The property of the Bernstein algebras `B(m, β)` that the record O000255 asserts: for a
symmetric form `β`, `B(m, β)` is commutative over every field in which `2` is invertible
(`isCommutative`), since `e u = u e`, and `u v = β(u, v) z = β(v, u) z = v u`. -/

namespace Catalogue.BernsteinAlgebrasOneAnnihilatingCoordinate

open Properties

/-- The form on basis indices is symmetric when `β` is a symmetric matrix. -/
theorem form_comm {m : ℕ} {F : Type*} [Field F] [Invertible (2 : F)]
    {β : Matrix (Fin m) (Fin m) F} (hβ : β.IsSymm) (a b : Fin (m + 2)) :
    form m F β a b = form m F β b a := by
  unfold form
  split_ifs with h1 h2 h2
  · exact (hβ.apply _ _).symm
  · exact absurd ⟨h1.2, h1.1⟩ h2
  · exact absurd ⟨h2.2, h2.1⟩ h1
  · rfl

/-- For every `m`, every field `F` in which `2` is invertible, and every symmetric `m × m` matrix
`β` over `F`, the Bernstein algebra `B(m, β)` is commutative. -/
theorem isCommutative (m : ℕ) (F : Type*) [Field F] [Invertible (2 : F)]
    (β : Matrix (Fin m) (Fin m) F) (hβ : β.IsSymm) :
    IsCommutative (BernsteinAlgebrasOneAnnihilatingCoordinate m F β) :=
  StructAlg.isCommutative_iff_tensor.2 fun a b c => by
    simp only [tensor]
    split_ifs <;> first | rfl | simp_all [form_comm hβ a b]

end Catalogue.BernsteinAlgebrasOneAnnihilatingCoordinate
