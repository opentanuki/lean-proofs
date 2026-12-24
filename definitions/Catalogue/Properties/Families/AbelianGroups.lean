import Catalogue.CyclicGroupAlgebras
import Catalogue.FiniteAbelianGroupAlgebras
import Catalogue.ElementaryAbelian2GroupAlgebras
import Catalogue.CyclicGroups
import Catalogue.FiniteAbelianGroups
import Catalogue.ElementaryAbelianGroups
import Mathlib.Algebra.MonoidAlgebra.Basic

/-! The relationships `algebra-of` of the group algebras of the abelian groups of records O000700,
O000702, and O000704 whose algebras are older records: the cyclic group algebras of record O000355,
the finite abelian group algebras of record O000356, and the group algebras of `C_2^n` of record
O000009. Each is, as an `R`-algebra, Mathlib's `MonoidAlgebra R G` of the group. -/

namespace Catalogue.Properties.AbelianGroups

open Catalogue

/-- Let `n ≥ 1` and let `R` be a commutative ring. Then the cyclic group algebra `R[C_n]` of record
O000355 is the group algebra of the cyclic group `C_n` of record O000700. -/
theorem cyclicGroupAlgebras_algebraOf (n : ℕ) [NeZero n] (R : Type*) [CommRing R] :
    Nonempty (CyclicGroupAlgebras n R ≃ₐ[R] MonoidAlgebra R (CyclicGroups n)) := ⟨AlgEquiv.refl⟩

/-- Let `n_1, …, n_d ≥ 1` and let `R` be a commutative ring. Then the finite abelian group algebra
`R[ℤ_{n_1} × ⋯ × ℤ_{n_d}]` of record O000356 is the group algebra of the finite abelian group
`C_{n_1} × ⋯ × C_{n_d}` of record O000702. -/
theorem finiteAbelianGroupAlgebras_algebraOf (d : ℕ) (sizes : Fin d → ℕ) [∀ i, NeZero (sizes i)]
    (R : Type*) [CommRing R] :
    Nonempty (FiniteAbelianGroupAlgebras d sizes R ≃ₐ[R] MonoidAlgebra R (FiniteAbelianGroups d sizes)) :=
  ⟨AlgEquiv.refl⟩

/-- Let `p` be a prime and let `R` be a commutative ring. Then the finite abelian group algebra
`R[ℤ_p × ⋯ × ℤ_p]` of record O000356 with `d` sizes all equal to `p` is the group algebra of the
elementary abelian group `C_p^d` of record O000704. -/
theorem finiteAbelianGroupAlgebras_algebraOf_elementary (d p : ℕ) [hp : Fact p.Prime]
    (R : Type*) [CommRing R] :
    letI : NeZero p := ⟨hp.out.ne_zero⟩
    Nonempty (FiniteAbelianGroupAlgebras d (fun _ => p) R ≃ₐ[R]
      MonoidAlgebra R (ElementaryAbelianGroups p d)) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by have := hp.out.pos; omega⟩
  exact ⟨AlgEquiv.refl⟩

/-- Let `R` be a commutative ring. Then the group algebra `R[𝔽_2^n]` of record O000009 is the group
algebra of the elementary abelian group `C_2^n` of record O000704. -/
theorem elementaryAbelian2GroupAlgebras_algebraOf (n : ℕ) (R : Type*) [CommRing R] :
    Nonempty (ElementaryAbelian2GroupAlgebras n R ≃ₐ[R] MonoidAlgebra R (ElementaryAbelianGroups 2 n)) :=
  ⟨AlgEquiv.refl⟩

end Catalogue.Properties.AbelianGroups
