import Catalogue.Properties.Families.SpinAndPinGroups

/-! The properties of the spin groups `Spin(p, q)` that the record O000865 asserts, and the
Lie-algebra relationship of the record O000201.

* `Spin(p, q)` is not abelian when `p ≥ 3` (`not_isAbelianAlgGroup`), over every nonzero
  commutative ring with `2` invertible, and also when `q ≥ 3`: the points `L_{e_i e_j}` and
  `L_{e_j e_k}` for three generators of the same sign anticommute.
* The Lie algebra of `Spin(n, 0)` over a field with `2` invertible is the orthogonal Lie algebra
  `so_n` (`nonempty_lieAlgebraEquiv`), from the framework's `lieAlgebraEquiv_Spin`.

The claims that `Spin(n, 0)` is connected over a field and that its real points are compact are not
proved here. -/

namespace Catalogue.SpinGroups

open OpenTanuki.AlgebraicGroups Catalogue.Properties Catalogue.SpinAndPinGroups

universe u

/-- Let `p ≥ 3` or `q ≥ 3`, and let `R` be a nonzero commutative ring in which `2` is invertible.
Then the spin group `Spin(p, q)` over `R` is not abelian. -/
theorem not_isAbelianAlgGroup {p q : ℕ} (h : 3 ≤ p ∨ 3 ≤ q) (R : Type u) [CommRing R]
    [Nontrivial R] [Invertible (2 : R)] : ¬ IsAbelianAlgGroup (SpinGroups.{u, u} p q R) := by
  have hs := signature_mul_self p q R
  rcases h with h | h
  · refine spinGroup_not_isAbelianAlgGroup (i := ⟨0, by omega⟩) (j := ⟨1, by omega⟩)
      (k := ⟨2, by omega⟩) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (hs _) (hs _) (hs _) ?_ ?_
    · exact signature_mul_eq_one p q R (Or.inl ⟨by simp; omega, by simp; omega⟩)
    · exact signature_mul_eq_one p q R (Or.inl ⟨by simp; omega, by simp; omega⟩)
  · refine spinGroup_not_isAbelianAlgGroup (i := ⟨p, by omega⟩) (j := ⟨p + 1, by omega⟩)
      (k := ⟨p + 2, by omega⟩) (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])
      (by simp [Fin.ext_iff]) (hs _) (hs _) (hs _) ?_ ?_
    · exact signature_mul_eq_one p q R (Or.inr ⟨by simp, by simp⟩)
    · exact signature_mul_eq_one p q R (Or.inr ⟨by simp, by simp⟩)

/-- Let `n` be a natural number and `F` a field in which `2` is invertible. Then the Lie algebra of
the spin group `Spin(n, 0)` over `F` is isomorphic to the orthogonal Lie algebra `so_n(F)`. -/
theorem nonempty_lieAlgebraEquiv (n : ℕ) (F : Type u) [Field F] [Invertible (2 : F)] :
    Nonempty ((SpinGroups.{u, u} n 0 F).lieAlgebra F ≃ₗ⁅F⁆ OrthogonalLieAlgebras n F) := by
  rw [spinGroups_eq]
  exact ⟨MatrixAlgGroup.lieAlgebraEquiv_Spin n F⟩

end Catalogue.SpinGroups
